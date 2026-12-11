module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The No-Broadcasting Theorem

This file formalizes the **no-broadcasting theorem** (`Q7042768`, Barnum–Caves–Fuchs–Jozsa–
Schumacher 1996) of quantum information theory: two density matrices `ρ, σ : Matrix d d ℂ` on a
finite-dimensional Hilbert space can be simultaneously broadcast by a single completely positive
trace-preserving (CPTP) channel `Φ` if and only if `ρ` and `σ` commute (`ρ * σ = σ * ρ`).

## Main definitions and results

* `NoBroadcasting.IsDensityMatrix`: positive semidefinite complex matrix of trace `1`.
* `NoBroadcasting.partialTraceB` & `NoBroadcasting.partialTraceA`: partial traces over subsystems
  `B` and `A` of `Matrix (d × d) (d × d) ℂ`.
* `NoBroadcasting.CPTPChannel`: a finite Kraus representation `E : Fin m → Matrix (d × d) d ℂ` with
  `∑ k, (E k)ᴴ * E k = 1`, inducing `apply X = ∑ k, E k * X * (E k)ᴴ`.
* `NoBroadcasting.Broadcasts`: `Φ` broadcasts `ρ` and `σ` if both marginals of `Φ.apply ρ` equal
  `ρ` and both marginals of `Φ.apply σ` equal `σ`.
* `NoBroadcasting.no_broadcasting_commute`: if `ρ * σ = σ * ρ`, then `ρ` and `σ` can be
  broadcast (via simultaneous unitary diagonalization and a dephasing-and-copying Kraus channel).
* `NoBroadcasting.no_broadcasting_pure`: pure-state specialization (no-cloning): two pure states
  `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|` can be broadcast iff `⟨ψ, φ⟩ = 0` or `‖⟨ψ, φ⟩‖ = 1` (i.e. they commute).
* `NoBroadcasting.no_broadcasting_theorem`: **No-broadcasting theorem** (`↔`): for any two
  density matrices `ρ, σ`, `(∃ Φ : CPTPChannel d, Broadcasts Φ ρ σ) ↔ ρ * σ = σ * ρ`.
-/

public section

namespace NoBroadcasting

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

section Definitions

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A quantum density matrix is a positive semidefinite complex matrix of trace `1`. -/
def IsDensityMatrix (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over subsystem `B`: `(Tr_B R)_{i, j} = ∑ b, R (i, b) (j, b)`. -/
def partialTraceB (R : Matrix (d × d) (d × d) ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => ∑ b : d, R (i, b) (j, b)

/-- Partial trace over subsystem `A`: `(Tr_A R)_{b₁, b₂} = ∑ a, R (a, b₁) (a, b₂)`. -/
def partialTraceA (R : Matrix (d × d) (d × d) ℂ) : Matrix d d ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : d, R (a, b₁) (a, b₂)

/-- A CPTP quantum channel from `d` to `d × d`, represented by a finite family of Kraus operators
`E : Fin m → Matrix (d × d) d ℂ` satisfying the trace-preserving condition `∑ k, (E k)ᴴ * E k = 1`. -/
structure CPTPChannel (d : Type*) [Fintype d] [DecidableEq d] where
  m : ℕ
  E : Fin m → Matrix (d × d) d ℂ
  tp : ∑ k : Fin m, (E k)ᴴ * E k = 1

/-- Action of a Kraus channel `Φ` on an operator `X : Matrix d d ℂ`. -/
def CPTPChannel.apply (Φ : CPTPChannel d) (X : Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  ∑ k : Fin Φ.m, Φ.E k * X * (Φ.E k)ᴴ

/-- `Φ` broadcasts `ρ` and `σ` if both marginals of `Φ(ρ)` equal `ρ` and both marginals of
`Φ(σ)` equal `σ`. -/
def Broadcasts (Φ : CPTPChannel d) (ρ σ : Matrix d d ℂ) : Prop :=
  partialTraceB (Φ.apply ρ) = ρ ∧
  partialTraceA (Φ.apply ρ) = ρ ∧
  partialTraceB (Φ.apply σ) = σ ∧
  partialTraceA (Φ.apply σ) = σ

end Definitions

section BasicLemmas

section Linear
variable {d : Type*} [Fintype d]

private theorem partialTraceB_add (R S : Matrix (d × d) (d × d) ℂ) :
    partialTraceB (R + S) = partialTraceB R + partialTraceB S := by
  ext i j; simp [partialTraceB, Finset.sum_add_distrib]

private theorem partialTraceA_add (R S : Matrix (d × d) (d × d) ℂ) :
    partialTraceA (R + S) = partialTraceA R + partialTraceA S := by
  ext i j; simp [partialTraceA, Finset.sum_add_distrib]

private theorem partialTraceB_smul (c : ℂ) (R : Matrix (d × d) (d × d) ℂ) :
    partialTraceB (c • R) = c • partialTraceB R := by
  ext i j; simp [partialTraceB, Finset.mul_sum]

private theorem partialTraceA_smul (c : ℂ) (R : Matrix (d × d) (d × d) ℂ) :
    partialTraceA (c • R) = c • partialTraceA R := by
  ext i j; simp [partialTraceA, Finset.mul_sum]

end Linear

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem cptp_apply_add (Φ : CPTPChannel d) (X Y : Matrix d d ℂ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  simp only [CPTPChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private theorem cptp_apply_smul (Φ : CPTPChannel d) (c : ℂ) (X : Matrix d d ℂ) :
    Φ.apply (c • X) = c • Φ.apply X := by
  simp only [CPTPChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq d] in
private theorem isDensityMatrix_convex {ρ σ : Matrix d d ℂ} (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDensityMatrix ((1 - (t : ℂ)) • ρ + (t : ℂ) • σ) := by
  constructor
  · have h1 : (1 - (t : ℂ)) • ρ = (1 - t) • ρ := by ext; simp [Complex.real_smul]
    have h2 : (t : ℂ) • σ = t • σ := by ext; simp [Complex.real_smul]
    rw [h1, h2]
    exact (hρ.1.smul (sub_nonneg.mpr ht1)).add (hσ.1.smul ht0)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.2, hσ.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
    ring

private theorem broadcasts_convex {Φ : CPTPChannel d} {ρ σ : Matrix d d ℂ}
    (hB : Broadcasts Φ ρ σ) (c₁ c₂ : ℂ) :
    partialTraceB (Φ.apply (c₁ • ρ + c₂ • σ)) = c₁ • ρ + c₂ • σ ∧
    partialTraceA (Φ.apply (c₁ • ρ + c₂ • σ)) = c₁ • ρ + c₂ • σ := by
  rcases hB with ⟨hBρ, hAρ, hBσ, hAσ⟩
  constructor
  · rw [cptp_apply_add, cptp_apply_smul, cptp_apply_smul, partialTraceB_add, partialTraceB_smul,
      partialTraceB_smul, hBρ, hBσ]
  · rw [cptp_apply_add, cptp_apply_smul, cptp_apply_smul, partialTraceA_add, partialTraceA_smul,
      partialTraceA_smul, hAρ, hAσ]

end BasicLemmas

section Converse

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Simultaneous unitary diagonalization of two commuting Hermitian matrices `A, B : Matrix d d ℂ`:
there exists a unitary matrix `U` such that `Uᴴ * A * U` and `Uᴴ * B * U` are both diagonal. -/
private theorem simultaneous_diagonalization {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    ∃ U : Matrix d d ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∃ r : d → ℝ, Uᴴ * A * U = Matrix.diagonal (fun i => (r i : ℂ))) ∧
      (∃ s : d → ℝ, Uᴴ * B * U = Matrix.diagonal (fun i => (s i : ℂ))) := by
  let U₀ : Matrix d d ℂ := hA.eigenvectorUnitary
  have hU₀_mul : U₀ᴴ * U₀ = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU₀_mul' : U₀ * U₀ᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let r : d → ℝ := hA.eigenvalues
  have hA_diag : U₀ᴴ * A * U₀ = Matrix.diagonal (fun i => (r i : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U₀, r, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  let B' : Matrix d d ℂ := U₀ᴴ * B * U₀
  have hB'_herm : B'.IsHermitian := by
    change B'ᴴ = B'
    calc (U₀ᴴ * B * U₀)ᴴ = U₀ᴴ * Bᴴ * (U₀ᴴ)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U₀ᴴ * B * U₀ := by rw [hB.eq, Matrix.conjTranspose_conjTranspose]
  have hcomm' : Matrix.diagonal (fun i => (r i : ℂ)) * B' =
      B' * Matrix.diagonal (fun i => (r i : ℂ)) := by
    calc Matrix.diagonal (fun i => (r i : ℂ)) * B'
        = (U₀ᴴ * A * U₀) * (U₀ᴴ * B * U₀) := by rw [hA_diag]
      _ = U₀ᴴ * (A * ((U₀ * U₀ᴴ) * (B * U₀))) := by simp only [Matrix.mul_assoc]
      _ = U₀ᴴ * ((A * B) * U₀) := by rw [hU₀_mul', Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U₀ᴴ * ((B * A) * U₀) := by rw [hcomm]
      _ = U₀ᴴ * (B * ((U₀ * U₀ᴴ) * (A * U₀))) := by
          rw [hU₀_mul', Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (U₀ᴴ * B * U₀) * (U₀ᴴ * A * U₀) := by simp only [Matrix.mul_assoc]
      _ = B' * Matrix.diagonal (fun i => (r i : ℂ)) := by rw [hA_diag]
  have hB'_block : ∀ i j : d, r i ≠ r j → B' i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hcomm' i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hne : (r i : ℂ) - (r j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
    have hsub : ((r i : ℂ) - (r j : ℂ)) * B' i j = 0 := by linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_left hne
  let fiber (c : ℝ) := {j : d // r j = c}
  let B_fib (c : ℝ) : Matrix (fiber c) (fiber c) ℂ :=
    Matrix.of fun i j => B' i.1 j.1
  have hB_fib_herm : ∀ c : ℝ, (B_fib c).IsHermitian := by
    intro c
    ext i j
    simp only [Matrix.conjTranspose_apply, B_fib, Matrix.of_apply]
    exact congrFun (congrFun hB'_herm.eq i.1) j.1
  let W_fib (c : ℝ) : Matrix (fiber c) (fiber c) ℂ := (hB_fib_herm c).eigenvectorUnitary
  let s_fib (c : ℝ) : fiber c → ℝ := (hB_fib_herm c).eigenvalues
  let W : Matrix d d ℂ := Matrix.of fun i j =>
    if h : r i = r j then W_fib (r i) ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0
  have hW_cast : ∀ {c₁ c₂ : ℝ} (hc : c₁ = c₂) (a : fiber c₁) (b : fiber c₁),
      W_fib c₁ a b = W_fib c₂ ⟨a.1, hc ▸ a.2⟩ ⟨b.1, hc ▸ b.2⟩ := by
    intro c₁ c₂ hc a b
    subst hc
    rfl
  have sum_fiber_ite : ∀ (i₀ : d) (f : fiber (r i₀) → ℂ),
      (∑ k : d, if hk : r k = r i₀ then f ⟨k, hk⟩ else 0) = ∑ k : fiber (r i₀), f k := by
    intro i₀ f
    have h1 : (∑ k : d, if hk : r k = r i₀ then f ⟨k, hk⟩ else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : d => r k = r i₀),
          if hk : r k = r i₀ then f ⟨k, hk⟩ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : r k = r i₀ <;> simp [hk]
    rw [h1]
    refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
    · intro k _; exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    · intro k hk; simp [(Finset.mem_filter.mp hk).2]
  have hW_unit1 : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W, Matrix.of_apply]
    by_cases hij : r i = r j
    · have hunit := Unitary.coe_star_mul_self (hB_fib_herm (r i)).eigenvectorUnitary
      have h_entry := congrFun (congrFun hunit ⟨i, rfl⟩) ⟨j, hij.symm⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at h_entry
      change (∑ k : d, _) = _
      rw [← h_entry]
      trans ∑ k : fiber (r i), star (W_fib (r i) k ⟨i, rfl⟩) * W_fib (r i) k ⟨j, hij.symm⟩
      · rw [← sum_fiber_ite i]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hki hkj
        · have h1 : W_fib (r k) ⟨k, rfl⟩ ⟨i, hki.symm⟩ = W_fib (r i) ⟨k, hki⟩ ⟨i, rfl⟩ :=
            hW_cast hki ⟨k, rfl⟩ ⟨i, hki.symm⟩
          have h2 : W_fib (r k) ⟨k, rfl⟩ ⟨j, hkj.symm⟩ = W_fib (r i) ⟨k, hki⟩ ⟨j, hij.symm⟩ :=
            hW_cast hki ⟨k, rfl⟩ ⟨j, hkj.symm⟩
          rw [h1, h2]
        · exact absurd (hki.trans hij) hkj
        · simp
        · simp
      · rfl
    · have hzero : ∑ k : d,
          star (if h : r k = r i then W_fib (r k) ⟨k, rfl⟩ ⟨i, h.symm⟩ else 0) *
          (if h : r k = r j then W_fib (r k) ⟨k, rfl⟩ ⟨j, h.symm⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : r k = r i
        · have hkj : ¬(r k = r j) := fun h => hij (hki.symm.trans h)
          rw [dite_eq_left hki, dite_eq_right hkj, mul_zero]
        · rw [dite_eq_right hki, star_zero, zero_mul]
      have hne : i ≠ j := fun h => hij (congrArg r h)
      rw [hzero, ite_eq_right (fun h => absurd h hne)]
  have hW_unit2 : W * Wᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W, Matrix.of_apply]
    by_cases hij : r i = r j
    · have hunit := Unitary.coe_mul_star_self (hB_fib_herm (r i)).eigenvectorUnitary
      have h_entry := congrFun (congrFun hunit ⟨i, rfl⟩) ⟨j, hij.symm⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] at h_entry
      change (∑ k : d, _) = _
      rw [← h_entry]
      trans ∑ k : fiber (r i), W_fib (r i) ⟨i, rfl⟩ k * star (W_fib (r i) ⟨j, hij.symm⟩ k)
      · rw [← sum_fiber_ite i]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : r k = r i
        · have hik : r i = r k := hki.symm
          have hjk : r j = r k := hij.symm.trans hki.symm
          rw [dite_eq_left hik, dite_eq_left hjk, dite_eq_left hki]
          have h2 : W_fib (r j) ⟨j, rfl⟩ ⟨k, hjk.symm⟩ = W_fib (r i) ⟨j, hij.symm⟩ ⟨k, hki⟩ :=
            hW_cast hij.symm ⟨j, rfl⟩ ⟨k, hjk.symm⟩
          rw [h2]
        · have hik : ¬(r i = r k) := fun h => hki h.symm
          rw [dite_eq_right hik, dite_eq_right hki, zero_mul]
      · rfl
    · have hzero : ∑ k : d,
          (if h : r i = r k then W_fib (r i) ⟨i, rfl⟩ ⟨k, h.symm⟩ else 0) *
          star (if h : r j = r k then W_fib (r j) ⟨j, rfl⟩ ⟨k, h.symm⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : r i = r k
        · have hjk : ¬(r j = r k) := fun h => hij (hik.trans h.symm)
          rw [dite_eq_left hik, dite_eq_right hjk, star_zero, mul_zero]
        · rw [dite_eq_right hik, zero_mul]
      have hne : i ≠ j := fun h => hij (congrArg r h)
      rw [hzero, ite_eq_right (fun h => absurd h hne)]
  have hW_comm : Matrix.diagonal (fun i => (r i : ℂ)) * W =
      W * Matrix.diagonal (fun i => (r i : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, W, Matrix.of_apply]
    split_ifs with h
    · have hr : (r i : ℂ) = (r j : ℂ) := congrArg Complex.ofReal h
      rw [hr, mul_comm]
    · simp
  let s : d → ℝ := fun i => s_fib (r i) ⟨i, rfl⟩
  have hB'_diag : Wᴴ * B' * W = Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, W,
      Matrix.of_apply]
    by_cases hij : r i = r j
    · have hdiag := (hB_fib_herm (r i)).conjStarAlgAut_star_eigenvectorUnitary
      have h_entry := congrFun (congrFun hdiag ⟨i, rfl⟩) ⟨j, hij.symm⟩
      simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        star_star, B_fib, Matrix.of_apply, Function.comp_def] at h_entry
      have h_sum_eq : ∑ x : d,
          (∑ x_1 : d,
            star (if h : r x_1 = r i then W_fib (r x_1) ⟨x_1, rfl⟩ ⟨i, h.symm⟩ else 0) *
              B' x_1 x) *
          (if h : r x = r j then W_fib (r x) ⟨x, rfl⟩ ⟨j, h.symm⟩ else 0) =
          ∑ x : fiber (r i),
            (∑ x_1 : fiber (r i),
              star (W_fib (r i) x_1 ⟨i, rfl⟩) * B' x_1.1 x.1) *
            W_fib (r i) x ⟨j, hij.symm⟩ := by
        rw [← sum_fiber_ite i (fun x =>
          (∑ x_1 : fiber (r i), star (W_fib (r i) x_1 ⟨i, rfl⟩) * B' x_1.1 x.1) *
          W_fib (r i) x ⟨j, hij.symm⟩)]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : r x = r i
        · have hxj : r x = r j := hx.trans hij
          rw [dite_eq_left hx, dite_eq_left hxj]
          congr 1
          · rw [← sum_fiber_ite i (fun x_1 => star (W_fib (r i) x_1 ⟨i, rfl⟩) * B' x_1.1 x)]
            refine Finset.sum_congr rfl fun x_1 _ => ?_
            by_cases hx1 : r x_1 = r i
            · rw [dite_eq_left hx1, dite_eq_left hx1]
              congr 2; exact hW_cast hx1 ⟨x_1, rfl⟩ ⟨i, hx1.symm⟩
            · rw [dite_eq_right hx1, dite_eq_right hx1, star_zero, zero_mul]
          · exact hW_cast hx ⟨x, rfl⟩ ⟨j, hxj.symm⟩
        · have hxj : ¬(r x = r j) := fun h => hx (h.trans hij.symm)
          rw [dite_eq_right hx, dite_eq_right hxj, mul_zero]
      rw [h_sum_eq, h_entry]
      by_cases hij_eq : i = j
      · subst hij_eq; simp [s, s_fib]
      · have hne_sub : (⟨i, rfl⟩ : fiber (r i)) ≠ ⟨j, hij.symm⟩ := fun h =>
          hij_eq (congrArg Subtype.val h)
        simp [hij_eq, hne_sub]
    · have hzero : ∑ x : d,
          (∑ x_1 : d,
            star (if h : r x_1 = r i then W_fib (r x_1) ⟨x_1, rfl⟩ ⟨i, h.symm⟩ else 0) *
              B' x_1 x) *
          (if h : r x = r j then W_fib (r x) ⟨x, rfl⟩ ⟨j, h.symm⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxj : r x = r j
        · have hinner : ∑ x_1 : d,
              star (if h : r x_1 = r i then W_fib (r x_1) ⟨x_1, rfl⟩ ⟨i, h.symm⟩ else 0) *
                B' x_1 x = 0 := by
            refine Finset.sum_eq_zero fun x_1 _ => ?_
            by_cases hx1i : r x_1 = r i
            · have hne : r x_1 ≠ r x := by rw [hx1i, hxj]; exact hij
              rw [hB'_block x_1 x hne, mul_zero]
            · simp only [hx1i, ↓reduceDIte, star_zero, zero_mul]
          rw [hinner, zero_mul]
        · rw [dite_eq_right hxj, mul_zero]
      have hne : i ≠ j := fun h => hij (congrArg r h)
      rw [hzero, ite_eq_right (fun h => absurd h hne)]
  refine ⟨U₀ * W, ?_, ?_, ⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · calc (U₀ * W)ᴴ * (U₀ * W) = Wᴴ * (U₀ᴴ * U₀) * W := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hU₀_mul, Matrix.mul_one]
      _ = 1 := hW_unit1
  · calc (U₀ * W) * (U₀ * W)ᴴ = U₀ * (W * Wᴴ) * U₀ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = U₀ * U₀ᴴ := by rw [hW_unit2, Matrix.mul_one]
      _ = 1 := hU₀_mul'
  · have hW_comm' : Wᴴ * Matrix.diagonal (fun i => (r i : ℂ)) =
        Matrix.diagonal (fun i => (r i : ℂ)) * Wᴴ := by
      have hD_herm : (Matrix.diagonal (fun i => (r i : ℂ))).IsHermitian := by
        ext i j; by_cases h : i = j <;> simp [h, eq_comm]
      have h := congrArg Matrix.conjTranspose hW_comm
      simpa [Matrix.conjTranspose_mul, hD_herm.eq] using h
    calc (U₀ * W)ᴴ * A * (U₀ * W) = Wᴴ * (U₀ᴴ * A * U₀) * W := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * W := by rw [hA_diag]
      _ = Matrix.diagonal (fun i => (r i : ℂ)) * (Wᴴ * W) := by
          rw [hW_comm', Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (r i : ℂ)) := by rw [hW_unit1, Matrix.mul_one]
  · calc (U₀ * W)ᴴ * B * (U₀ * W) = Wᴴ * B' * W := by
          rw [Matrix.conjTranspose_mul]; simp only [B', Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (s i : ℂ)) := hB'_diag

/-- **Converse of the No-Broadcasting Theorem**: if two density matrices `ρ` and `σ` commute
(`ρ * σ = σ * ρ`), then there exists a CPTP channel `Φ` broadcasting both `ρ` and `σ`. -/
theorem no_broadcasting_commute {ρ σ : Matrix d d ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hcomm : ρ * σ = σ * ρ) :
    ∃ Φ : CPTPChannel d, Broadcasts Φ ρ σ := by
  obtain ⟨U, hU1, hU2, ⟨r, hρ_diag⟩, ⟨s, hσ_diag⟩⟩ :=
    simultaneous_diagonalization hρ.1.isHermitian hσ.1.isHermitian hcomm
  let e := Fintype.equivFin d
  let E_std : d → Matrix (d × d) d ℂ := fun i₀ =>
    Matrix.of fun p x => if p.1 = i₀ ∧ p.2 = i₀ ∧ x = i₀ then 1 else 0
  let E : Fin (Fintype.card d) → Matrix (d × d) d ℂ := fun k =>
    (U ⊗ₖ U) * E_std (e.symm k) * Uᴴ
  have hU_kron : (U ⊗ₖ U)ᴴ * (U ⊗ₖ U) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.ext_iff]
    rw [Fintype.sum_prod_type]
    have hsum : ∑ x : d, ∑ y : d,
        star (U x a₁ * U y b₁) * (U x a₂ * U y b₂) =
        (∑ x : d, star (U x a₁) * U x a₂) * (∑ y : d, star (U y b₁) * U y b₂) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul]; ring
    rw [hsum]
    have ha := congrFun (congrFun hU1 a₁) a₂
    have hb := congrFun (congrFun hU1 b₁) b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at ha hb
    rw [ha, hb]
    by_cases ha1 : a₁ = a₂ <;> by_cases hb1 : b₁ = b₂ <;> simp [ha1, hb1]
  have htp : ∑ k : Fin (Fintype.card d), (E k)ᴴ * E k = 1 := by
    have h1 : ∀ k : Fin (Fintype.card d),
        (E k)ᴴ * E k = U * ((E_std (e.symm k))ᴴ * E_std (e.symm k)) * Uᴴ := by
      intro k
      dsimp only [E]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U ⊗ₖ U)ᴴ (U ⊗ₖ U), hU_kron, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Matrix.sum_mul, ← Matrix.mul_sum]
    have hsum_std : ∑ k : Fin (Fintype.card d), (E_std (e.symm k))ᴴ * E_std (e.symm k) = 1 := by
      rw [Fintype.sum_equiv e.symm _ (fun i₀ => (E_std i₀)ᴴ * E_std i₀) (fun _ => rfl)]
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, E_std,
        Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hterm : ∀ x : d,
            (∑ p : d × d, star (if p.1 = x ∧ p.2 = x ∧ i = x then (1 : ℂ) else 0) *
              (if p.1 = x ∧ p.2 = x ∧ i = x then 1 else 0)) = if x = i then 1 else 0 := by
          intro x
          by_cases hxi : x = i
          · subst hxi
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single (x, x)]
            · simp
            · intro p _ hp
              by_cases hp1 : p.1 = x <;> by_cases hp2 : p.2 = x <;> simp_all [Prod.ext_iff]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hxi, ↓reduceIte]
            refine Finset.sum_eq_zero fun p _ => ?_
            have hne : i ≠ x := fun h => hxi h.symm
            simp [hne]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun p _ => ?_
        by_cases hix : i = x
        · have hjx : j ≠ x := fun h => hij (hix.trans h.symm)
          simp [hjx]
        · simp [hix]
    rw [hsum_std, Matrix.mul_one, hU2]
  let Φ : CPTPChannel d := ⟨Fintype.card d, E, htp⟩
  -- For any X such that Uᴴ * X * U = diagonal v, Φ broadcasts X
  have hbroad_diag : ∀ (X : Matrix d d ℂ) (v : d → ℝ),
      Uᴴ * X * U = Matrix.diagonal (fun i => (v i : ℂ)) →
      partialTraceB (Φ.apply X) = X ∧ partialTraceA (Φ.apply X) = X := by
    intro X v hv
    have hX : X = U * Matrix.diagonal (fun i => (v i : ℂ)) * Uᴴ := by
      calc X = 1 * X * 1 := by simp
        _ = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hU2]
        _ = U * (Uᴴ * X * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (v i : ℂ)) * Uᴴ := by rw [hv]
    let D2 : Matrix (d × d) (d × d) ℂ := Matrix.of fun p q =>
      if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1 then (v p.1 : ℂ) else 0
    have hΦX : Φ.apply X = (U ⊗ₖ U) * D2 * (U ⊗ₖ U)ᴴ := by
      have hterm : ∀ k : Fin (Fintype.card d),
          E k * X * (E k)ᴴ = (U ⊗ₖ U) *
            (E_std (e.symm k) * Matrix.diagonal (fun i => (v i : ℂ)) * (E_std (e.symm k))ᴴ) *
            (U ⊗ₖ U)ᴴ := by
        intro k
        dsimp only [E]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        have hUXU : Uᴴ * (X * U) = Matrix.diagonal (fun i => (v i : ℂ)) := by
          simpa only [Matrix.mul_assoc] using hv
        rw [← Matrix.mul_assoc X U ((E_std (e.symm k))ᴴ * (U ⊗ₖ U)ᴴ),
          ← Matrix.mul_assoc Uᴴ (X * U), hUXU]
      simp only [CPTPChannel.apply, Φ]
      rw [Finset.sum_congr rfl fun k _ => hterm k, ← Matrix.sum_mul, ← Matrix.mul_sum]
      congr 1; congr 1
      rw [Fintype.sum_equiv e.symm _ (fun i₀ =>
        E_std i₀ * Matrix.diagonal (fun i => (v i : ℂ)) * (E_std i₀)ᴴ) (fun _ => rfl)]
      ext p q
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, E_std, Matrix.of_apply, D2]
      by_cases hpq : p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1
      · rcases hpq with ⟨hp, hq, hpq1⟩
        have hqp2 : q.2 = p.2 := hq.symm.trans (hpq1.symm.trans hp)
        simp only [hp, hq, hqp2, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single p.1]
          · simp [hp]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i₀ _ hi₀
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hp1 : p.1 = i₀
          · exact absurd hp1.symm hi₀
          · have hp2 : p.2 ≠ i₀ := hp ▸ hp1
            simp [hp2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hpq, ↓reduceIte]
        refine Finset.sum_eq_zero fun i₀ _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : p.1 = i₀ ∧ p.2 = i₀ ∧ x = i₀
        · by_cases h2 : q.1 = i₀ ∧ q.2 = i₀ ∧ x = i₀
          · exact absurd ⟨h1.1.trans h1.2.1.symm, h2.1.trans h2.2.1.symm, h1.1.trans h2.1.symm⟩ hpq
          · simp [h2]
        · simp [h1]
    rw [hΦX]
    -- Compute partialTraceB and partialTraceA of (U ⊗ₖ U) * D2 * (U ⊗ₖ U)ᴴ
    have hU_col : ∀ a' : d, ∑ b : d, U b a' * star (U b a') = 1 := by
      intro a'
      have h := congrFun (congrFun hU1 a') a'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h
      calc ∑ b : d, U b a' * star (U b a')
          = ∑ b : d, star (U b a') * U b a' := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = 1 := h
    constructor
    · ext a j
      simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, D2]
      have hinner : ∀ b : d,
          ∑ q : d × d, (∑ p : d × d, U a p.1 * U b p.2 *
            (if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1 then (v p.1 : ℂ) else 0)) *
            star (U j q.1 * U b q.2) =
          ∑ a' : d, (U a a' * (v a' : ℂ) * star (U j a')) * (U b a' * star (U b a')) := by
        intro b
        rw [Fintype.sum_prod_type]
        have hq_diag : ∀ q₁ : d,
            ∑ q₂ : d, (∑ p : d × d, U a p.1 * U b p.2 *
              (if p.1 = p.2 ∧ q₁ = q₂ ∧ p.1 = q₁ then (v p.1 : ℂ) else 0)) *
              star (U j q₁ * U b q₂) =
            (U a q₁ * (v q₁ : ℂ) * star (U j q₁)) * (U b q₁ * star (U b q₁)) := by
          intro q₁
          rw [Finset.sum_eq_single q₁]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single q₁]
            · rw [Finset.sum_eq_single q₁]
              · simp only [and_self, ↓reduceIte, star_mul]; ring
              · intro p₂ _ hp₂; simp [hp₂.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p₁ _ hp₁
              refine Finset.sum_eq_zero fun p₂ _ => ?_
              simp [hp₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q₂ _ hq₂
            have h0 : ∑ p : d × d, U a p.1 * U b p.2 *
                (if p.1 = p.2 ∧ q₁ = q₂ ∧ p.1 = q₁ then (v p.1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun p _ => ?_
              simp [hq₂.symm]
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact Finset.sum_congr rfl fun q₁ _ => hq_diag q₁
      rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_comm]
      have hX_entry : X a j = ∑ a' : d, U a a' * (v a' : ℂ) * star (U j a') := by
        rw [hX]
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_assoc]
      rw [hX_entry]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Finset.mul_sum, hU_col a', mul_one]
    · ext a j
      simp only [partialTraceA, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, D2]
      have hinner : ∀ b : d,
          ∑ q : d × d, (∑ p : d × d, U b p.1 * U a p.2 *
            (if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1 then (v p.1 : ℂ) else 0)) *
            star (U b q.1 * U j q.2) =
          ∑ a' : d, (U a a' * (v a' : ℂ) * star (U j a')) * (U b a' * star (U b a')) := by
        intro b
        rw [Fintype.sum_prod_type]
        have hq_diag : ∀ q₁ : d,
            ∑ q₂ : d, (∑ p : d × d, U b p.1 * U a p.2 *
              (if p.1 = p.2 ∧ q₁ = q₂ ∧ p.1 = q₁ then (v p.1 : ℂ) else 0)) *
              star (U b q₁ * U j q₂) =
            (U a q₁ * (v q₁ : ℂ) * star (U j q₁)) * (U b q₁ * star (U b q₁)) := by
          intro q₁
          rw [Finset.sum_eq_single q₁]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single q₁]
            · rw [Finset.sum_eq_single q₁]
              · simp only [and_self, ↓reduceIte, star_mul]; ring
              · intro p₂ _ hp₂; simp [hp₂.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p₁ _ hp₁
              refine Finset.sum_eq_zero fun p₂ _ => ?_
              simp [hp₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q₂ _ hq₂
            have h0 : ∑ p : d × d, U b p.1 * U a p.2 *
                (if p.1 = p.2 ∧ q₁ = q₂ ∧ p.1 = q₁ then (v p.1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun p _ => ?_
              simp [hq₂.symm]
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact Finset.sum_congr rfl fun q₁ _ => hq_diag q₁
      rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_comm]
      have hX_entry : X a j = ∑ a' : d, U a a' * (v a' : ℂ) * star (U j a') := by
        rw [hX]
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_assoc]
      rw [hX_entry]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Finset.mul_sum, hU_col a', mul_one]
  obtain ⟨hBρ, hAρ⟩ := hbroad_diag ρ r hρ_diag
  obtain ⟨hBσ, hAσ⟩ := hbroad_diag σ s hσ_diag
  exact ⟨Φ, hBρ, hAρ, hBσ, hAσ⟩

end Converse

section ForwardHelpers

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Square root and inverse square root of a positive definite matrix `M : Matrix d d ℂ`. -/
private theorem posDef_sqrt {M : Matrix d d ℂ} (hM : M.PosDef) :
    ∃ S S_inv : Matrix d d ℂ,
      S.PosDef ∧ S_inv.PosDef ∧
      S * S = M ∧ S * S_inv = 1 ∧ S_inv * S = 1 := by
  let U : Matrix d d ℂ := hM.1.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  let r : d → ℝ := hM.1.eigenvalues
  have hr_pos : ∀ i : d, 0 < r i := hM.eigenvalues_pos
  have hM_spec : M = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := by
    have h := hM.1.spectral_theorem
    simpa [U, r, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  let S : Matrix d d ℂ := U * Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) * Uᴴ
  let S_inv : Matrix d d ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) * Uᴴ
  have hS_pos : S.PosDef := by
    rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · change Sᴴ = S
      have hD : (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))).IsHermitian := by
        ext i j; by_cases h : i = j <;> simp [h, eq_comm]
      calc (U * Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) * Uᴴ)ᴴ
          = U * (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)))ᴴ * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = S := by rw [hD.eq]
    · intro x hx
      let y := Uᴴ *ᵥ x
      have hy : y ≠ 0 := fun h => hx (DFunLike.coe_injective (by
        calc (⇑x : d → ℂ) = (U * Uᴴ) *ᵥ ⇑x := by rw [hU2, Matrix.one_mulVec]
          _ = U *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h, Matrix.mulVec_zero]))
      have hquad : star (⇑x) ⬝ᵥ S *ᵥ ⇑x = ∑ i : d, (Real.sqrt (r i) : ℂ) * (star (y i) * y i) := by
        calc star (⇑x) ⬝ᵥ S *ᵥ ⇑x
            = star (⇑x) ⬝ᵥ U *ᵥ (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) *ᵥ (Uᴴ *ᵥ ⇑x)) := by
              simp only [S, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (star (⇑x) ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) *ᵥ (Uᴴ *ᵥ ⇑x)) := by
              rw [Matrix.dotProduct_mulVec]
          _ = star y ⬝ᵥ (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) *ᵥ y) := by
              simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = ∑ i : d, (Real.sqrt (r i) : ℂ) * (star (y i) * y i) := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_eq : (x.sum fun i xi => x.sum fun j xj => star xi * S i j * xj) =
          star (⇑x) ⬝ᵥ S *ᵥ ⇑x := by
        rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
        calc (∑ i : d, x.sum fun j xj => star (x i) * S i j * xj)
            = ∑ i : d, ∑ j : d, star (x i) * S i j * x j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact Finsupp.sum_fintype x _ (fun _ => by simp)
          _ = star (⇑x) ⬝ᵥ S *ᵥ ⇑x := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
              rfl
      rw [hsum_eq, hquad]
      have hy_ex : ∃ i₀ : d, y i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hy (funext h)
      obtain ⟨i₀, hi₀⟩ := hy_ex
      have hre : 0 < (∑ i : d, (Real.sqrt (r i) : ℂ) * (star (y i) * y i)).re := by
        simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · refine mul_nonneg (Real.sqrt_nonneg _) ?_
          simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        · refine mul_pos (Real.sqrt_pos.mpr (hr_pos i₀)) ?_
          simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          by_cases hr : (y i₀).re = 0
          · have hi : (y i₀).im ≠ 0 := fun h => hi₀ (Complex.ext hr h)
            exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
          · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
      rw [Complex.lt_def]
      refine ⟨by simpa [Complex.zero_re] using hre, ?_⟩
      rw [Complex.zero_im]
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have hS_inv_pos : S_inv.PosDef := by
    rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · change S_invᴴ = S_inv
      have hD : (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ))).IsHermitian := by
        ext i j; by_cases h : i = j <;> simp [h, eq_comm]
      calc (U * Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) * Uᴴ)ᴴ
          = U * (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)))ᴴ * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = S_inv := by rw [hD.eq]
    · intro x hx
      let y := Uᴴ *ᵥ x
      have hy : y ≠ 0 := fun h => hx (DFunLike.coe_injective (by
        calc (⇑x : d → ℂ) = (U * Uᴴ) *ᵥ ⇑x := by rw [hU2, Matrix.one_mulVec]
          _ = U *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h, Matrix.mulVec_zero]))
      have hquad : star (⇑x) ⬝ᵥ S_inv *ᵥ ⇑x =
          ∑ i : d, ((Real.sqrt (r i))⁻¹ : ℂ) * (star (y i) * y i) := by
        calc star (⇑x) ⬝ᵥ S_inv *ᵥ ⇑x
            = star (⇑x) ⬝ᵥ U *ᵥ (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) *ᵥ (Uᴴ *ᵥ ⇑x)) := by
              simp only [S_inv, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (star (⇑x) ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) *ᵥ (Uᴴ *ᵥ ⇑x)) := by
              rw [Matrix.dotProduct_mulVec]
          _ = star y ⬝ᵥ (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) *ᵥ y) := by
              simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = ∑ i : d, ((Real.sqrt (r i))⁻¹ : ℂ) * (star (y i) * y i) := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_eq : (x.sum fun i xi => x.sum fun j xj => star xi * S_inv i j * xj) =
          star (⇑x) ⬝ᵥ S_inv *ᵥ ⇑x := by
        rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
        calc (∑ i : d, x.sum fun j xj => star (x i) * S_inv i j * xj)
            = ∑ i : d, ∑ j : d, star (x i) * S_inv i j * x j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact Finsupp.sum_fintype x _ (fun _ => by simp)
          _ = star (⇑x) ⬝ᵥ S_inv *ᵥ ⇑x := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
              rfl
      rw [hsum_eq, hquad]
      have hy_ex : ∃ i₀ : d, y i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hy (funext h)
      obtain ⟨i₀, hi₀⟩ := hy_ex
      have hre : 0 < (∑ i : d, ((Real.sqrt (r i))⁻¹ : ℂ) * (star (y i) * y i)).re := by
        simp only [Complex.re_sum, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
          simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        · refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hr_pos i₀))) ?_
          simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          by_cases hr : (y i₀).re = 0
          · have hi : (y i₀).im ≠ 0 := fun h => hi₀ (Complex.ext hr h)
            exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
          · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
      rw [Complex.lt_def]
      refine ⟨by simpa [Complex.zero_re] using hre, ?_⟩
      rw [Complex.zero_im]
      simp only [Complex.im_sum, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  refine ⟨S, S_inv, hS_pos, hS_inv_pos, ?_, ?_, ?_⟩
  · calc S * S = U * (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))) * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))) * Uᴴ := by rw [hU1, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hr_pos j))]
      _ = M := hM_spec.symm
  · calc S * S_inv = U * (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ))) * Uᴴ := by
            simp only [S, S_inv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ))) * Uᴴ := by
            rw [hU1, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases h : i = j
          · subst h
            have hne : (Real.sqrt (r i) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hr_pos i)))
            simp [mul_inv_cancel₀ hne]
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  · calc S_inv * S = U * (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))) * Uᴴ := by
            simp only [S, S_inv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (r i) : ℂ))) * Uᴴ := by
            rw [hU1, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases h : i = j
          · subst h
            have hne : (Real.sqrt (r i) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hr_pos i)))
            simp [inv_mul_cancel₀ hne]
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hU2]

/-- If `P : Matrix d d ℂ` is `PosDef` and `S : Matrix d d ℂ` is `PosSemidef` with
`(P * S).trace = 0`, then `S = 0`. -/
private theorem posDef_trace_mul_eq_zero_imp {P S : Matrix d d ℂ}
    (hP : P.PosDef) (hS : S.PosSemidef) (htr : (P * S).trace = 0) : S = 0 := by
  obtain ⟨sqrtP, invSqrtP, hsqrtP, _, hsqP, hinv1, hinv2⟩ := posDef_sqrt hP
  have hconj : (sqrtP * S * sqrtP).PosSemidef := by
    have h := hS.conjTranspose_mul_mul_same sqrtP
    rwa [hsqrtP.1.eq] at h
  have htr2 : (sqrtP * S * sqrtP).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hsqP, htr]
  -- Every diagonal entry of a PosSemidef matrix with trace 0 is 0
  have hdiag0 : ∀ i : d, (sqrtP * S * sqrtP) i i = 0 := by
    intro i
    have hge0 : ∀ j : d, 0 ≤ ((sqrtP * S * sqrtP) j j).re := fun j =>
      (Complex.le_def.mp (hconj.diag_nonneg)).1
    have hsum0 : ∑ j : d, ((sqrtP * S * sqrtP) j j).re = 0 := by
      have := congrArg Complex.re htr2
      simpa [Matrix.trace, Complex.re_sum] using this
    have hre0 : ((sqrtP * S * sqrtP) i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hge0 j)).mp hsum0 i (Finset.mem_univ i)
    have him0 : ((sqrtP * S * sqrtP) i i).im = 0 := by
      have hh := congrFun (congrFun hconj.1.eq i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_re,
        Complex.conj_im] at hh
      linarith
    exact Complex.ext hre0 him0
  -- A PosSemidef matrix with all diagonal entries 0 is 0
  have hPS0 : sqrtP * S * sqrtP = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag0 i
    · have h2 : (sqrtP * S * sqrtP) i j = 0 := by
        have hquad (c : ℂ) : (0 : ℂ) ≤ c * (sqrtP * S * sqrtP) i j +
            star c * (sqrtP * S * sqrtP) j i := by
          let x : d →₀ ℂ := Finsupp.single i 1 + c • Finsupp.single j 1
          have hx := hconj.2 x
          have hsum : (x.sum fun a xa => x.sum fun b xb => star xa * (sqrtP * S * sqrtP) a b * xb) =
              (sqrtP * S * sqrtP) i i + c * (sqrtP * S * sqrtP) i j +
              star c * (sqrtP * S * sqrtP) j i + star c * c * (sqrtP * S * sqrtP) j j := by
            have h1 : ∀ a, (x.sum fun b xb => star (x a) * (sqrtP * S * sqrtP) a b * xb) =
                ∑ b : d, star (x a) * (sqrtP * S * sqrtP) a b * x b := fun a =>
              Finsupp.sum_fintype x _ (fun _ => by simp)
            have h2 : (x.sum fun a xa => x.sum fun b xb => star xa * (sqrtP * S * sqrtP) a b * xb) =
                ∑ a : d, x.sum fun b xb => star (x a) * (sqrtP * S * sqrtP) a b * xb :=
              Finsupp.sum_fintype x _ (fun a => by simp)
            rw [h2]
            simp_rw [h1]
            simp only [x, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Finsupp.single_apply, star_add]
            simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero,
              star_one, ite_mul, zero_mul, one_mul, mul_one]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          rw [hsum, hdiag0 i, hdiag0 j, zero_add, mul_zero, add_zero] at hx
          exact hx
        have hh := congrFun (congrFun hconj.1.eq j) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
        have hre0 : ((sqrtP * S * sqrtP) i j).re = 0 := by
          have ha := (Complex.le_def.mp (hquad 1)).1
          have hb := (Complex.le_def.mp (hquad (-1))).1
          rw [← hh] at ha hb
          simp only [Complex.zero_re, Complex.add_re, one_mul, star_one, neg_mul, star_neg,
            Complex.neg_re, Complex.conj_re] at ha hb
          linarith
        have him0 : ((sqrtP * S * sqrtP) i j).im = 0 := by
          have ha := (Complex.le_def.mp (hquad Complex.I)).1
          have hb := (Complex.le_def.mp (hquad (-Complex.I))).1
          rw [← hh] at ha hb
          simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            zero_mul, one_mul, zero_sub, Complex.star_def, Complex.conj_I, Complex.neg_re,
            Complex.neg_im, neg_zero, neg_neg, Complex.conj_re, Complex.conj_im, mul_neg] at ha hb
          linarith
        exact Complex.ext hre0 him0
      exact h2
  calc S = (invSqrtP * sqrtP) * S * (sqrtP * invSqrtP) := by rw [hinv2, hinv1, Matrix.one_mul,
        Matrix.mul_one]
    _ = invSqrtP * (sqrtP * S * sqrtP) * invSqrtP := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hPS0, Matrix.mul_zero, Matrix.zero_mul]

/-- If `P : Matrix d d ℂ` is `PosDef`, `1 - C * Cᴴ` is `PosSemidef`, and `(P * (1 - C)).trace = 0`,
then `C = 1`. -/
private theorem posDef_trace_mul_one_sub_eq_zero {P C : Matrix d d ℂ}
    (hP : P.PosDef) (hC : (1 - C * Cᴴ).PosSemidef) (htr : (P * (1 - C)).trace = 0) :
    C = 1 := by
  let S : Matrix d d ℂ := (1 - C) * (1 - C)ᴴ + (1 - C * Cᴴ)
  have h1C_pos : ((1 - C) * (1 - C)ᴴ).PosSemidef := by
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same (1 - C)
    simpa only [Matrix.mul_one] using h
  have hS_pos : S.PosSemidef := h1C_pos.add hC
  have hS_eq : S = (1 - C) + (1 - C)ᴴ := by
    dsimp only [S]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have htr_conj : (P * (1 - C)ᴴ).trace = 0 := by
    have h1 : (P * (1 - C)ᴴ) = ((1 - C) * P)ᴴ := by
      rw [Matrix.conjTranspose_mul, hP.1.eq]
    rw [h1, Matrix.trace_conjTranspose, Matrix.trace_mul_comm, htr, star_zero]
  have htr_S : (P * S).trace = 0 := by
    rw [hS_eq, Matrix.mul_add, Matrix.trace_add, htr, htr_conj, add_zero]
  have hS0 : S = 0 := posDef_trace_mul_eq_zero_imp hP hS_pos htr_S
  have h1C_tr : ((1 - C) * (1 - C)ᴴ).trace = 0 := by
    have hsum : ((1 - C) * (1 - C)ᴴ).trace + (1 - C * Cᴴ).trace = 0 := by
      rw [← Matrix.trace_add]; change S.trace = 0; rw [hS0, Matrix.trace_zero]
    have h1 : 0 ≤ ((1 - C) * (1 - C)ᴴ).trace.re := by
      have h0 := (Complex.le_def.mp h1C_pos.trace_nonneg).1
      rw [Complex.zero_re] at h0
      exact h0
    have h2 : 0 ≤ (1 - C * Cᴴ).trace.re := by
      have h0 := (Complex.le_def.mp hC.trace_nonneg).1
      rw [Complex.zero_re] at h0
      exact h0
    have him1 : ((1 - C) * (1 - C)ᴴ).trace.im = 0 := by
      have hh : ((1 - C) * (1 - C)ᴴ).trace = star ((1 - C) * (1 - C)ᴴ).trace := by
        conv_lhs => rw [← h1C_pos.1.eq, Matrix.trace_conjTranspose]
      have him := congrArg Complex.im hh
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hre : ((1 - C) * (1 - C)ᴴ).trace.re + (1 - C * Cᴴ).trace.re = 0 := by
      simpa [Complex.add_re] using congrArg Complex.re hsum
    refine Complex.ext ?_ him1
    rw [Complex.zero_re]; linarith
  have h1C0 : 1 - C = 0 := by
    ext i j
    let M : Matrix d d ℂ := (1 - C) * (1 - C)ᴴ
    have hdiag_le : ∀ i₀ : d, 0 ≤ (M i₀ i₀).re := fun i₀ => by
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      exact Finset.sum_nonneg fun x _ => by
        rw [mul_neg, sub_neg_eq_add]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hsum0 : ∑ i₀ : d, (M i₀ i₀).re = 0 := by
      simpa [M, Matrix.trace, Complex.re_sum] using congrArg Complex.re h1C_tr
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i₀ _ => hdiag_le i₀)).mp hsum0 i
      (Finset.mem_univ i)
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at h0
    have hterm : ∑ x : d, (((1 - C) i x).re * ((1 - C) i x).re +
        ((1 - C) i x).im * ((1 - C) i x).im) = 0 := by
      convert h0 using 2 with x
      rw [mul_neg, sub_neg_eq_add]
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp hterm j
      (Finset.mem_univ j)
    have hre0 : ((1 - C) i j).re = 0 := by nlinarith
    have him0 : ((1 - C) i j).im = 0 := by nlinarith
    exact Complex.ext hre0 him0
  exact (sub_eq_zero.mp h1C0).symm

/-- If `R * Rᴴ = 0` for any matrix `R : Matrix α β ℂ`, then `R = 0`. -/
private theorem mul_conjTranspose_eq_zero_imp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {R : Matrix α β ℂ} (h : R * Rᴴ = 0) : R = 0 := by
  ext i j
  have hdiag : (R * Rᴴ) i i = 0 := by rw [h, Matrix.zero_apply]
  have hre : (∑ k : β, ((R i k).re * (R i k).re + (R i k).im * (R i k).im)) = 0 := by
    have h0 := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re] at h0
    convert h0 using 2 with k
    rw [mul_neg, sub_neg_eq_add]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp hre j (Finset.mem_univ j)
  refine Complex.ext ?_ ?_
  · simp only [Matrix.zero_apply, Complex.zero_re]; nlinarith
  · simp only [Matrix.zero_apply, Complex.zero_im]; nlinarith

end ForwardHelpers

section PosDefCore

/-- If a CPTP channel broadcasts two positive definite density matrices `A` and `B`, then `A` and
`B` commute. -/
private theorem no_broadcasting_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CPTPChannel V} {A B : Matrix V V ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hBc : Broadcasts Φ A B) : A * B = B * A := by
  obtain ⟨sqrtA, invSqrtA, hsqrtA_pos, hinvA_pos, hsqA, hinvA1, hinvA2⟩ := posDef_sqrt hA
  obtain ⟨sqrtB, invSqrtB, hsqrtB_pos, hinvB_pos, hsqB, hinvB1, hinvB2⟩ := posDef_sqrt hB
  let X : Matrix V V ℂ := sqrtA * sqrtB
  have hXX_eq : X * Xᴴ = sqrtA * B * sqrtA := by
    calc X * Xᴴ = sqrtA * (sqrtB * sqrtBᴴ) * sqrtAᴴ := by
          simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = sqrtA * B * sqrtA := by rw [hsqrtB_pos.1.eq, hsqrtA_pos.1.eq, hsqB]
  have hXX_pos : (X * Xᴴ).PosDef := by
    rw [hXX_eq, Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · change (sqrtA * B * sqrtA)ᴴ = sqrtA * B * sqrtA
      simp only [Matrix.conjTranspose_mul, hsqrtA_pos.1.eq, hB.1.eq, Matrix.mul_assoc]
    · intro x hx
      let y : V →₀ ℂ := Finsupp.equivFunOnFinite.symm (sqrtA *ᵥ ⇑x)
      have hy : y ≠ 0 := fun h => hx (DFunLike.coe_injective (by
        have hy0 : sqrtA *ᵥ ⇑x = 0 := by
          have := congrArg (fun z : V →₀ ℂ => (⇑z : V → ℂ)) h
          simpa [y] using this
        calc (⇑x : V → ℂ) = (invSqrtA * sqrtA) *ᵥ ⇑x := by rw [hinvA2, Matrix.one_mulVec]
          _ = invSqrtA *ᵥ (sqrtA *ᵥ ⇑x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hy0, Matrix.mulVec_zero]))
      have hquad : (x.sum fun i xi => x.sum fun j xj => star xi * (sqrtA * B * sqrtA) i j * xj) =
          (y.sum fun i yi => y.sum fun j yj => star yi * B i j * yj) := by
        have hx1 : (x.sum fun i xi => x.sum fun j xj => star xi * (sqrtA * B * sqrtA) i j * xj) =
            star (⇑x) ⬝ᵥ (sqrtA * B * sqrtA) *ᵥ ⇑x := by
          rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
          calc (∑ i : V, x.sum fun j xj => star (x i) * (sqrtA * B * sqrtA) i j * xj)
              = ∑ i : V, ∑ j : V, star (x i) * (sqrtA * B * sqrtA) i j * x j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact Finsupp.sum_fintype x _ (fun _ => by simp)
            _ = star (⇑x) ⬝ᵥ (sqrtA * B * sqrtA) *ᵥ ⇑x := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]; rfl
        have hy1 : (y.sum fun i yi => y.sum fun j yj => star yi * B i j * yj) =
            star (⇑y) ⬝ᵥ B *ᵥ ⇑y := by
          rw [Finsupp.sum_fintype y _ (fun _ => by simp)]
          calc (∑ i : V, y.sum fun j yj => star (y i) * B i j * yj)
              = ∑ i : V, ∑ j : V, star (y i) * B i j * y j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact Finsupp.sum_fintype y _ (fun _ => by simp)
            _ = star (⇑y) ⬝ᵥ B *ᵥ ⇑y := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]; rfl
        rw [hx1, hy1]
        have hy_coe : (⇑y : V → ℂ) = sqrtA *ᵥ ⇑x := by ext i; simp [y]
        rw [hy_coe]
        calc star (⇑x) ⬝ᵥ (sqrtA * B * sqrtA) *ᵥ ⇑x
            = star (⇑x) ⬝ᵥ sqrtA *ᵥ (B *ᵥ (sqrtA *ᵥ ⇑x)) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (star (⇑x) ᵥ* sqrtA) ⬝ᵥ (B *ᵥ (sqrtA *ᵥ ⇑x)) := Matrix.dotProduct_mulVec _ _ _
          _ = star (sqrtA *ᵥ ⇑x) ⬝ᵥ (B *ᵥ (sqrtA *ᵥ ⇑x)) := by
              simp only [Matrix.star_mulVec, hsqrtA_pos.1.eq]
      rw [hquad]
      exact hB.2 hy
  obtain ⟨P, P_inv, hP_pos, hP_inv_pos, hsqP, hinvP1, hinvP2⟩ := posDef_sqrt hXX_pos
  let V_u : Matrix V V ℂ := P_inv * X
  have hPV : P * V_u = sqrtA * sqrtB := by
    calc P * V_u = (P * P_inv) * X := by simp only [V_u, Matrix.mul_assoc]
      _ = sqrtA * sqrtB := by rw [hinvP1, Matrix.one_mul]
  have hVu1 : V_u * V_uᴴ = 1 := by
    calc V_u * V_uᴴ = P_inv * (X * Xᴴ) * P_invᴴ := by
          simp only [V_u, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (P_inv * P) * (P * P_inv) := by
          rw [← hsqP, hP_inv_pos.1.eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinvP2, hinvP1, Matrix.one_mul]
  have hVu2 : V_uᴴ * V_u = 1 := by
    have hdet : IsUnit V_u.det := isUnit_iff_exists_inv.mpr ⟨(V_uᴴ).det, by
      rw [← Matrix.det_mul, hVu1, Matrix.det_one]⟩
    have hinv : V_uᴴ = V_u⁻¹ := by
      calc V_uᴴ = (V_u⁻¹ * V_u) * V_uᴴ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = V_u⁻¹ := by rw [Matrix.mul_assoc, hVu1, Matrix.mul_one]
    rw [hinv, Matrix.nonsing_inv_mul _ hdet]
  -- Factorization helper: if R₀ * R₀ᴴ = A, R₁ * R₁ᴴ = B, and (R₁ * R₀ᴴ).trace = P.trace,
  -- then R₁ = (sqrtB * V_uᴴ * invSqrtA) * R₀.
  have hfactor : ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] (R₀ R₁ : Matrix V ι ℂ),
      R₀ * R₀ᴴ = A → R₁ * R₁ᴴ = B → (R₁ * R₀ᴴ).trace = P.trace →
      R₁ = (sqrtB * V_uᴴ * invSqrtA) * R₀ := by
    intro ι _ _ R₀ R₁ hR₀ hR₁ hRtr
    let U₀ : Matrix V ι ℂ := invSqrtA * R₀
    let U₁ : Matrix V ι ℂ := invSqrtB * R₁
    let C : Matrix V V ℂ := V_u * U₁ * U₀ᴴ
    have hU₀ : U₀ * U₀ᴴ = 1 := by
      calc U₀ * U₀ᴴ = invSqrtA * (R₀ * R₀ᴴ) * invSqrtAᴴ := by
            simp only [U₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = invSqrtA * (sqrtA * sqrtA) * invSqrtA := by
            rw [hR₀, hsqA, hinvA_pos.1.eq]
        _ = (invSqrtA * sqrtA) * (sqrtA * invSqrtA) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinvA2, hinvA1, Matrix.one_mul]
    have hU₁ : U₁ * U₁ᴴ = 1 := by
      calc U₁ * U₁ᴴ = invSqrtB * (R₁ * R₁ᴴ) * invSqrtBᴴ := by
            simp only [U₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = invSqrtB * (sqrtB * sqrtB) * invSqrtB := by
            rw [hR₁, hsqB, hinvB_pos.1.eq]
        _ = (invSqrtB * sqrtB) * (sqrtB * invSqrtB) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinvB2, hinvB1, Matrix.one_mul]
    have hQ₀_pos : (1 - U₀ᴴ * U₀).PosSemidef := by
      let Q₀ : Matrix ι ι ℂ := 1 - U₀ᴴ * U₀
      have hQ₀_eq : Q₀ * Q₀ᴴ = 1 - U₀ᴴ * U₀ := by
        have hQ₀_herm : Q₀ᴴ = Q₀ := by
          simp only [Q₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hQ₀_herm]
        calc (1 - U₀ᴴ * U₀) * (1 - U₀ᴴ * U₀)
            = 1 - U₀ᴴ * U₀ - U₀ᴴ * U₀ + U₀ᴴ * (U₀ * U₀ᴴ) * U₀ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]
              abel
          _ = 1 - U₀ᴴ * U₀ := by rw [hU₀, Matrix.mul_one]; abel
      rw [← hQ₀_eq]
      simpa only [Matrix.mul_one] using Matrix.PosSemidef.mul_mul_conjTranspose_same
        Matrix.PosSemidef.one Q₀
    have hC_pos : (1 - C * Cᴴ).PosSemidef := by
      have hC_eq : 1 - C * Cᴴ = (V_u * U₁) * (1 - U₀ᴴ * U₀) * (V_u * U₁)ᴴ := by
        symm
        calc (V_u * U₁) * (1 - U₀ᴴ * U₀) * (V_u * U₁)ᴴ
            = V_u * (U₁ * U₁ᴴ) * V_uᴴ - (V_u * U₁ * U₀ᴴ) * (U₀ * U₁ᴴ * V_uᴴ) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
                Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 - C * Cᴴ := by
              rw [hU₁, Matrix.mul_one, hVu1]
              simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
      rw [hC_eq]
      exact hQ₀_pos.mul_mul_conjTranspose_same (V_u * U₁)
    have hC_tr : (P * (1 - C)).trace = 0 := by
      have hPC : (P * C).trace = P.trace := by
        calc (P * C).trace
            = ((P * V_u) * invSqrtB * R₁ * R₀ᴴ * invSqrtA).trace := by
              simp only [C, U₁, U₀, Matrix.conjTranspose_mul, hinvA_pos.1.eq, Matrix.mul_assoc]
          _ = (sqrtA * (sqrtB * invSqrtB) * R₁ * R₀ᴴ * invSqrtA).trace := by
              rw [hPV]; simp only [Matrix.mul_assoc]
          _ = (sqrtA * (R₁ * R₀ᴴ) * invSqrtA).trace := by
              rw [hinvB1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = ((R₁ * R₀ᴴ) * (invSqrtA * sqrtA)).trace := by
              rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
          _ = P.trace := by rw [hinvA2, Matrix.mul_one, hRtr]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hPC, sub_self]
    have hC_one : C = 1 := posDef_trace_mul_one_sub_eq_zero hP_pos hC_pos hC_tr
    have hU₁U₀ : U₁ * U₀ᴴ = V_uᴴ := by
      calc U₁ * U₀ᴴ = (V_uᴴ * V_u) * (U₁ * U₀ᴴ) := by rw [hVu2, Matrix.one_mul]
        _ = V_uᴴ * C := by simp only [C, Matrix.mul_assoc]
        _ = V_uᴴ := by rw [hC_one, Matrix.mul_one]
    have hD_zero : (U₁ - V_uᴴ * U₀) * (U₁ - V_uᴴ * U₀)ᴴ = 0 := by
      have hU₀U₁ : U₀ * U₁ᴴ = V_u := by
        have h := congrArg Matrix.conjTranspose hU₁U₀
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
      calc (U₁ - V_uᴴ * U₀) * (U₁ - V_uᴴ * U₀)ᴴ
          = U₁ * U₁ᴴ - (U₁ * U₀ᴴ) * V_u - V_uᴴ * (U₀ * U₁ᴴ) + V_uᴴ * (U₀ * U₀ᴴ) * V_u := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            abel
        _ = 1 - V_uᴴ * V_u - V_uᴴ * V_u + V_uᴴ * 1 * V_u := by
            rw [hU₁, hU₁U₀, hU₀U₁, hU₀]
        _ = 0 := by rw [Matrix.mul_one, hVu2]; abel
    have hU_eq : U₁ = V_uᴴ * U₀ := sub_eq_zero.mp (mul_conjTranspose_eq_zero_imp hD_zero)
    calc R₁ = (sqrtB * invSqrtB) * R₁ := by rw [hinvB1, Matrix.one_mul]
      _ = sqrtB * U₁ := by simp only [U₁, Matrix.mul_assoc]
      _ = (sqrtB * V_uᴴ * invSqrtA) * R₀ := by
          rw [hU_eq]; simp only [U₀, Matrix.mul_assoc]
  -- Construct purification matrices A₀, A₁, B₀, B₁
  let MkA (Z : Matrix V V ℂ) : Matrix V (V × Fin Φ.m × V) ℂ := fun a p =>
    ∑ x : V, Φ.E p.2.1 (a, p.1) x * Z x p.2.2
  let MkB (Z : Matrix V V ℂ) : Matrix V (V × Fin Φ.m × V) ℂ := fun b p =>
    ∑ x : V, Φ.E p.2.1 (p.1, b) x * Z x p.2.2
  have hMkA_mul : ∀ Z₁ Z₀ : Matrix V V ℂ,
      MkA Z₁ * (MkA Z₀)ᴴ = partialTraceB (Φ.apply (Z₁ * Z₀ᴴ)) := by
    intro Z₁ Z₀
    ext a a'
    have hinner : ∀ (b : V) (k : Fin Φ.m),
        (∑ r : V, (∑ x : V, Φ.E k (a, b) x * Z₁ x r) *
          star (∑ x' : V, Φ.E k (a', b) x' * Z₀ x' r)) =
        ∑ x : V, ∑ x' : V, Φ.E k (a, b) x * (Z₁ * Z₀ᴴ) x x' * (Φ.E k)ᴴ x' (a', b) := by
      intro b k
      simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      have hZ : ∑ r : V, Z₁ x r * star (Z₀ x' r) = (Z₁ * Z₀ᴴ) x x' := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc (∑ r : V, Φ.E k (a, b) x * Z₁ x r * (star (Z₀ x' r) * star (Φ.E k (a', b) x')))
          = Φ.E k (a, b) x * (∑ r : V, Z₁ x r * star (Z₀ x' r)) * star (Φ.E k (a', b) x') := by
            have : ∀ r, Φ.E k (a, b) x * Z₁ x r * (star (Z₀ x' r) * star (Φ.E k (a', b) x')) =
                Φ.E k (a, b) x * (Z₁ x r * star (Z₀ x' r)) * star (Φ.E k (a', b) x') := fun r => by ring
            simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Φ.E k (a, b) x * (Z₁ * Z₀ᴴ) x x' * (Φ.E k)ᴴ x' (a', b) := by rw [hZ]; rfl
    have hlhs : (MkA Z₁ * (MkA Z₀)ᴴ) a a' = ∑ b : V, ∑ k : Fin Φ.m, ∑ r : V,
        (∑ x : V, Φ.E k (a, b) x * Z₁ x r) *
          star (∑ x' : V, Φ.E k (a', b) x' * Z₀ x' r) := by
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply]
      rfl
    have hcomm : (∑ b : V, ∑ k : Fin Φ.m, ∑ r : V,
        (∑ x : V, Φ.E k (a, b) x * Z₁ x r) *
          star (∑ x' : V, Φ.E k (a', b) x' * Z₀ x' r)) =
        ∑ b : V, ∑ k : Fin Φ.m, ∑ x : V, ∑ x' : V,
          Φ.E k (a, b) x * (Z₁ * Z₀ᴴ) x x' * (Φ.E k)ᴴ x' (a', b) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => hinner b k
    rw [hlhs, hcomm]
    simp only [partialTraceB, Matrix.of_apply, CPTPChannel.apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_comm
  have hMkB_mul : ∀ Z₁ Z₀ : Matrix V V ℂ,
      MkB Z₁ * (MkB Z₀)ᴴ = partialTraceA (Φ.apply (Z₁ * Z₀ᴴ)) := by
    intro Z₁ Z₀
    ext b b'
    have hinner : ∀ (a : V) (k : Fin Φ.m),
        (∑ r : V, (∑ x : V, Φ.E k (a, b) x * Z₁ x r) *
          star (∑ x' : V, Φ.E k (a, b') x' * Z₀ x' r)) =
        ∑ x : V, ∑ x' : V, Φ.E k (a, b) x * (Z₁ * Z₀ᴴ) x x' * (Φ.E k)ᴴ x' (a, b') := by
      intro a k
      simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      have hZ : ∑ r : V, Z₁ x r * star (Z₀ x' r) = (Z₁ * Z₀ᴴ) x x' := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc (∑ r : V, Φ.E k (a, b) x * Z₁ x r * (star (Z₀ x' r) * star (Φ.E k (a, b') x')))
          = Φ.E k (a, b) x * (∑ r : V, Z₁ x r * star (Z₀ x' r)) * star (Φ.E k (a, b') x') := by
            have : ∀ r, Φ.E k (a, b) x * Z₁ x r * (star (Z₀ x' r) * star (Φ.E k (a, b') x')) =
                Φ.E k (a, b) x * (Z₁ x r * star (Z₀ x' r)) * star (Φ.E k (a, b') x') := fun r => by ring
            simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Φ.E k (a, b) x * (Z₁ * Z₀ᴴ) x x' * (Φ.E k)ᴴ x' (a, b') := by rw [hZ]; rfl
    have hlhs : (MkB Z₁ * (MkB Z₀)ᴴ) b b' = ∑ a : V, ∑ k : Fin Φ.m, ∑ r : V,
        (∑ x : V, Φ.E k (a, b) x * Z₁ x r) *
          star (∑ x' : V, Φ.E k (a, b') x' * Z₀ x' r) := by
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply]
      rfl
    have hcomm : (∑ a : V, ∑ k : Fin Φ.m, ∑ r : V,
        (∑ x : V, Φ.E k (a, b) x * Z₁ x r) *
          star (∑ x' : V, Φ.E k (a, b') x' * Z₀ x' r)) =
        ∑ a : V, ∑ k : Fin Φ.m, ∑ x : V, ∑ x' : V,
          Φ.E k (a, b) x * (Z₁ * Z₀ᴴ) x x' * (Φ.E k)ᴴ x' (a, b') :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => hinner a k
    rw [hlhs, hcomm]
    simp only [partialTraceA, Matrix.of_apply, CPTPChannel.apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_comm
  have hptB_tr : ∀ R : Matrix (V × V) (V × V) ℂ, (partialTraceB R).trace = R.trace := by
    intro R
    simp only [Matrix.trace, Matrix.diag_apply, partialTraceB, Matrix.of_apply, Fintype.sum_prod_type]
  have hptA_tr : ∀ R : Matrix (V × V) (V × V) ℂ, (partialTraceA R).trace = R.trace := by
    intro R
    simp only [Matrix.trace, Matrix.diag_apply, partialTraceA, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have happly_tr : ∀ Z : Matrix V V ℂ, (Φ.apply Z).trace = Z.trace := by
    intro Z
    simp only [CPTPChannel.apply]
    have h1 : ∀ k : Fin Φ.m, (Φ.E k * Z * (Φ.E k)ᴴ).trace = (((Φ.E k)ᴴ * Φ.E k) * Z).trace := fun k =>
      Matrix.trace_mul_cycle _ _ _
    -- Use Matrix.trace_sum
    calc (∑ k : Fin Φ.m, Φ.E k * Z * (Φ.E k)ᴴ).trace
        = ∑ k : Fin Φ.m, (Φ.E k * Z * (Φ.E k)ᴴ).trace := Matrix.trace_sum _ _
      _ = ∑ k : Fin Φ.m, (((Φ.E k)ᴴ * Φ.E k) * Z).trace := Finset.sum_congr rfl fun k _ => h1 k
      _ = ((∑ k : Fin Φ.m, (Φ.E k)ᴴ * Φ.E k) * Z).trace := by
          rw [← Matrix.trace_sum, Finset.sum_mul]
      _ = Z.trace := by rw [Φ.tp, Matrix.one_mul]
  let A₀ := MkA sqrtA
  let A₁ := MkA (sqrtB * V_uᴴ)
  let B₀ := MkB sqrtA
  let B₁ := MkB (sqrtB * V_uᴴ)
  have hZ₀_eq : sqrtA * sqrtAᴴ = A := by rw [hsqrtA_pos.1.eq, hsqA]
  have hZ₁_eq : (sqrtB * V_uᴴ) * (sqrtB * V_uᴴ)ᴴ = B := by
    calc (sqrtB * V_uᴴ) * (sqrtB * V_uᴴ)ᴴ
        = sqrtB * (V_uᴴ * V_u) * sqrtBᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = B := by rw [hVu2, Matrix.mul_one, hsqrtB_pos.1.eq, hsqB]
  have htr_P : ((sqrtB * V_uᴴ) * sqrtAᴴ).trace = P.trace := by
    rw [hsqrtA_pos.1.eq]
    calc (sqrtB * V_uᴴ * sqrtA).trace
        = (sqrtA * sqrtB * V_uᴴ).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (P * (V_u * V_uᴴ)).trace := by rw [← hPV]; simp only [Matrix.mul_assoc]
      _ = P.trace := by rw [hVu1, Matrix.mul_one]
  let M : Matrix V V ℂ := sqrtB * V_uᴴ * invSqrtA
  have hA_fac : A₁ = M * A₀ := hfactor A₀ A₁
    (by change MkA sqrtA * (MkA sqrtA)ᴴ = A; rw [hMkA_mul, hZ₀_eq, hBc.1])
    (by change MkA (sqrtB * V_uᴴ) * (MkA (sqrtB * V_uᴴ))ᴴ = B; rw [hMkA_mul, hZ₁_eq, hBc.2.2.1])
    (by change (MkA (sqrtB * V_uᴴ) * (MkA sqrtA)ᴴ).trace = P.trace; rw [hMkA_mul, hptB_tr, happly_tr, htr_P])
  have hB_fac : B₁ = M * B₀ := hfactor B₀ B₁
    (by change MkB sqrtA * (MkB sqrtA)ᴴ = A; rw [hMkB_mul, hZ₀_eq, hBc.2.1])
    (by change MkB (sqrtB * V_uᴴ) * (MkB (sqrtB * V_uᴴ))ᴴ = B; rw [hMkB_mul, hZ₁_eq, hBc.2.2.2])
    (by change (MkB (sqrtB * V_uᴴ) * (MkB sqrtA)ᴴ).trace = P.trace; rw [hMkB_mul, hptA_tr, happly_tr, htr_P])
  -- Now compare A₁ and B₁ via the swap operator T on (V × Fin Φ.m × V)
  let U₀ : Matrix V (V × Fin Φ.m × V) ℂ := invSqrtA * A₀
  let K : Matrix V V ℂ := invSqrtA * sqrtB * V_uᴴ
  let T : Matrix (V × Fin Φ.m × V) (V × Fin Φ.m × V) ℂ := fun p q =>
    if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then M q.1 p.1 else 0
  have hU₀_unit : U₀ * U₀ᴴ = 1 := by
    calc U₀ * U₀ᴴ = invSqrtA * (A₀ * A₀ᴴ) * invSqrtAᴴ := by
          simp only [U₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (invSqrtA * sqrtA) * (sqrtA * invSqrtA) := by
          rw [show A₀ * A₀ᴴ = A from by change MkA sqrtA * (MkA sqrtA)ᴴ = A; rw [hMkA_mul, hZ₀_eq, hBc.1]]
          rw [← hsqA, hinvA_pos.1.eq]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinvA2, hinvA1, Matrix.one_mul]
  have hUT : U₀ * T = K * U₀ := by
    have hA₀T : A₀ * T = M * A₀ := by
      ext a q
      rcases q with ⟨b, k, r⟩
      have h1 : (A₀ * T) a (b, k, r) = (M * B₀) b (a, k, r) := by
        rw [Matrix.mul_apply]
        simp only [T, Fintype.sum_prod_type]
        calc (∑ b' : V, ∑ k' : Fin Φ.m, ∑ r' : V,
                A₀ a (b', k', r') * (if k' = k ∧ r' = r then M b b' else 0))
            = ∑ b' : V, M b b' * A₀ a (b', k, r) := by
              refine Finset.sum_congr rfl fun b' _ => ?_
              have hinner : ∀ k' : Fin Φ.m,
                  (∑ r' : V, if k' = k ∧ r' = r then A₀ a (b', k', r') * M b b' else 0) =
                  if k' = k then A₀ a (b', k', r) * M b b' else 0 := fun k' => by
                by_cases hk : k' = k <;> simp [hk]
              simp only [mul_ite, mul_zero]
              rw [Finset.sum_congr rfl fun k' _ => hinner k']
              simp [mul_comm]
          _ = (M * B₀) b (a, k, r) := by
              simp only [Matrix.mul_apply]; rfl
      rw [h1, ← hB_fac, ← hA_fac]
    calc U₀ * T = invSqrtA * (A₀ * T) := by simp only [U₀, Matrix.mul_assoc]
      _ = (invSqrtA * sqrtB * V_uᴴ) * (invSqrtA * A₀) := by
          rw [hA₀T]; simp only [M, Matrix.mul_assoc]
  -- From (U₀ * T) * Q₀ = 0 and U₀ * Tᴴ * U₀ᴴ = Kᴴ, deduce Tᴴ * U₀ᴴ = U₀ᴴ * Kᴴ
  have hT_herm : Tᴴ * U₀ᴴ = U₀ᴴ * Kᴴ := by
    let Q₀ : Matrix (V × Fin Φ.m × V) (V × Fin Φ.m × V) ℂ := 1 - U₀ᴴ * U₀
    have hQ₀_pos : Q₀.PosSemidef := by
      have hQ₀_eq : Q₀ * Q₀ᴴ = Q₀ := by
        have hQ₀_herm : Q₀ᴴ = Q₀ := by
          simp only [Q₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hQ₀_herm]
        calc (1 - U₀ᴴ * U₀) * (1 - U₀ᴴ * U₀)
            = 1 - U₀ᴴ * U₀ - U₀ᴴ * U₀ + U₀ᴴ * (U₀ * U₀ᴴ) * U₀ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]
              abel
          _ = 1 - U₀ᴴ * U₀ := by rw [hU₀_unit, Matrix.mul_one]; abel
      rw [← hQ₀_eq]
      simpa only [Matrix.mul_one] using
        Matrix.PosSemidef.mul_mul_conjTranspose_same Matrix.PosSemidef.one Q₀
    let S : Matrix V V ℂ := (U₀ * T) * Q₀ * (U₀ * T)ᴴ
    have hS_pos : S.PosSemidef := hQ₀_pos.mul_mul_conjTranspose_same (U₀ * T)
    have hS_tr : (A * S).trace = 0 := by
      have hS_zero : S = 0 := by
        calc S = K * (U₀ * (1 - U₀ᴴ * U₀) * U₀ᴴ) * Kᴴ := by
              dsimp only [S, Q₀]; rw [hUT]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = K * (U₀ * U₀ᴴ - (U₀ * U₀ᴴ) * (U₀ * U₀ᴴ)) * Kᴴ := by
              have hsub : U₀ * (1 - U₀ᴴ * U₀) * U₀ᴴ = U₀ * U₀ᴴ - (U₀ * U₀ᴴ) * (U₀ * U₀ᴴ) := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
              rw [hsub]
          _ = 0 := by rw [hU₀_unit, Matrix.one_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul]
      rw [hS_zero, Matrix.mul_zero, Matrix.trace_zero]
    have hS0 : S = 0 := posDef_trace_mul_eq_zero_imp hA hS_pos hS_tr
    have hUTQ : (U₀ * T) * Q₀ = 0 := by
      have h : ((U₀ * T) * Q₀) * ((U₀ * T) * Q₀)ᴴ = 0 := by
        have hQ₀_herm : Q₀ᴴ = Q₀ := by
          simp only [Q₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc ((U₀ * T) * Q₀) * ((U₀ * T) * Q₀)ᴴ
            = (U₀ * T) * (Q₀ * Q₀ᴴ) * (U₀ * T)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = S := by
              have hQ₀_eq : Q₀ * Q₀ᴴ = Q₀ := by
                rw [hQ₀_herm]
                calc (1 - U₀ᴴ * U₀) * (1 - U₀ᴴ * U₀)
                    = 1 - U₀ᴴ * U₀ - U₀ᴴ * U₀ + U₀ᴴ * (U₀ * U₀ᴴ) * U₀ := by
                      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                        Matrix.mul_assoc]
                      abel
                  _ = 1 - U₀ᴴ * U₀ := by rw [hU₀_unit, Matrix.mul_one]; abel
              rw [hQ₀_eq]
          _ = 0 := hS0
      exact mul_conjTranspose_eq_zero_imp h
    have hQTU : Q₀ * (Tᴴ * U₀ᴴ) = 0 := by
      have h := congrArg Matrix.conjTranspose hUTQ
      have hQ₀_herm : Q₀ᴴ = Q₀ := by
        simp only [Q₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.conjTranspose_mul, hQ₀_herm, Matrix.mul_assoc] using h
    have hUTU : (U₀ * T) * U₀ᴴ = K := by
      calc (U₀ * T) * U₀ᴴ = (K * U₀) * U₀ᴴ := by rw [hUT]
        _ = K * (U₀ * U₀ᴴ) := by simp only [Matrix.mul_assoc]
        _ = K := by rw [hU₀_unit, Matrix.mul_one]
    have hUT_proj : U₀ * Tᴴ * U₀ᴴ = Kᴴ := by
      have h := congrArg Matrix.conjTranspose hUTU
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
    have hsub : Tᴴ * U₀ᴴ - U₀ᴴ * (U₀ * Tᴴ * U₀ᴴ) = 0 := by
      calc Tᴴ * U₀ᴴ - U₀ᴴ * (U₀ * Tᴴ * U₀ᴴ)
          = (1 - U₀ᴴ * U₀) * (Tᴴ * U₀ᴴ) := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := hQTU
    rw [sub_eq_zero.mp hsub, hUT_proj]
  -- Now prove M * A = (M * A)ᴴ by taking partial trace over (Fin Φ.m × V)
  have hMA_herm : M * A = (M * A)ᴴ := by
    let ptR (R : Matrix (V × Fin Φ.m × V) (V × Fin Φ.m × V) ℂ) : Matrix V V ℂ := fun b b' =>
      ∑ k : Fin Φ.m, ∑ r : V, R (b, k, r) (b', k, r)
    have hKA : Kᴴ * A = P := by
      calc Kᴴ * A = V_u * sqrtB * invSqrtA * (sqrtA * sqrtA) := by
            simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              hinvA_pos.1.eq, hsqrtB_pos.1.eq, Matrix.mul_assoc, ← hsqA]
        _ = V_u * sqrtB * (invSqrtA * sqrtA) * sqrtA := by simp only [Matrix.mul_assoc]
        _ = V_u * (sqrtB * sqrtA) := by rw [hinvA2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V_u * (P * V_u)ᴴ := by
            rw [hPV]
            simp only [Matrix.conjTranspose_mul, hsqrtA_pos.1.eq, hsqrtB_pos.1.eq]
        _ = (V_u * V_uᴴ) * P := by
            simp only [Matrix.conjTranspose_mul, hP_pos.1.eq, Matrix.mul_assoc]
        _ = P := by rw [hVu1, Matrix.one_mul]
    have hRHS_herm : (ptR (U₀ᴴ * Kᴴ * A * U₀))ᴴ = ptR (U₀ᴴ * Kᴴ * A * U₀) := by
      have hU_herm : (U₀ᴴ * Kᴴ * A * U₀)ᴴ = U₀ᴴ * Kᴴ * A * U₀ := by
        calc (U₀ᴴ * Kᴴ * A * U₀)ᴴ = (U₀ᴴ * (Kᴴ * A) * U₀)ᴴ := by simp only [Matrix.mul_assoc]
          _ = (U₀ᴴ * P * U₀)ᴴ := by rw [hKA]
          _ = U₀ᴴ * P * U₀ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                hP_pos.1.eq, Matrix.mul_assoc]
          _ = U₀ᴴ * Kᴴ * A * U₀ := by rw [← hKA]; simp only [Matrix.mul_assoc]
      ext b b'
      change star (ptR (U₀ᴴ * Kᴴ * A * U₀) b' b) = ptR (U₀ᴴ * Kᴴ * A * U₀) b b'
      simp only [ptR, star_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
      have hh := congrFun (congrFun hU_herm (b, k, r)) (b', k, r)
      simpa [Matrix.conjTranspose_apply] using hh
    have hUAU : U₀ᴴ * A * U₀ = A₀ᴴ * A₀ := by
      calc U₀ᴴ * A * U₀ = A₀ᴴ * invSqrtAᴴ * (sqrtA * sqrtA) * invSqrtA * A₀ := by
            simp only [U₀, Matrix.conjTranspose_mul, hsqA, Matrix.mul_assoc]
        _ = A₀ᴴ * (invSqrtA * sqrtA) * (sqrtA * invSqrtA) * A₀ := by
            rw [hinvA_pos.1.eq]; simp only [Matrix.mul_assoc]
        _ = A₀ᴴ * A₀ := by rw [hinvA2, hinvA1, Matrix.mul_one, Matrix.mul_one]
    have hpt_A₀ : ptR (A₀ᴴ * A₀) = Aᵀ := by
      ext b b'
      have hB_sq : (B₀ * B₀ᴴ) b' b = A b' b := by
        change (MkB sqrtA * (MkB sqrtA)ᴴ) b' b = A b' b
        rw [hMkB_mul, hZ₀_eq, hBc.2.1]
      rw [Matrix.transpose_apply, ← hB_sq]
      simp only [ptR, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hcomm1 : (∑ r : V, ∑ k : Fin Φ.m, ∑ a : V, star (A₀ a (b, k, r)) * A₀ a (b', k, r)) =
          ∑ r : V, ∑ a : V, ∑ k : Fin Φ.m, star (A₀ a (b, k, r)) * A₀ a (b', k, r) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [hcomm1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : A₀ a (b, k, r) = B₀ b (a, k, r) := rfl
      have h2 : A₀ a (b', k, r) = B₀ b' (a, k, r) := rfl
      rw [h1, h2, mul_comm]
    have hLHS_eq : ptR (Tᴴ * U₀ᴴ * A * U₀) = (A * Mᴴ)ᵀ := by
      have hmat : Tᴴ * U₀ᴴ * A * U₀ = Tᴴ * (A₀ᴴ * A₀) := by
        rw [← hUAU]; simp only [Matrix.mul_assoc]
      rw [hmat]
      ext b b'
      simp only [ptR, Matrix.transpose_apply]
      have hmul : ∀ k r, (Tᴴ * (A₀ᴴ * A₀)) (b, k, r) (b', k, r) =
          ∑ b₁ : V, ∑ k₁ : Fin Φ.m, ∑ r₁ : V,
            star (T (b₁, k₁, r₁) (b, k, r)) * (A₀ᴴ * A₀) (b₁, k₁, r₁) (b', k, r) := by
        intro k r
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      simp_rw [hmul]
      have hterm : ∀ (k : Fin Φ.m) (r : V),
          (∑ b₁ : V, ∑ k₁ : Fin Φ.m, ∑ r₁ : V,
            star (T (b₁, k₁, r₁) (b, k, r)) * (A₀ᴴ * A₀) (b₁, k₁, r₁) (b', k, r)) =
          ∑ b₁ : V, star (M b b₁) * (A₀ᴴ * A₀) (b₁, k, r) (b', k, r) := by
        intro k r
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        have hinner : ∀ k₁ : Fin Φ.m,
            (∑ r₁ : V, star (T (b₁, k₁, r₁) (b, k, r)) * (A₀ᴴ * A₀) (b₁, k₁, r₁) (b', k, r)) =
            if k₁ = k then star (M b b₁) * (A₀ᴴ * A₀) (b₁, k₁, r) (b', k, r) else 0 := fun k₁ => by
          by_cases hk : k₁ = k <;> simp [T, hk, apply_ite star]
        rw [Finset.sum_congr rfl fun k₁ _ => hinner k₁]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hterm_sum : (∑ k : Fin Φ.m, ∑ r : V, ∑ b₁ : V, ∑ k₁ : Fin Φ.m, ∑ r₁ : V,
            star (T (b₁, k₁, r₁) (b, k, r)) * (A₀ᴴ * A₀) (b₁, k₁, r₁) (b', k, r)) =
          ∑ k : Fin Φ.m, ∑ r : V, ∑ b₁ : V, star (M b b₁) * (A₀ᴴ * A₀) (b₁, k, r) (b', k, r) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => hterm k r
      rw [hterm_sum]
      calc (∑ k : Fin Φ.m, ∑ r : V, ∑ b₁ : V, star (M b b₁) * (A₀ᴴ * A₀) (b₁, k, r) (b', k, r))
          = ∑ b₁ : V, star (M b b₁) * (∑ k : Fin Φ.m, ∑ r : V, (A₀ᴴ * A₀) (b₁, k, r) (b', k, r)) := by
            rw [Finset.sum_comm]
            have hcomm2 : (∑ r : V, ∑ k : Fin Φ.m, ∑ b₁ : V,
                  star (M b b₁) * (A₀ᴴ * A₀) (b₁, k, r) (b', k, r)) =
                ∑ r : V, ∑ b₁ : V, ∑ k : Fin Φ.m,
                  star (M b b₁) * (A₀ᴴ * A₀) (b₁, k, r) (b', k, r) :=
              Finset.sum_congr rfl fun r _ => Finset.sum_comm
            rw [hcomm2, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = ∑ b₁ : V, star (M b b₁) * Aᵀ b₁ b' := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            have h := congrFun (congrFun hpt_A₀ b₁) b'
            simpa [ptR] using congrArg (star (M b b₁) * ·) h
        _ = ∑ b₁ : V, A b' b₁ * star (M b b₁) := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Matrix.transpose_apply, mul_comm]
    have h_eq : ((A * Mᴴ)ᵀ)ᴴ = (A * Mᴴ)ᵀ := by
      have hmat : Tᴴ * U₀ᴴ * A * U₀ = U₀ᴴ * Kᴴ * A * U₀ := by
        calc Tᴴ * U₀ᴴ * A * U₀ = (Tᴴ * U₀ᴴ) * (A * U₀) := by simp only [Matrix.mul_assoc]
          _ = (U₀ᴴ * Kᴴ) * (A * U₀) := by rw [hT_herm]
          _ = U₀ᴴ * Kᴴ * A * U₀ := by simp only [Matrix.mul_assoc]
      calc ((A * Mᴴ)ᵀ)ᴴ = (ptR (Tᴴ * U₀ᴴ * A * U₀))ᴴ := by rw [hLHS_eq]
        _ = (ptR (U₀ᴴ * Kᴴ * A * U₀))ᴴ := by rw [hmat]
        _ = ptR (U₀ᴴ * Kᴴ * A * U₀) := hRHS_herm
        _ = ptR (Tᴴ * U₀ᴴ * A * U₀) := by rw [hmat]
        _ = (A * Mᴴ)ᵀ := hLHS_eq
    have hAM : A * Mᴴ = (A * Mᴴ)ᴴ := by
      ext i j
      have h := congrFun (congrFun h_eq j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, -Matrix.transpose_mul] using h.symm
    calc M * A = M * Aᴴ := by rw [hA.1.eq]
      _ = (A * Mᴴ)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = A * Mᴴ := hAM.symm
      _ = (M * A)ᴴ := by
          simp only [Matrix.conjTranspose_mul, hA.1.eq]
  -- Finally, M * A = invSqrtA * P * sqrtA, so P commutes with A, hence B commutes with A
  have hPA : P * A = A * P := by
    have hMA_eq : M * A = invSqrtA * P * sqrtA := by
      calc M * A = sqrtB * V_uᴴ * invSqrtA * (sqrtA * sqrtA) := by rw [← hsqA]
        _ = sqrtB * V_uᴴ * sqrtA := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc invSqrtA sqrtA sqrtA, hinvA2, Matrix.one_mul]
        _ = invSqrtA * (sqrtA * sqrtB) * V_uᴴ * sqrtA := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc invSqrtA sqrtA, hinvA2, Matrix.one_mul]
        _ = invSqrtA * (P * V_u) * V_uᴴ * sqrtA := by rw [hPV]
        _ = invSqrtA * P * (V_u * V_uᴴ) * sqrtA := by simp only [Matrix.mul_assoc]
        _ = invSqrtA * P * sqrtA := by rw [hVu1, Matrix.mul_one]
    have hMA_conj : (M * A)ᴴ = sqrtA * P * invSqrtA := by
      rw [hMA_eq]
      simp only [Matrix.conjTranspose_mul, hsqrtA_pos.1.eq, hP_pos.1.eq,
        hinvA_pos.1.eq, Matrix.mul_assoc]
    have heq : invSqrtA * P * sqrtA = sqrtA * P * invSqrtA := by
      rw [← hMA_eq, ← hMA_conj, ← hMA_herm]
    calc P * A = sqrtA * (invSqrtA * P * sqrtA) * sqrtA := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc sqrtA invSqrtA, hinvA1, Matrix.one_mul, ← hsqA]
      _ = sqrtA * (sqrtA * P * invSqrtA) * sqrtA := by rw [heq]
      _ = A * P := by
          simp only [Matrix.mul_assoc, hinvA2, Matrix.mul_one]
          rw [← Matrix.mul_assoc sqrtA sqrtA P, hsqA]
  have hP2A : (sqrtA * B * sqrtA) * A = A * (sqrtA * B * sqrtA) := by
    calc (sqrtA * B * sqrtA) * A = (P * P) * A := by rw [hsqP, ← hXX_eq]
      _ = P * (P * A) := by simp only [Matrix.mul_assoc]
      _ = P * (A * P) := by rw [hPA]
      _ = A * (P * P) := by simp only [← Matrix.mul_assoc, hPA]
      _ = A * (sqrtA * B * sqrtA) := by rw [hsqP, ← hXX_eq]
  have hAsqrt : A * sqrtA = sqrtA * A := by
    rw [← hsqA]; simp only [Matrix.mul_assoc]
  calc A * B = invSqrtA * (sqrtA * A * B * sqrtA) * invSqrtA := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc invSqrtA sqrtA, hinvA2, Matrix.one_mul, hinvA1, Matrix.mul_one]
    _ = invSqrtA * (A * (sqrtA * B * sqrtA)) * invSqrtA := by
        simp only [Matrix.mul_assoc, ← hAsqrt]
    _ = invSqrtA * ((sqrtA * B * sqrtA) * A) * invSqrtA := by rw [hP2A]
    _ = B * A := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc invSqrtA sqrtA, hinvA2, Matrix.one_mul]
        rw [← Matrix.mul_assoc sqrtA A invSqrtA, ← hAsqrt, Matrix.mul_assoc A sqrtA invSqrtA,
          hinvA1, Matrix.mul_one]

end PosDefCore

section ForwardProof

/-- If `M : Matrix d d ℂ` is positive semidefinite and `M i i = 0`, then row `i` and column `i`
of `M` are identically zero. -/
private theorem posSemidef_diag_zero_imp_row_col_zero {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.PosSemidef) {i : d} (hii : M i i = 0) :
    ∀ j : d, M i j = 0 ∧ M j i = 0 := by
  intro j
  have hji : M j i = 0 := by
    by_contra hne
    have hh : star (M i j) = M j i := by
      have := congrFun (congrFun hM.1.eq j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    -- Test with x = Finsupp.single j 1 + c • Finsupp.single i 1 for c = -(M j j).re - 1 ...
    -- Specifically, take c = (-(M j j).re - 1) * star (M j i) / (normSq (M j i))
    let denom : ℝ := (M j i).re * (M j i).re + (M j i).im * (M j i).im
    have hdenom_pos : 0 < denom := by
      by_cases hr : (M j i).re = 0
      · have hi : (M j i).im ≠ 0 := fun h => hne (Complex.ext hr h)
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
    let t : ℝ := -((M j j).re + 1) / (2 * denom)
    let c : ℂ := (t : ℂ) * M i j
    let x : d →₀ ℂ := Finsupp.single j 1 + c • Finsupp.single i 1
    have hx := hM.2 x
    have hsum : (x.sum fun a xa => x.sum fun b xb => star xa * M a b * xb) =
        M j j + c * M j i + star c * M i j + star c * c * M i i := by
      have hsum_all : (x.sum fun a xa => x.sum fun b xb => star xa * M a b * xb) =
          ∑ a : d, ∑ b : d, star (x a) * M a b * x b := by
        rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
        exact Finset.sum_congr rfl fun a _ => Finsupp.sum_fintype x _ (fun _ => by simp)
      rw [hsum_all]
      simp only [x, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finsupp.single_apply, star_add]
      simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero,
        star_one, ite_mul, zero_mul, one_mul, mul_one]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum, hii, mul_zero, add_zero] at hx
    have hre := (Complex.le_def.mp hx).1
    rw [Complex.zero_re] at hre
    have hre_val : (M j j + c * M j i + star c * M i j).re = -1 := by
      have hprod : (c * M j i).re = (t : ℝ) * denom := by
        simp only [c, denom, ← hh, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re,
          Complex.conj_im, mul_neg, sub_neg_eq_add]
        ring
      have hprod2 : (star c * M i j).re = (t : ℝ) * denom := by
        have : star c * M i j = star (c * M j i) := by
          rw [← hh]; simp only [star_mul, star_star, mul_comm]
        rw [this, Complex.star_def, Complex.conj_re, hprod]
      rw [Complex.add_re, Complex.add_re, hprod, hprod2]
      dsimp only [t]
      field_simp [ne_of_gt hdenom_pos]
      ring
    linarith
  have hij : M i j = 0 := by
    have hh : star (M j i) = M i j := by
      have := congrFun (congrFun hM.1.eq i) j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [← hh, hji, star_zero]
  exact ⟨hij, hji⟩

private theorem sum_subtype_eq_sum_dite {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : (a : α) → P a → M) :
    (∑ x : {a : α // P a}, f x.1 x.2) = ∑ a : α, if h : P a then f a h else 0 := by
  have h1 : (∑ a : α, if h : P a then f a h else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then f a h else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => by simp [x.2])

private theorem sum_subtype_eq_sum_ite {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ x : {a : α // P a}, f x.1) = ∑ a : α, if P a then f a else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- **Forward direction of the no-broadcasting theorem**: if a CPTP channel `Φ` broadcasts
density matrices `ρ` and `σ`, then `ρ` and `σ` commute (`ρ * σ = σ * ρ`). -/
theorem no_broadcasting_forward {d : Type*} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hbc : ∃ Φ : CPTPChannel d, Broadcasts Φ ρ σ) : ρ * σ = σ * ρ := by
  obtain ⟨Φ, hΦ⟩ := hbc
  let τ₀ : Matrix d d ℂ := ((1 / 2 : ℝ) : ℂ) • ρ + ((1 - 1 / 2 : ℝ) : ℂ) • σ
  let τ₁ : Matrix d d ℂ := ((1 / 3 : ℝ) : ℂ) • ρ + ((1 - 1 / 3 : ℝ) : ℂ) • σ
  have hτ₀ : IsDensityMatrix τ₀ := by
    have h := isDensityMatrix_convex hρ hσ (t := 1 / 2) (by norm_num) (by norm_num)
    have heq : ((1 - ((1 / 2 : ℝ) : ℂ)) • ρ + ((1 / 2 : ℝ) : ℂ) • σ) = τ₀ := by
      ext i j; simp [τ₀]; norm_num
    rwa [heq] at h
  have hτ₁ : IsDensityMatrix τ₁ := by
    have h := isDensityMatrix_convex hρ hσ (t := 2 / 3) (by norm_num) (by norm_num)
    have heq : ((1 - ((2 / 3 : ℝ) : ℂ)) • ρ + ((2 / 3 : ℝ) : ℂ) • σ) = τ₁ := by
      ext i j; simp [τ₁]; norm_num
    rwa [heq] at h
  have hΦ_τ : Broadcasts Φ τ₀ τ₁ := by
    have h0 := broadcasts_convex hΦ ((1 / 2 : ℝ) : ℂ) ((1 - 1 / 2 : ℝ) : ℂ)
    have h1 := broadcasts_convex hΦ ((1 / 3 : ℝ) : ℂ) ((1 - 1 / 3 : ℝ) : ℂ)
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  -- Spectral decomposition of τ₀
  have hτ₀_herm : τ₀.IsHermitian := hτ₀.1.1
  let U : Matrix d d ℂ := (hτ₀_herm.eigenvectorUnitary : Matrix d d ℂ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hτ₀_herm.eigenvectorUnitary)
  have hU2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_mul_star_self hτ₀_herm.eigenvectorUnitary)
  let r : d → ℝ := hτ₀_herm.eigenvalues
  have hr_nonneg : ∀ i : d, 0 ≤ r i := fun i => hτ₀.1.eigenvalues_nonneg i
  let D₀ : Matrix d d ℂ := Uᴴ * τ₀ * U
  let D₁ : Matrix d d ℂ := Uᴴ * τ₁ * U
  have hD₀_diag : D₀ = Matrix.diagonal (fun i => (r i : ℂ)) := by
    have h := hτ₀_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [D₀, U, r, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hD₀_pos : D₀.PosSemidef := hτ₀.1.conjTranspose_mul_mul_same U
  have hD₁_pos : D₁.PosSemidef := hτ₁.1.conjTranspose_mul_mul_same U
  -- Domination: (4/3) • τ₀ - τ₁ = (1/3) • ρ ≥ 0, and τ₁ - (2/3) • τ₀ = (1/3) • σ ≥ 0
  have hdom_upper : (((4 / 3 : ℝ) : ℂ) • D₀ - D₁).PosSemidef := by
    have hτ_diff : ((4 / 3 : ℝ) : ℂ) • τ₀ - τ₁ = ((1 / 3 : ℝ) : ℂ) • ρ := by
      ext i j; simp only [τ₀, τ₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]; push_cast; ring
    have hD_diff : ((4 / 3 : ℝ) : ℂ) • D₀ - D₁ = Uᴴ * (((4 / 3 : ℝ) : ℂ) • τ₀ - τ₁) * U := by
      simp only [D₀, D₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hD_diff, hτ_diff]
    have hρ_sc : (((1 / 3 : ℝ) : ℂ) • ρ).PosSemidef := by
      have hsm : ((1 / 3 : ℝ) : ℂ) • ρ = (1 / 3 : ℝ) • ρ := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hρ.1.smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hρ_sc.conjTranspose_mul_mul_same U
  have hdom_lower : (D₁ - ((2 / 3 : ℝ) : ℂ) • D₀).PosSemidef := by
    have hτ_diff : τ₁ - ((2 / 3 : ℝ) : ℂ) • τ₀ = ((1 / 3 : ℝ) : ℂ) • σ := by
      ext i j; simp only [τ₀, τ₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]; push_cast; ring
    have hD_diff : D₁ - ((2 / 3 : ℝ) : ℂ) • D₀ = Uᴴ * (τ₁ - ((2 / 3 : ℝ) : ℂ) • τ₀) * U := by
      simp only [D₀, D₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hD_diff, hτ_diff]
    have hσ_sc : (((1 / 3 : ℝ) : ℂ) • σ).PosSemidef := by
      have hsm : ((1 / 3 : ℝ) : ℂ) • σ = (1 / 3 : ℝ) • σ := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hσ.1.smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hσ_sc.conjTranspose_mul_mul_same U
  -- D₁ vanishes outside V = {i : d // 0 < r i}
  have hD₁_diag_zero : ∀ i : d, r i = 0 → D₁ i i = 0 := by
    intro i hri
    have hle1 : 0 ≤ ((((4 / 3 : ℝ) : ℂ) • D₀ - D₁) i i).re := by
      have h0 : (0 : ℂ) ≤ (((4 / 3 : ℝ) : ℂ) • D₀ - D₁) i i := by
        simpa [Finsupp.single_apply] using hdom_upper.2 (Finsupp.single i 1)
      have h0' := (Complex.le_def.mp h0).1
      rw [Complex.zero_re] at h0'
      exact h0'
    have hle2 : 0 ≤ (D₁ i i).re := by
      have h0 : (0 : ℂ) ≤ D₁ i i := by
        simpa [Finsupp.single_apply] using hD₁_pos.2 (Finsupp.single i 1)
      have h0' := (Complex.le_def.mp h0).1
      rw [Complex.zero_re] at h0'
      exact h0'
    have hD₀_ii : D₀ i i = 0 := by rw [hD₀_diag]; simp [hri]
    simp only [Matrix.sub_apply, Matrix.smul_apply, hD₀_ii, smul_zero, zero_sub,
      Complex.neg_re] at hle1
    have him : (D₁ i i).im = 0 := by
      have hh := congrFun (congrFun hD₁_pos.1.eq i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_re,
        Complex.conj_im] at hh
      linarith
    exact Complex.ext (by rw [Complex.zero_re]; linarith) him
  have hD₁_zero : ∀ i j : d, (r i = 0 ∨ r j = 0) → D₁ i j = 0 := by
    intro i j hij
    rcases hij with hi | hj
    · exact (posSemidef_diag_zero_imp_row_col_zero hD₁_pos (hD₁_diag_zero i hi) j).1
    · exact (posSemidef_diag_zero_imp_row_col_zero hD₁_pos (hD₁_diag_zero j hj) i).2
  -- Conjugate Φ by U to get Ψ : CPTPChannel d broadcasting D₀ and D₁
  let W : Matrix (d × d) (d × d) ℂ := Matrix.of fun p q => star (U q.1 p.1) * star (U q.2 p.2)
  have hWW1 : W * Wᴴ = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Fintype.sum_prod_type, star_mul, star_star, Matrix.one_apply, Prod.mk.injEq]
    have h1 : (∑ x : d, ∑ y : d, (star (U x a) * star (U y b)) * (U y b' * U x a')) =
        (∑ x : d, star (U x a) * U x a') * (∑ y : d, star (U y b) * U y b') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have ha : (∑ x : d, star (U x a) * U x a') = if a = a' then 1 else 0 := by
      have h := congrFun (congrFun hU1 a) a'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hb : (∑ y : d, star (U y b) * U y b') = if b = b' then 1 else 0 := by
      have h := congrFun (congrFun hU1 b) b'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [h1, ha, hb]
    by_cases h1' : a = a' <;> by_cases h2' : b = b' <;> simp [h1', h2']
  have hWW2 : Wᴴ * W = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Fintype.sum_prod_type, star_mul, star_star, Matrix.one_apply, Prod.mk.injEq]
    have h1 : (∑ x : d, ∑ y : d, (U a x * U b y) * (star (U b' y) * star (U a' x))) =
        (∑ x : d, U a x * star (U a' x)) * (∑ y : d, U b y * star (U b' y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have h1' : (∑ x : d, ∑ y : d, U b y * U a x * (star (U a' x) * star (U b' y))) =
        (∑ x : d, U a x * star (U a' x)) * (∑ y : d, U b y * star (U b' y)) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have ha : (∑ x : d, U a x * star (U a' x)) = if a = a' then 1 else 0 := by
      have h := congrFun (congrFun hU2 a) a'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hb : (∑ y : d, U b y * star (U b' y)) = if b = b' then 1 else 0 := by
      have h := congrFun (congrFun hU2 b) b'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [h1', ha, hb]
    by_cases h1' : a = a' <;> by_cases h2' : b = b' <;> simp [h1', h2']
  let Ψ : CPTPChannel d :=
    { m := Φ.m
      E := fun k => W * Φ.E k * U
      tp := by
        have hterm : ∀ k : Fin Φ.m, (W * Φ.E k * U)ᴴ * (W * Φ.E k * U) =
            Uᴴ * ((Φ.E k)ᴴ * Φ.E k) * U := fun k => by
          calc (W * Φ.E k * U)ᴴ * (W * Φ.E k * U)
              = Uᴴ * (Φ.E k)ᴴ * (Wᴴ * W) * Φ.E k * U := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = Uᴴ * ((Φ.E k)ᴴ * Φ.E k) * U := by
                rw [hWW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, Φ.tp, Matrix.mul_one, hU1] }
  have hΨ_apply : ∀ Z : Matrix d d ℂ, Ψ.apply Z = W * Φ.apply (U * Z * Uᴴ) * Wᴴ := by
    intro Z
    simp only [Ψ, CPTPChannel.apply]
    have hterm : ∀ k : Fin Φ.m,
        (W * Φ.E k * U) * Z * (W * Φ.E k * U)ᴴ =
        W * (Φ.E k * (U * Z * Uᴴ) * (Φ.E k)ᴴ) * Wᴴ := fun k => by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hptB_W : ∀ R : Matrix (d × d) (d × d) ℂ,
      partialTraceB (W * R * Wᴴ) = Uᴴ * partialTraceB R * U := by
    intro R
    ext a a'
    simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      W, Fintype.sum_prod_type, star_mul, star_star]
    -- Expand (W * R * Wᴴ) (a, b) (a', b)
    have hL : (∑ b : d, ∑ p₁ : d, ∑ p₂ : d,
        (∑ q₁ : d, ∑ q₂ : d, (star (U q₁ a) * star (U q₂ b)) * R (q₁, q₂) (p₁, p₂)) *
          (U p₂ b * U p₁ a')) =
        ∑ q₁ : d, ∑ p₁ : d, ∑ q₂ : d, star (U q₁ a) * R (q₁, q₂) (p₁, q₂) * U p₁ a' := by
      -- Sum over b collapses p₂ = q₂ via hU2
      have hb : ∀ q₂ p₂ : d, ∑ b : d, star (U q₂ b) * U p₂ b = if q₂ = p₂ then 1 else 0 := by
        intro q₂ p₂
        have h := congrFun (congrFun hU2 p₂) q₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm, eq_comm] using h
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : (∑ p₁ : d, ∑ b : d, ∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d,
            star (U q₁ a) * star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * (U p₂ b * U p₁ a')) =
          ∑ q₁ : d, ∑ p₁ : d, ∑ q₂ : d, ∑ p₂ : d,
            (∑ b : d, star (U q₂ b) * U p₂ b) * (star (U q₁ a) * R (q₁, q₂) (p₁, p₂) * U p₁ a') := by
        calc (∑ p₁ : d, ∑ b : d, ∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d,
                star (U q₁ a) * star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * (U p₂ b * U p₁ a'))
            = ∑ p₁ : d, ∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d, ∑ b : d,
                (star (U q₂ b) * U p₂ b) * (star (U q₁ a) * R (q₁, q₂) (p₁, p₂) * U p₁ a') := by
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ p₁ : d, ∑ q₁ : d, ∑ q₂ : d, ∑ p₂ : d, ∑ b : d,
                (star (U q₂ b) * U p₂ b) * (star (U q₁ a) * R (q₁, q₂) (p₁, p₂) * U p₁ a') := by
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.sum_comm]
          _ = ∑ q₁ : d, ∑ p₁ : d, ∑ q₂ : d, ∑ p₂ : d,
                (∑ b : d, star (U q₂ b) * U p₂ b) * (star (U q₁ a) * R (q₁, q₂) (p₁, p₂) * U p₁ a') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ =>
                Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_mul]
      rw [this]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ =>
        Finset.sum_congr rfl fun q₂ _ => ?_
      simp only [hb q₂, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hL]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
    simp only [Finset.sum_mul]
  have hptA_W : ∀ R : Matrix (d × d) (d × d) ℂ,
      partialTraceA (W * R * Wᴴ) = Uᴴ * partialTraceA R * U := by
    intro R
    ext b b'
    simp only [partialTraceA, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      W, Fintype.sum_prod_type, star_mul, star_star]
    have ha : ∀ q₁ p₁ : d, ∑ a : d, star (U q₁ a) * U p₁ a = if q₁ = p₁ then 1 else 0 := by
      intro q₁ p₁
      have h := congrFun (congrFun hU2 p₁) q₁
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm, eq_comm] using h
    have hL : (∑ a : d, ∑ p₁ : d, ∑ p₂ : d,
        (∑ q₁ : d, ∑ q₂ : d, (star (U q₁ a) * star (U q₂ b)) * R (q₁, q₂) (p₁, p₂)) *
          (U p₂ b' * U p₁ a)) =
        ∑ q₂ : d, ∑ p₂ : d, ∑ q₁ : d, star (U q₂ b) * R (q₁, q₂) (q₁, p₂) * U p₂ b' := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : (∑ p₁ : d, ∑ a : d, ∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d,
            star (U q₁ a) * star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * (U p₂ b' * U p₁ a)) =
          ∑ q₂ : d, ∑ p₂ : d, ∑ q₁ : d, ∑ p₁ : d,
            (∑ a : d, star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b') := by
        calc (∑ p₁ : d, ∑ a : d, ∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d,
                star (U q₁ a) * star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * (U p₂ b' * U p₁ a))
            = ∑ p₁ : d, ∑ p₂ : d, ∑ q₁ : d, ∑ q₂ : d, ∑ a : d,
                (star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b') := by
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ q₂ : d, ∑ p₂ : d, ∑ q₁ : d, ∑ p₁ : d, ∑ a : d,
                (star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b') := by
              have hsw1 : ∀ p₁ p₂,
                  (∑ q₁ : d, ∑ q₂ : d, ∑ a : d,
                    (star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b')) =
                  ∑ q₂ : d, ∑ q₁ : d, ∑ a : d,
                    (star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b') :=
                fun p₁ p₂ => Finset.sum_comm
              have hsw2 : ∀ p₁,
                  (∑ p₂ : d, ∑ q₂ : d, ∑ q₁ : d, ∑ a : d,
                    (star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b')) =
                  ∑ q₂ : d, ∑ p₂ : d, ∑ q₁ : d, ∑ a : d,
                    (star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b') :=
                fun p₁ => Finset.sum_comm
              simp_rw [hsw1, hsw2]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
          _ = ∑ q₂ : d, ∑ p₂ : d, ∑ q₁ : d, ∑ p₁ : d,
                (∑ a : d, star (U q₁ a) * U p₁ a) * (star (U q₂ b) * R (q₁, q₂) (p₁, p₂) * U p₂ b') := by
              refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun p₂ _ =>
                Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_mul]
      rw [this]
      refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun p₂ _ =>
        Finset.sum_congr rfl fun q₁ _ => ?_
      simp only [ha q₁, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hL]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have hΨ_bc : Broadcasts Ψ D₀ D₁ := by
    have hUτ₀ : U * D₀ * Uᴴ = τ₀ := by
      calc U * D₀ * Uᴴ = (U * Uᴴ) * τ₀ * (U * Uᴴ) := by simp only [D₀, Matrix.mul_assoc]
        _ = τ₀ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    have hUτ₁ : U * D₁ * Uᴴ = τ₁ := by
      calc U * D₁ * Uᴴ = (U * Uᴴ) * τ₁ * (U * Uᴴ) := by simp only [D₁, Matrix.mul_assoc]
        _ = τ₁ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hΨ_apply, hUτ₀, hptB_W, hΦ_τ.1]
    · rw [hΨ_apply, hUτ₀, hptA_W, hΦ_τ.2.1]
    · rw [hΨ_apply, hUτ₁, hptB_W, hΦ_τ.2.2.1]
    · rw [hΨ_apply, hUτ₁, hptA_W, hΦ_τ.2.2.2]
  -- Show Ψ.E k (a, b) x = 0 whenever (r a = 0 ∨ r b = 0) and 0 < r x
  have hE_vanish_a : ∀ (k : Fin Ψ.m) (a b x : d), r a = 0 → 0 < r x → Ψ.E k (a, b) x = 0 := by
    intro k a b x hra hrx
    have hdiag : (partialTraceB (Ψ.apply D₀)) a a = 0 := by
      rw [hΨ_bc.1, hD₀_diag]; simp [hra]
    have hsum : ∑ k' : Fin Ψ.m, ∑ b' : d, ∑ x' : d,
        r x' * (((Ψ.E k' (a, b') x').re * (Ψ.E k' (a, b') x').re) +
          ((Ψ.E k' (a, b') x').im * (Ψ.E k' (a, b') x').im)) = 0 := by
      have hre := congrArg Complex.re hdiag
      simp only [partialTraceB, Matrix.of_apply, CPTPChannel.apply, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, hD₀_diag, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.zero_re, Complex.re_sum] at hre
      rw [Finset.sum_comm] at hre
      convert hre using 2 with k'
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun x' _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hterm_nonneg : ∀ k' : Fin Ψ.m, ∀ b' x' : d,
        0 ≤ r x' * ((Ψ.E k' (a, b') x').re * (Ψ.E k' (a, b') x').re +
          (Ψ.E k' (a, b') x').im * (Ψ.E k' (a, b') x').im) := fun k' b' x' =>
      mul_nonneg (hr_nonneg x') (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
      Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun x' _ => hterm_nonneg k' b' x')).mp
      hsum k (Finset.mem_univ k)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ =>
      Finset.sum_nonneg fun x' _ => hterm_nonneg k b' x')).mp hk b (Finset.mem_univ b)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hterm_nonneg k b x')).mp
      hb x (Finset.mem_univ x)
    have hsq0 : (Ψ.E k (a, b) x).re * (Ψ.E k (a, b) x).re +
        (Ψ.E k (a, b) x).im * (Ψ.E k (a, b) x).im = 0 :=
      (mul_eq_zero.mp hx).resolve_left (ne_of_gt hrx)
    exact Complex.ext (by rw [Complex.zero_re]; nlinarith) (by rw [Complex.zero_im]; nlinarith)
  have hE_vanish_b : ∀ (k : Fin Ψ.m) (a b x : d), r b = 0 → 0 < r x → Ψ.E k (a, b) x = 0 := by
    intro k a b x hrb hrx
    have hdiag : (partialTraceA (Ψ.apply D₀)) b b = 0 := by
      rw [hΨ_bc.2.1, hD₀_diag]; simp [hrb]
    have hsum : ∑ k' : Fin Ψ.m, ∑ a' : d, ∑ x' : d,
        r x' * (((Ψ.E k' (a', b) x').re * (Ψ.E k' (a', b) x').re) +
          ((Ψ.E k' (a', b) x').im * (Ψ.E k' (a', b) x').im)) = 0 := by
      have hre := congrArg Complex.re hdiag
      simp only [partialTraceA, Matrix.of_apply, CPTPChannel.apply, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, hD₀_diag, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.zero_re, Complex.re_sum] at hre
      rw [Finset.sum_comm] at hre
      convert hre using 2 with k'
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun x' _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hterm_nonneg : ∀ k' : Fin Ψ.m, ∀ a' x' : d,
        0 ≤ r x' * ((Ψ.E k' (a', b) x').re * (Ψ.E k' (a', b) x').re +
          (Ψ.E k' (a', b) x').im * (Ψ.E k' (a', b) x').im) := fun k' a' x' =>
      mul_nonneg (hr_nonneg x') (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
      Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun x' _ => hterm_nonneg k' a' x')).mp
      hsum k (Finset.mem_univ k)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
      Finset.sum_nonneg fun x' _ => hterm_nonneg k a' x')).mp hk a (Finset.mem_univ a)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hterm_nonneg k a x')).mp
      ha x (Finset.mem_univ x)
    have hsq0 : (Ψ.E k (a, b) x).re * (Ψ.E k (a, b) x).re +
        (Ψ.E k (a, b) x).im * (Ψ.E k (a, b) x).im = 0 :=
      (mul_eq_zero.mp hx).resolve_left (ne_of_gt hrx)
    exact Complex.ext (by rw [Complex.zero_re]; nlinarith) (by rw [Complex.zero_im]; nlinarith)
  -- Restrict to the support V = {i : d // 0 < r i}
  let V := {i : d // 0 < r i}
  have hnotV : ∀ i : d, (∀ h : 0 < r i, False) → r i = 0 := fun i hi =>
    le_antisymm (not_lt.mp hi) (hr_nonneg i)
  let Φ_V : CPTPChannel V :=
    { m := Ψ.m
      E := fun k => Matrix.of fun (a, b) x => Ψ.E k (a.1, b.1) x.1
      tp := by
        ext x x'
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
        have htp := congrFun (congrFun Ψ.tp x.1) x'.1
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type, Matrix.one_apply] at htp
        have h1 : (if x = x' then (1 : ℂ) else 0) = if x.1 = x'.1 then 1 else 0 := by
          congr 1; exact propext Subtype.ext_iff
        rw [h1, ← htp]
        refine Finset.sum_congr rfl fun k _ => ?_
        -- On d × d, terms with ¬(0 < r a) or ¬(0 < r b) vanish
        calc (∑ a : V, ∑ b : V, star (Ψ.E k (a.1, b.1) x.1) * Ψ.E k (a.1, b.1) x'.1)
            = ∑ a : d, if 0 < r a then
                ∑ b : V, star (Ψ.E k (a, b.1) x.1) * Ψ.E k (a, b.1) x'.1 else 0 :=
              sum_subtype_eq_sum_ite (fun a => 0 < r a) (fun a =>
                ∑ b : V, star (Ψ.E k (a, b.1) x.1) * Ψ.E k (a, b.1) x'.1)
          _ = ∑ a : d, ∑ b : d, if 0 < r a ∧ 0 < r b then
                star (Ψ.E k (a, b) x.1) * Ψ.E k (a, b) x'.1 else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : 0 < r a
              · simp only [ha, true_and, ↓reduceIte]
                exact sum_subtype_eq_sum_ite (fun b => 0 < r b) (fun b =>
                  star (Ψ.E k (a, b) x.1) * Ψ.E k (a, b) x'.1)
              · simp [ha]
          _ = ∑ a : d, ∑ b : d, star (Ψ.E k (a, b) x.1) * Ψ.E k (a, b) x'.1 := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases ha : 0 < r a <;> by_cases hb : 0 < r b
              · simp [ha, hb]
              · have h0 := hE_vanish_b k a b x.1 (hnotV b hb) x.2
                simp [ha, hb, h0]
              · have h0 := hE_vanish_a k a b x.1 (hnotV a ha) x.2
                simp [ha, hb, h0]
              · have h0 := hE_vanish_a k a b x.1 (hnotV a ha) x.2
                simp [ha, hb, h0] }
  let A_V : Matrix V V ℂ := Matrix.of fun i j => D₀ i.1 j.1
  let B_V : Matrix V V ℂ := Matrix.of fun i j => D₁ i.1 j.1
  have hA_V : A_V.PosDef := by
    rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · change A_Vᴴ = A_V
      ext i j
      have hh := congrFun (congrFun hD₀_pos.1.eq i.1) j.1
      simpa [A_V, Matrix.conjTranspose_apply] using hh
    · intro v hv
      have hv_ex : ∃ i₀ : V, v i₀ ≠ 0 := by
        by_contra h; push Not at h
        exact hv (DFunLike.ext _ _ h)
      obtain ⟨i₀, hi₀⟩ := hv_ex
      have hquad : (v.sum fun i vi => v.sum fun j vj => star vi * A_V i j * vj) =
          ∑ i : V, (r i.1 : ℂ) * (star (v i) * v i) := by
        have hsum_all : (v.sum fun i vi => v.sum fun j vj => star vi * A_V i j * vj) =
            ∑ i : V, ∑ j : V, star (v i) * A_V i j * v j := by
          rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
          exact Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype v _ (fun _ => by simp)
        rw [hsum_all]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrow : ∀ j : V, A_V i j = if i = j then (r i.1 : ℂ) else 0 := fun j => by
          simp only [A_V, Matrix.of_apply, hD₀_diag, Matrix.diagonal_apply]
          by_cases h : i.1 = j.1
          · have hij : i = j := Subtype.ext h; simp [hij]
          · have hij : i ≠ j := fun h' => h (congrArg Subtype.val h'); simp [h, hij]
        simp only [hrow, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        ring
      rw [hquad]
      have hre : 0 < (∑ i : V, (r i.1 : ℂ) * (star (v i) * v i)).re := by
        simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · refine mul_nonneg (le_of_lt i.2) ?_
          simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        · refine mul_pos i₀.2 ?_
          simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          by_cases hr : (v i₀).re = 0
          · have hi : (v i₀).im ≠ 0 := fun h => hi₀ (Complex.ext hr h)
            exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
          · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
      rw [Complex.lt_def]
      refine ⟨by simpa [Complex.zero_re] using hre, ?_⟩
      rw [Complex.zero_im]
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hB_V : B_V.PosDef := by
    rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · change B_Vᴴ = B_V
      ext i j
      have hh := congrFun (congrFun hD₁_pos.1.eq i.1) j.1
      simpa [B_V, Matrix.conjTranspose_apply] using hh
    · intro v hv
      -- Use hdom_lower: (2/3) A_V ≤ B_V
      let v_d : d →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun i => if h : 0 < r i then v ⟨i, h⟩ else 0)
      have hv_d_eval : ∀ i : d, v_d i = if h : 0 < r i then v ⟨i, h⟩ else 0 := fun i => by
        simp [v_d]
      have hdom_v := hdom_lower.2 v_d
      have hsum_diff : (v_d.sum fun i vi => v_d.sum fun j vj =>
            star vi * (D₁ - ((2 / 3 : ℝ) : ℂ) • D₀) i j * vj) =
          (v.sum fun i vi => v.sum fun j vj => star vi * B_V i j * vj) -
          ((2 / 3 : ℝ) : ℂ) * (v.sum fun i vi => v.sum fun j vj => star vi * A_V i j * vj) := by
        have hsub : ∀ M : Matrix d d ℂ,
            (v_d.sum fun i vi => v_d.sum fun j vj => star vi * M i j * vj) =
            v.sum fun i vi => v.sum fun j vj => star vi * M i.1 j.1 * vj := by
          intro M
          have hsum_all : (v_d.sum fun i vi => v_d.sum fun j vj => star vi * M i j * vj) =
              ∑ i : d, ∑ j : d, star (v_d i) * M i j * v_d j := by
            rw [Finsupp.sum_fintype v_d _ (fun _ => by simp)]
            exact Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype v_d _ (fun _ => by simp)
          have hsum_v : (v.sum fun i vi => v.sum fun j vj => star vi * M i.1 j.1 * vj) =
              ∑ i : V, ∑ j : V, star (v i) * M i.1 j.1 * v j := by
            rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
            exact Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype v _ (fun _ => by simp)
          rw [hsum_all, hsum_v]
          have hinner_d : ∀ i : d, (∑ j : d, star (v_d i) * M i j * v_d j) =
              ∑ j : V, star (v_d i) * M i j.1 * v j := fun i => by
            calc (∑ j : d, star (v_d i) * M i j * v_d j)
                = ∑ j : d, if hj : 0 < r j then star (v_d i) * M i j * v ⟨j, hj⟩ else 0 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hv_d_eval j]; split_ifs <;> simp
              _ = ∑ j : V, star (v_d i) * M i j.1 * v j :=
                  (sum_subtype_eq_sum_dite (fun j => 0 < r j)
                    (fun j hj => star (v_d i) * M i j * v ⟨j, hj⟩)).symm
          simp_rw [hinner_d]
          calc (∑ i : d, ∑ j : V, star (v_d i) * M i j.1 * v j)
              = ∑ i : d, if hi : 0 < r i then ∑ j : V, star (v ⟨i, hi⟩) * M i j.1 * v j else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hv_d_eval i]; split_ifs <;> simp
            _ = ∑ i : V, ∑ j : V, star (v i) * M i.1 j.1 * v j :=
                (sum_subtype_eq_sum_dite (fun i => 0 < r i)
                  (fun i hi => ∑ j : V, star (v ⟨i, hi⟩) * M i j.1 * v j)).symm
        rw [hsub (D₁ - ((2 / 3 : ℝ) : ℂ) • D₀)]
        have h1 : ∀ i : V, (v.sum fun j vj =>
              star (v i) * (D₁ - ((2 / 3 : ℝ) : ℂ) • D₀) i.1 j.1 * vj) =
            (v.sum fun j vj => star (v i) * B_V i j * vj) -
            ((2 / 3 : ℝ) : ℂ) * (v.sum fun j vj => star (v i) * A_V i j * vj) := by
          intro i
          rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
          rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
          rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A_V, B_V, Matrix.of_apply,
            mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
        rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
        rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.mul_sum]
      have hA_pos_v := hA_V.2 hv
      rw [hsum_diff] at hdom_v
      have hre_A := (Complex.lt_def.mp hA_pos_v).1
      have him_A := (Complex.lt_def.mp hA_pos_v).2
      have hre_dom := (Complex.le_def.mp hdom_v).1
      have him_dom := (Complex.le_def.mp hdom_v).2
      rw [Complex.zero_re] at hre_A hre_dom
      rw [Complex.zero_im] at him_A him_dom
      rw [Complex.lt_def]
      refine ⟨?_, ?_⟩
      · rw [Complex.zero_re]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre_dom
        linarith
      · rw [Complex.zero_im]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] at him_dom
        linarith
  have hBc_V : Broadcasts Φ_V A_V B_V := by
    have hD₀_zero : ∀ i j : d, (r i = 0 ∨ r j = 0) → D₀ i j = 0 := by
      intro i j hij
      rw [hD₀_diag, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; rcases hij with hi | hi <;> simp [hi]
      · simp [h]
    have hptB_res : ∀ (Z : Matrix d d ℂ) (Z_V : Matrix V V ℂ),
        (∀ i j : d, (r i = 0 ∨ r j = 0) → Z i j = 0) →
        (∀ i j : V, Z_V i j = Z i.1 j.1) →
        partialTraceB (Ψ.apply Z) = Z →
        partialTraceB (Φ_V.apply Z_V) = Z_V := by
      intro Z Z_V hZ0 hZV hpt
      ext a a'
      have h := congrFun (congrFun hpt a.1) a'.1
      rw [hZV a a', ← h]
      simp only [partialTraceB, Matrix.of_apply, CPTPChannel.apply, Matrix.sum_apply,
        Matrix.mul_apply]
      have hsub_sum : ∀ b : V, ∀ k : Fin Ψ.m,
          (∑ x : V, (∑ x' : V, Φ_V.E k (a, b) x' * Z_V x' x) * (Φ_V.E k)ᴴ x (a', b)) =
          ∑ x : d, (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a'.1, b.1) := by
        intro b k
        have h1 : ∀ x : d,
            (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a'.1, b.1) =
            if 0 < r x then
              (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a'.1, b.1) else 0 := by
          intro x; by_cases hx : 0 < r x
          · simp [hx]
          · have hzx : ∀ x' : d, Z x' x = 0 := fun x' => hZ0 x' x (Or.inr (hnotV x hx))
            simp [hx, hzx]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        rw [← sum_subtype_eq_sum_ite (fun x => 0 < r x) (fun x =>
          (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a'.1, b.1))]
        symm
        refine Finset.sum_congr rfl fun x _ => ?_
        have h2 : ∀ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x.1 =
            if 0 < r x' then Ψ.E k (a.1, b.1) x' * Z x' x.1 else 0 := by
          intro x'; by_cases hx' : 0 < r x'
          · simp [hx']
          · simp [hx', hZ0 x' x.1 (Or.inl (hnotV x' hx'))]
        rw [Finset.sum_congr rfl fun x' _ => h2 x']
        rw [← sum_subtype_eq_sum_ite (fun x' => 0 < r x')
          (fun x' => Ψ.E k (a.1, b.1) x' * Z x' x.1)]
        congr 1
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [Φ_V, hZV x' x, Matrix.of_apply]
      have hterm_b : ∀ b : d,
          (∑ k : Fin Ψ.m, ∑ x : d, (∑ x' : d, Ψ.E k (a.1, b) x' * Z x' x) *
            (Ψ.E k)ᴴ x (a'.1, b)) =
          if 0 < r b then
            ∑ k : Fin Ψ.m, ∑ x : d, (∑ x' : d, Ψ.E k (a.1, b) x' * Z x' x) *
              (Ψ.E k)ᴴ x (a'.1, b) else 0 := by
        intro b; by_cases hb : 0 < r b
        · simp [hb]
        · simp only [hb, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
          have h0 : ∑ x' : d, Ψ.E k (a.1, b) x' * Z x' x = 0 := by
            refine Finset.sum_eq_zero fun x' _ => ?_
            by_cases hx' : 0 < r x'
            · rw [hE_vanish_b k a.1 b x' (hnotV b hb) hx', zero_mul]
            · rw [hZ0 x' x (Or.inl (hnotV x' hx')), mul_zero]
          rw [h0, zero_mul]
      rw [Finset.sum_congr rfl fun b _ => hterm_b b]
      rw [← sum_subtype_eq_sum_ite (fun b => 0 < r b) (fun b =>
        ∑ k : Fin Ψ.m, ∑ x : d, (∑ x' : d, Ψ.E k (a.1, b) x' * Z x' x) *
          (Ψ.E k)ᴴ x (a'.1, b))]
      symm
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => (hsub_sum b k).symm
    have hptA_res : ∀ (Z : Matrix d d ℂ) (Z_V : Matrix V V ℂ),
        (∀ i j : d, (r i = 0 ∨ r j = 0) → Z i j = 0) →
        (∀ i j : V, Z_V i j = Z i.1 j.1) →
        partialTraceA (Ψ.apply Z) = Z →
        partialTraceA (Φ_V.apply Z_V) = Z_V := by
      intro Z Z_V hZ0 hZV hpt
      ext b b'
      have h := congrFun (congrFun hpt b.1) b'.1
      rw [hZV b b', ← h]
      simp only [partialTraceA, Matrix.of_apply, CPTPChannel.apply, Matrix.sum_apply,
        Matrix.mul_apply]
      have hsub_sum : ∀ a : V, ∀ k : Fin Ψ.m,
          (∑ x : V, (∑ x' : V, Φ_V.E k (a, b) x' * Z_V x' x) * (Φ_V.E k)ᴴ x (a, b')) =
          ∑ x : d, (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a.1, b'.1) := by
        intro a k
        have h1 : ∀ x : d,
            (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a.1, b'.1) =
            if 0 < r x then
              (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a.1, b'.1) else 0 := by
          intro x; by_cases hx : 0 < r x
          · simp [hx]
          · have hzx : ∀ x' : d, Z x' x = 0 := fun x' => hZ0 x' x (Or.inr (hnotV x hx))
            simp [hx, hzx]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        rw [← sum_subtype_eq_sum_ite (fun x => 0 < r x) (fun x =>
          (∑ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x) * (Ψ.E k)ᴴ x (a.1, b'.1))]
        symm
        refine Finset.sum_congr rfl fun x _ => ?_
        have h2 : ∀ x' : d, Ψ.E k (a.1, b.1) x' * Z x' x.1 =
            if 0 < r x' then Ψ.E k (a.1, b.1) x' * Z x' x.1 else 0 := by
          intro x'; by_cases hx' : 0 < r x'
          · simp [hx']
          · simp [hx', hZ0 x' x.1 (Or.inl (hnotV x' hx'))]
        rw [Finset.sum_congr rfl fun x' _ => h2 x']
        rw [← sum_subtype_eq_sum_ite (fun x' => 0 < r x')
          (fun x' => Ψ.E k (a.1, b.1) x' * Z x' x.1)]
        congr 1
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [Φ_V, hZV x' x, Matrix.of_apply]
      have hterm_a : ∀ a : d,
          (∑ k : Fin Ψ.m, ∑ x : d, (∑ x' : d, Ψ.E k (a, b.1) x' * Z x' x) *
            (Ψ.E k)ᴴ x (a, b'.1)) =
          if 0 < r a then
            ∑ k : Fin Ψ.m, ∑ x : d, (∑ x' : d, Ψ.E k (a, b.1) x' * Z x' x) *
              (Ψ.E k)ᴴ x (a, b'.1) else 0 := by
        intro a; by_cases ha : 0 < r a
        · simp [ha]
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
          have h0 : ∑ x' : d, Ψ.E k (a, b.1) x' * Z x' x = 0 := by
            refine Finset.sum_eq_zero fun x' _ => ?_
            by_cases hx' : 0 < r x'
            · rw [hE_vanish_a k a b.1 x' (hnotV a ha) hx', zero_mul]
            · rw [hZ0 x' x (Or.inl (hnotV x' hx')), mul_zero]
          rw [h0, zero_mul]
      rw [Finset.sum_congr rfl fun a _ => hterm_a a]
      rw [← sum_subtype_eq_sum_ite (fun a => 0 < r a) (fun a =>
        ∑ k : Fin Ψ.m, ∑ x : d, (∑ x' : d, Ψ.E k (a, b.1) x' * Z x' x) *
          (Ψ.E k)ᴴ x (a, b'.1))]
      symm
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => (hsub_sum a k).symm
    refine ⟨hptB_res D₀ A_V hD₀_zero (fun _ _ => rfl) hΨ_bc.1,
            hptA_res D₀ A_V hD₀_zero (fun _ _ => rfl) hΨ_bc.2.1,
            hptB_res D₁ B_V hD₁_zero (fun _ _ => rfl) hΨ_bc.2.2.1,
            hptA_res D₁ B_V hD₁_zero (fun _ _ => rfl) hΨ_bc.2.2.2⟩
  have hAB_V : A_V * B_V = B_V * A_V := no_broadcasting_posDef hA_V hB_V hBc_V
  have hD_comm : D₀ * D₁ = D₁ * D₀ := by
    ext i j
    by_cases hi : 0 < r i <;> by_cases hj : 0 < r j
    · have h := congrFun (congrFun hAB_V ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, A_V, B_V, Matrix.of_apply] at h ⊢
      have hL : (∑ x : d, D₀ i x * D₁ x j) = ∑ x : V, D₀ i x.1 * D₁ x.1 j := by
        calc (∑ x : d, D₀ i x * D₁ x j)
            = ∑ x : d, if 0 < r x then D₀ i x * D₁ x j else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : 0 < r x
              · simp [hx]
              · simp [hx, hD₁_zero x j (Or.inl (hnotV x hx))]
          _ = ∑ x : V, D₀ i x.1 * D₁ x.1 j :=
              (sum_subtype_eq_sum_ite (fun x => 0 < r x) (fun x => D₀ i x * D₁ x j)).symm
      have hR : (∑ x : d, D₁ i x * D₀ x j) = ∑ x : V, D₁ i x.1 * D₀ x.1 j := by
        calc (∑ x : d, D₁ i x * D₀ x j)
            = ∑ x : d, if 0 < r x then D₁ i x * D₀ x j else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : 0 < r x
              · simp [hx]
              · simp [hx, hD₁_zero i x (Or.inr (hnotV x hx))]
          _ = ∑ x : V, D₁ i x.1 * D₀ x.1 j :=
              (sum_subtype_eq_sum_ite (fun x => 0 < r x) (fun x => D₁ i x * D₀ x j)).symm
      rw [hL, hR, h]
    · have h1 : (D₀ * D₁) i j = 0 := by
        simp only [Matrix.mul_apply, hD₀_diag, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hD₁_zero i j (Or.inr (hnotV j hj)), mul_zero]
      have h2 : (D₁ * D₀) i j = 0 := by
        simp only [Matrix.mul_apply, hD₀_diag, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hnotV j hj, Complex.ofReal_zero]
      rw [h1, h2]
    · have h1 : (D₀ * D₁) i j = 0 := by
        simp only [Matrix.mul_apply, hD₀_diag, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnotV i hi, Complex.ofReal_zero, zero_mul]
      have h2 : (D₁ * D₀) i j = 0 := by
        simp only [Matrix.mul_apply, hD₀_diag, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hD₁_zero i j (Or.inl (hnotV i hi)),
          zero_mul]
      rw [h1, h2]
    · have h1 : (D₀ * D₁) i j = 0 := by
        simp only [Matrix.mul_apply, hD₀_diag, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnotV i hi, Complex.ofReal_zero, zero_mul]
      have h2 : (D₁ * D₀) i j = 0 := by
        simp only [Matrix.mul_apply, hD₀_diag, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hnotV j hj, Complex.ofReal_zero, mul_zero]
      rw [h1, h2]
  have hτ_comm : τ₀ * τ₁ = τ₁ * τ₀ := by
    have hUD₀ : U * D₀ * Uᴴ = τ₀ := by
      calc U * D₀ * Uᴴ = (U * Uᴴ) * τ₀ * (U * Uᴴ) := by simp only [D₀, Matrix.mul_assoc]
        _ = τ₀ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    have hUD₁ : U * D₁ * Uᴴ = τ₁ := by
      calc U * D₁ * Uᴴ = (U * Uᴴ) * τ₁ * (U * Uᴴ) := by simp only [D₁, Matrix.mul_assoc]
        _ = τ₁ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    calc τ₀ * τ₁ = (U * D₀ * Uᴴ) * (U * D₁ * Uᴴ) := by rw [hUD₀, hUD₁]
      _ = U * D₀ * (Uᴴ * U) * D₁ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D₀ * D₁) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (D₁ * D₀) * Uᴴ := by rw [hD_comm]
      _ = U * D₁ * (Uᴴ * U) * D₀ * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * D₁ * Uᴴ) * (U * D₀ * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = τ₁ * τ₀ := by rw [hUD₀, hUD₁]
  have hdiff : ((1 / 6 : ℝ) : ℂ) • (ρ * σ - σ * ρ) = 0 := by
    have h1 : τ₀ * τ₁ - τ₁ * τ₀ = ((1 / 6 : ℝ) : ℂ) • (ρ * σ - σ * ρ) := by
      simp only [τ₀, τ₁, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [← h1, hτ_comm, sub_self]
  have hne : ((1 / 6 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h0 : ρ * σ - σ * ρ = 0 := by
    ext i j
    have hij := congrFun (congrFun hdiff i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mul_eq_zero] at hij
    exact hij.resolve_left hne
  exact sub_eq_zero.mp h0

end ForwardProof

section MainTheorem

/-- **The No-Broadcasting Theorem** (Barnum–Caves–Fuchs–Jozsa–Schumacher 1996):
Two density matrices `ρ, σ : Matrix d d ℂ` can be simultaneously broadcast by a single CPTP
channel `Φ` if and only if they commute (`ρ * σ = σ * ρ`). -/
theorem no_broadcasting_theorem {d : Type*} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∃ Φ : CPTPChannel d, Broadcasts Φ ρ σ) ↔ ρ * σ = σ * ρ :=
  ⟨no_broadcasting_forward hρ hσ, no_broadcasting_commute hρ hσ⟩

/-- **No-Cloning Theorem** (pure-state specialization of the no-broadcasting theorem):
Two pure states `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|` (with unit vectors `star ψ ⬝ᵥ ψ = 1`, `star φ ⬝ᵥ φ = 1`)
can be broadcast (cloned) by a single CPTP channel if and only if they are either orthogonal
(`star ψ ⬝ᵥ φ = 0`) or equal up to a global phase (`∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ`). -/
theorem no_broadcasting_pure {d : Type*} [Fintype d] [DecidableEq d]
    {ψ φ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    (∃ Φ : CPTPChannel d,
        Broadcasts Φ (Matrix.of fun i j => ψ i * star (ψ j))
                     (Matrix.of fun i j => φ i * star (φ j))) ↔
      (star ψ ⬝ᵥ φ = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ) := by
  let ρ : Matrix d d ℂ := Matrix.of fun i j => ψ i * star (ψ j)
  let σ : Matrix d d ℂ := Matrix.of fun i j => φ i * star (φ j)
  have isDM : ∀ v : d → ℂ, star v ⬝ᵥ v = 1 →
      IsDensityMatrix (Matrix.of fun i j => v i * star (v j)) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [Matrix.PosSemidef]
      refine ⟨?_, ?_⟩
      · change (Matrix.of fun i j => v i * star (v j))ᴴ = Matrix.of fun i j => v i * star (v j)
        ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
      · intro x
        have hsum : (x.sum fun i xi => x.sum fun j xj =>
              star xi * (v i * star (v j)) * xj) =
            star (∑ i : d, star (v i) * x i) * (∑ i : d, star (v i) * x i) := by
          have hsum_all : (x.sum fun i xi => x.sum fun j xj => star xi * (v i * star (v j)) * xj) =
              ∑ i : d, ∑ j : d, star (x i) * (v i * star (v j)) * x j := by
            rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
            exact Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype x _ (fun _ => by simp)
          rw [hsum_all]
          simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        change 0 ≤ x.sum fun i xi => x.sum fun j xj => star xi * (v i * star (v j)) * xj
        rw [hsum, Complex.le_def]
        refine ⟨?_, ?_⟩
        · rw [Complex.zero_re]
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            neg_mul, sub_neg_eq_add]
          exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        · rw [Complex.zero_im]
          simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      simpa [dotProduct, mul_comm] using hv
  have hρ := isDM ψ hψ
  have hσ := isDM φ hφ
  rw [no_broadcasting_theorem hρ hσ]
  constructor
  · intro hcomm
    by_cases h0 : star ψ ⬝ᵥ φ = 0
    · exact Or.inl h0
    · right
      let c : ℂ := star ψ ⬝ᵥ φ
      have hc_ne : c ≠ 0 := h0
      have hφ_eq : φ = c • ψ := by
        have h1 : (ρ * σ) *ᵥ ψ = (c * star c) • ψ := by
          ext i
          simp only [Matrix.mulVec, Matrix.mul_apply, ρ, σ, Matrix.of_apply, Pi.smul_apply,
            smul_eq_mul]
          have hsum : ∀ x, (∑ j : d, ψ i * star (ψ j) * (φ j * star (φ x))) * ψ x =
              (ψ i * c) * (star (φ x) * ψ x) := fun x => by
            have : (∑ j : d, ψ i * star (ψ j) * (φ j * star (φ x))) =
                ψ i * c * star (φ x) := by
              dsimp only [c, dotProduct]
              simp only [Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [this, mul_assoc]
          dsimp only [dotProduct]
          rw [Finset.sum_congr rfl fun x _ => hsum x, ← Finset.mul_sum]
          have hsc : (∑ x : d, star (φ x) * ψ x) = star c := by
            dsimp only [c, dotProduct]
            simp only [star_sum, star_mul, Pi.star_apply, star_star]
          rw [hsc]; ring
        have h2 : (σ * ρ) *ᵥ ψ = star c • φ := by
          ext i
          simp only [Matrix.mulVec, Matrix.mul_apply, ρ, σ, Matrix.of_apply, Pi.smul_apply,
            smul_eq_mul]
          have hsum : ∀ x, (∑ j : d, φ i * star (φ j) * (ψ j * star (ψ x))) * ψ x =
              (φ i * star c) * (star (ψ x) * ψ x) := fun x => by
            have : (∑ j : d, φ i * star (φ j) * (ψ j * star (ψ x))) =
                φ i * star c * star (ψ x) := by
              dsimp only [c, dotProduct]
              simp only [star_sum, star_mul, Pi.star_apply, star_star, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [this, mul_assoc]
          dsimp only [dotProduct]
          rw [Finset.sum_congr rfl fun x _ => hsum x, ← Finset.mul_sum]
          have h1' : (∑ x : d, star (ψ x) * ψ x) = 1 := hψ
          rw [h1', mul_one, mul_comm]
        rw [hcomm, h2] at h1
        have hsc : star c ≠ 0 := star_ne_zero.mpr hc_ne
        ext i
        have hi := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
        exact mul_left_cancel₀ hsc (by linear_combination hi)
      refine ⟨c, ?_, hφ_eq⟩
      have hnorm : c * star c = 1 := by
        have h := hφ
        rw [hφ_eq] at h
        have hsum : star (c • ψ) ⬝ᵥ (c • ψ) = c * star c * (star ψ ⬝ᵥ ψ) := by
          dsimp only [dotProduct]
          simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
          rw [Finset.sum_congr rfl fun x _ =>
            show star (ψ x) * star c * (c * ψ x) = (c * star c) * (star (ψ x) * ψ x) from by ring,
            ← Finset.mul_sum]
        rw [hsum, hψ, mul_one] at h
        exact h
      have hsq : ‖c‖ ^ 2 = 1 := by
        have h1 : (c * star c).re = ‖c‖ ^ 2 := by
          simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        rw [hnorm, Complex.one_re] at h1
        exact h1.symm
      nlinarith [norm_nonneg c]
  · rintro (h0 | ⟨c, _, rfl⟩)
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have h1 : (∑ x : d, ψ i * star (ψ x) * (φ x * star (φ j))) =
          ψ i * (star ψ ⬝ᵥ φ) * star (φ j) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : (∑ x : d, φ i * star (φ x) * (ψ x * star (ψ j))) =
          φ i * star (star ψ ⬝ᵥ φ) * star (ψ j) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h2, h0, star_zero, mul_zero, zero_mul, mul_zero, zero_mul]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul]
      refine Finset.sum_congr rfl fun x _ => by ring

end MainTheorem

end NoBroadcasting
