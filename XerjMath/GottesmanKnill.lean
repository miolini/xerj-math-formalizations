module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gottesman–Knill Theorem

This file formalizes the **Gottesman–Knill theorem** (Gottesman 1998, Aaronson–Gottesman 2004)
in quantum computing and stabilizer formalism: any quantum circuit composed of Clifford gates
(`H`, `S`, `CNOT`) acting on a stabilizer state, followed by computational-basis measurements, can
be efficiently simulated classically via the **symplectic stabilizer tableau**.

## Main results

* `GottesmanKnill.QubitState`: `n`-qubit state vectors `(Fin n → Bool) → ℂ`, with `normSq` and
  computational-basis measurement probabilities `prob0`, `prob1`.
* `GottesmanKnill.PauliOp`: `n`-qubit Pauli operators represented classically by a phase
  `phase : ZMod 4` and binary symplectic vectors `xvec, zvec : Fin n → Bool`, with group
  multiplication, negation, commutation predicate `Commutes`, and unitary action `PauliOp.apply`.
* `GottesmanKnill.hadamardGate`, `GottesmanKnill.phaseGate`, `GottesmanKnill.cnotGate`: the
  Clifford generators, together with their `O(n)` classical symplectic update rules `conjH`,
  `conjS`, `conjCNOT`.
* `GottesmanKnill.hadamard_conj_pauli`, `GottesmanKnill.phase_conj_pauli`,
  `GottesmanKnill.cnot_conj_pauli`: exact conjugation of Pauli operators by `H`, `S`, and `CNOT`.
* `GottesmanKnill.clifford_conj_pauli` & `GottesmanKnill.clifford_stabilizer_update`:
  for any `CliffordCircuit`, `evalCircuit C` conjugates every Pauli operator `P` to
  `updatePauli C P`, and maps any `P`-stabilized state to a `(updatePauli C P)`-stabilized state.
* `GottesmanKnill.prob_eq_zero_of_stabilized_Z`, `GottesmanKnill.prob_eq_zero_of_stabilized_neg_Z`,
  `GottesmanKnill.prob_eq_half_of_anticommutes`: **Gottesman–Knill measurement theorem**:
  computational-basis measurement probabilities on any stabilizer state are `0`, `1`, or `1/2`,
  determined purely by whether `±Z_q` is in the stabilizer or some stabilizer anticommutes with `Z_q`.
* `GottesmanKnill.postMeas_stabilized_Z` & `GottesmanKnill.postMeas_stabilized_commuting`:
  the post-measurement state is stabilized by `±Z_q` and all `Z_q`-commuting stabilizers.
-/

public section

namespace GottesmanKnill

open Finset Function

section States

variable {n : ℕ}

/-- An `n`-qubit state vector `ψ : (Fin n → Bool) → ℂ`. -/
abbrev QubitState (n : ℕ) := (Fin n → Bool) → ℂ

/-- Squared Euclidean norm `∑ y, ‖ψ y‖²` of an `n`-qubit state. -/
@[expose] noncomputable def normSq (ψ : QubitState n) : ℝ :=
  ∑ y : Fin n → Bool, Complex.normSq (ψ y)

/-- Probability of measuring `false` (`|0⟩`) on qubit `q`. -/
@[expose] noncomputable def prob0 (q : Fin n) (ψ : QubitState n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y q = false), Complex.normSq (ψ y)

/-- Probability of measuring `true` (`|1⟩`) on qubit `q`. -/
@[expose] noncomputable def prob1 (q : Fin n) (ψ : QubitState n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y q = true), Complex.normSq (ψ y)

theorem prob0_add_prob1 (q : Fin n) (ψ : QubitState n) :
    prob0 q ψ + prob1 q ψ = normSq ψ := by
  unfold prob0 prob1 normSq
  rw [← Finset.sum_union]
  · congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y q <;> simp
  · rw [Finset.disjoint_left]
    intro y hy0 hy1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy0 hy1
    rw [hy0] at hy1
    exact Bool.false_ne_true hy1

/-- Normalized post-measurement state after measuring outcome `b : Bool` on qubit `q`. -/
@[expose] noncomputable def postMeas (q : Fin n) (b : Bool) (ψ : QubitState n) : QubitState n :=
  fun y => if y q = b then (√2 : ℂ) * ψ y else 0

end States

section PauliGroup

/-- An `n`-qubit Pauli operator represented classically by a phase `I ^ phase.val` (`phase : ZMod 4`)
and binary symplectic vectors `xvec, zvec : Fin n → Bool` (acting as `I^p * Z(zvec) * X(xvec)`). -/
structure PauliOp (n : ℕ) where
  phase : ZMod 4
  xvec : Fin n → Bool
  zvec : Fin n → Bool
  deriving DecidableEq

namespace PauliOp

variable {n : ℕ}

@[expose] def boolCount (f : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, if f j then 1 else 0

private lemma I_pow_zmod (k : ℕ) :
    Complex.I ^ (k : ZMod 4).val = Complex.I ^ k := by
  have hmod : (k : ZMod 4).val = k % 4 := ZMod.val_natCast 4 k
  rw [hmod]
  conv_rhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  have h1 : (a + b).val = ((a.val + b.val : ℕ) : ZMod 4).val := by simp
  rw [h1, I_pow_zmod, pow_add]

/-- Multiplication in the `n`-qubit Pauli group (using the `O(n)` symplectic phase rule). -/
@[expose] def mul (P₁ P₂ : PauliOp n) : PauliOp n where
  phase := P₁.phase + P₂.phase + 2 * (boolCount (fun j => P₂.zvec j && P₁.xvec j) : ZMod 4)
  xvec := fun j => xor (P₁.xvec j) (P₂.xvec j)
  zvec := fun j => xor (P₁.zvec j) (P₂.zvec j)

/-- Identity Pauli operator `I^{\otimes n}`. -/
@[expose] def one : PauliOp n where
  phase := 0
  xvec := fun _ => false
  zvec := fun _ => false

/-- Negation `-P` of a Pauli operator (adds `2` to `phase : ZMod 4`). -/
@[expose] def neg (P : PauliOp n) : PauliOp n where
  phase := P.phase + 2
  xvec := P.xvec
  zvec := P.zvec

/-- Single-qubit Pauli `X` on qubit `q`. -/
@[expose] def X (q : Fin n) : PauliOp n where
  phase := 0
  xvec := fun j => decide (j = q)
  zvec := fun _ => false

/-- Single-qubit Pauli `Z` on qubit `q`. -/
@[expose] def Z (q : Fin n) : PauliOp n where
  phase := 0
  xvec := fun _ => false
  zvec := fun j => decide (j = q)

/-- Symplectic inner product `∑ j, (x₁ j && z₂ j) ⊕ (z₁ j && x₂ j)` deciding commutation. -/
@[expose] def commutes (P₁ P₂ : PauliOp n) : Bool :=
  decide ((boolCount (fun j => P₁.xvec j && P₂.zvec j) +
    boolCount (fun j => P₁.zvec j && P₂.xvec j)) % 2 = 0)

private lemma neg_one_pow_boolCount_finset (s : Finset (Fin n)) (f : Fin n → Bool) :
    ∏ j ∈ s, cond (f j) (-1 : ℂ) 1 =
      (-1 : ℂ) ^ ∑ j ∈ s, if f j then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
    cases f a <;> simp

private lemma neg_one_pow_boolCount (f : Fin n → Bool) :
    ∏ j : Fin n, cond (f j) (-1 : ℂ) 1 =
      Complex.I ^ (2 * (boolCount f : ZMod 4)).val := by
  rw [neg_one_pow_boolCount_finset]
  change (-1 : ℂ) ^ boolCount f = _
  have hmod : (2 * (boolCount f : ZMod 4) : ZMod 4) = ((2 * boolCount f : ℕ) : ZMod 4) := by
    push_cast; rfl
  rw [hmod, I_pow_zmod, pow_mul, Complex.I_sq]

/-- Unitary action of `P : PauliOp n` on an `n`-qubit state `ψ`. -/
@[expose] noncomputable def apply (P : PauliOp n) (ψ : QubitState n) : QubitState n :=
  fun y => Complex.I ^ P.phase.val *
    (∏ j : Fin n, cond (P.zvec j && y j) (-1 : ℂ) 1) *
    ψ (fun j => xor (y j) (P.xvec j))

@[simp]
theorem apply_one (ψ : QubitState n) : (one : PauliOp n).apply ψ = ψ := by
  funext y
  simp [apply, one]

theorem apply_neg (P : PauliOp n) (ψ : QubitState n) :
    P.neg.apply ψ = fun y => -P.apply ψ y := by
  funext y
  change Complex.I ^ (P.phase + 2).val *
      (∏ j : Fin n, cond (P.zvec j && y j) (-1 : ℂ) 1) *
      ψ (fun j => xor (y j) (P.xvec j)) =
    -(Complex.I ^ P.phase.val *
      (∏ j : Fin n, cond (P.zvec j && y j) (-1 : ℂ) 1) *
      ψ (fun j => xor (y j) (P.xvec j)))
  rw [I_pow_add]
  have h2 : (2 : ZMod 4).val = 2 := rfl
  rw [h2, Complex.I_sq]
  ring

/-- `PauliOp.apply` is a group homomorphism: `P₁.apply (P₂.apply ψ) = (P₁.mul P₂).apply ψ`. -/
theorem apply_mul (P₁ P₂ : PauliOp n) (ψ : QubitState n) :
    P₁.apply (P₂.apply ψ) = (P₁.mul P₂).apply ψ := by
  funext y
  simp only [apply, mul]
  rw [I_pow_add, I_pow_add, ← neg_one_pow_boolCount]
  have hprod :
      (∏ j : Fin n, cond (P₁.zvec j && y j) (-1 : ℂ) 1) *
        (∏ j : Fin n, cond (P₂.zvec j && xor (y j) (P₁.xvec j)) (-1 : ℂ) 1) =
      (∏ j : Fin n, cond (P₂.zvec j && P₁.xvec j) (-1 : ℂ) 1) *
        (∏ j : Fin n, cond (xor (P₁.zvec j) (P₂.zvec j) && y j) (-1 : ℂ) 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases P₁.xvec j <;> cases P₁.zvec j <;> cases P₂.zvec j <;> cases y j <;> norm_num
  have hxor : (fun j => xor (xor (y j) (P₁.xvec j)) (P₂.xvec j)) =
      fun j => xor (y j) (xor (P₁.xvec j) (P₂.xvec j)) := by
    funext j; exact Bool.xor_assoc _ _ _
  rw [hxor]
  calc Complex.I ^ P₁.phase.val * (∏ j, cond (P₁.zvec j && y j) (-1 : ℂ) 1) *
        (Complex.I ^ P₂.phase.val * (∏ j, cond (P₂.zvec j && xor (y j) (P₁.xvec j)) (-1 : ℂ) 1) *
          ψ (fun j => xor (y j) (xor (P₁.xvec j) (P₂.xvec j))))
      = Complex.I ^ P₁.phase.val * Complex.I ^ P₂.phase.val *
          ((∏ j, cond (P₁.zvec j && y j) (-1 : ℂ) 1) *
            (∏ j, cond (P₂.zvec j && xor (y j) (P₁.xvec j)) (-1 : ℂ) 1)) *
          ψ (fun j => xor (y j) (xor (P₁.xvec j) (P₂.xvec j))) := by ring
    _ = Complex.I ^ P₁.phase.val * Complex.I ^ P₂.phase.val *
          ((∏ j, cond (P₂.zvec j && P₁.xvec j) (-1 : ℂ) 1) *
            (∏ j, cond (xor (P₁.zvec j) (P₂.zvec j) && y j) (-1 : ℂ) 1)) *
          ψ (fun j => xor (y j) (xor (P₁.xvec j) (P₂.xvec j))) := by rw [hprod]
    _ = _ := by ring

/-- `PauliOp.apply` preserves the squared Euclidean norm (`normSq`). -/
theorem normSq_apply (P : PauliOp n) (ψ : QubitState n) :
    normSq (P.apply ψ) = normSq ψ := by
  unfold normSq apply
  have hnorm : ∀ y : Fin n → Bool,
      Complex.normSq (Complex.I ^ P.phase.val *
        (∏ j : Fin n, cond (P.zvec j && y j) (-1 : ℂ) 1) *
        ψ (fun j => xor (y j) (P.xvec j))) =
      Complex.normSq (ψ (fun j => xor (y j) (P.xvec j))) := by
    intro y
    rw [Complex.normSq_mul, Complex.normSq_mul, map_pow, Complex.normSq_I, one_pow,
      one_mul]
    have hprod_norm : Complex.normSq (∏ j : Fin n, cond (P.zvec j && y j) (-1 : ℂ) 1) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      cases P.zvec j && y j <;> simp
    rw [hprod_norm, one_mul]
  simp_rw [hnorm]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y j => xor (y j) (P.xvec j)
      invFun := fun y j => xor (y j) (P.xvec j)
      left_inv := fun y => by funext j; simp
      right_inv := fun y => by funext j; simp }
  exact Fintype.sum_equiv e _ (fun y => Complex.normSq (ψ y)) (fun _ => rfl)

/-- Commutation of Pauli operators in terms of the symplectic inner product. -/
theorem mul_apply_comm (P₁ P₂ : PauliOp n) (ψ : QubitState n) :
    P₁.apply (P₂.apply ψ) =
      if P₁.commutes P₂ then P₂.apply (P₁.apply ψ) else fun y => -P₂.apply (P₁.apply ψ) y := by
  rw [apply_mul, apply_mul]
  funext y
  have hsign :
      Complex.I ^ (2 * (boolCount (fun j => P₂.zvec j && P₁.xvec j) : ZMod 4)).val =
        (if P₁.commutes P₂ then 1 else -1) *
          Complex.I ^ (2 * (boolCount (fun j => P₁.zvec j && P₂.xvec j) : ZMod 4)).val := by
    rw [← neg_one_pow_boolCount, ← neg_one_pow_boolCount]
    have h1 : (∏ j : Fin n, cond (P₂.zvec j && P₁.xvec j) (-1 : ℂ) 1) =
        (-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j) := by
      have hcomm : ∀ j, (P₂.zvec j && P₁.xvec j) = (P₁.xvec j && P₂.zvec j) :=
        fun j => Bool.and_comm _ _
      simp_rw [hcomm]
      rw [neg_one_pow_boolCount]
      have hmod : (2 * (boolCount (fun j => P₁.xvec j && P₂.zvec j) : ZMod 4) : ZMod 4) =
          ((2 * boolCount (fun j => P₁.xvec j && P₂.zvec j) : ℕ) : ZMod 4) := by
        push_cast; rfl
      rw [hmod, I_pow_zmod, pow_mul, Complex.I_sq]
    have h2 : (∏ j : Fin n, cond (P₁.zvec j && P₂.xvec j) (-1 : ℂ) 1) =
        (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) := by
      rw [neg_one_pow_boolCount]
      have hmod : (2 * (boolCount (fun j => P₁.zvec j && P₂.xvec j) : ZMod 4) : ZMod 4) =
          ((2 * boolCount (fun j => P₁.zvec j && P₂.xvec j) : ℕ) : ZMod 4) := by
        push_cast; rfl
      rw [hmod, I_pow_zmod, pow_mul, Complex.I_sq]
    rw [h1, h2]
    unfold commutes
    by_cases hc : (boolCount (fun j => P₁.xvec j && P₂.zvec j) +
        boolCount (fun j => P₁.zvec j && P₂.xvec j)) % 2 = 0
    · simp only [hc, decide_true, ↓reduceIte, one_mul]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hc
      have hpow : (-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j) *
          (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) = 1 := by
        rw [← pow_add, hm, pow_mul]
        norm_num
      have hsq : (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) *
          (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j)
          = ((-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j) *
              (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j)) *
              (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) := by
              rw [mul_assoc, hsq, mul_one]
        _ = (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) := by rw [hpow, one_mul]
    · simp only [hc, decide_false]
      have hmod1 : (boolCount (fun j => P₁.xvec j && P₂.zvec j) +
          boolCount (fun j => P₁.zvec j && P₂.xvec j)) % 2 = 1 := by omega
      have hpow : (-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j) *
          (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) = -1 := by
        rw [← pow_add, ← Nat.div_add_mod (_ + _) 2, hmod1, pow_add, pow_mul]
        norm_num
      have hsq : (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) *
          (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j)
          = ((-1 : ℂ) ^ boolCount (fun j => P₁.xvec j && P₂.zvec j) *
              (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j)) *
              (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) := by
              rw [mul_assoc, hsq, mul_one]
        _ = -1 * (-1 : ℂ) ^ boolCount (fun j => P₁.zvec j && P₂.xvec j) := by rw [hpow]
  split_ifs with hc
  · simp only [apply, mul]
    rw [I_pow_add, I_pow_add, I_pow_add, I_pow_add, hsign]
    simp_rw [Bool.xor_comm (P₁.xvec _) (P₂.xvec _), Bool.xor_comm (P₁.zvec _) (P₂.zvec _)]
    simp only [hc, ↓reduceIte]
    ring
  · simp only [apply, mul]
    rw [I_pow_add, I_pow_add, I_pow_add, I_pow_add, hsign]
    simp_rw [Bool.xor_comm (P₁.xvec _) (P₂.xvec _), Bool.xor_comm (P₁.zvec _) (P₂.zvec _)]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    ring

end PauliOp

end PauliGroup

section CliffordGates

variable {n : ℕ}

/-- Single-qubit Hadamard gate `H_q` on qubit `q`. -/
@[expose] noncomputable def hadamardGate (q : Fin n) (ψ : QubitState n) : QubitState n :=
  fun y => (√2 : ℂ)⁻¹ * (ψ (update y q false) + cond (y q) (-1 : ℂ) 1 * ψ (update y q true))

/-- Single-qubit Phase gate `S_q` (`|0⟩ ↦ |0⟩, |1⟩ ↦ i|1⟩`) on qubit `q`. -/
@[expose] def phaseGate (q : Fin n) (ψ : QubitState n) : QubitState n :=
  fun y => cond (y q) Complex.I 1 * ψ y

/-- Two-qubit `CNOT_{c,t}` gate (`c ≠ t`) on control `c` and target `t`. -/
@[expose] def cnotGate (c t : Fin n) (ψ : QubitState n) : QubitState n :=
  fun y => ψ (update y t (xor (y t) (y c)))

/-- Classical `O(n)` symplectic update of `P` under conjugation by `H_q`. -/
@[expose] def conjH (q : Fin n) (P : PauliOp n) : PauliOp n where
  phase := P.phase + if P.xvec q && P.zvec q then 2 else 0
  xvec := update P.xvec q (P.zvec q)
  zvec := update P.zvec q (P.xvec q)

/-- Classical `O(n)` symplectic update of `P` under conjugation by `S_q`. -/
@[expose] def conjS (q : Fin n) (P : PauliOp n) : PauliOp n where
  phase := P.phase + if P.xvec q then 3 else 0
  xvec := P.xvec
  zvec := update P.zvec q (xor (P.zvec q) (P.xvec q))

/-- Classical `O(n)` symplectic update of `P` under conjugation by `CNOT_{c,t}`. -/
@[expose] def conjCNOT (c t : Fin n) (P : PauliOp n) : PauliOp n where
  phase := P.phase
  xvec := update P.xvec t (xor (P.xvec t) (P.xvec c))
  zvec := update P.zvec c (xor (P.zvec c) (P.zvec t))

private lemma prod_update_bool (f : Fin n → ℂ) (q : Fin n) (a : ℂ) :
    (∏ j : Fin n, if j = q then a else f j) = a * ∏ j ∈ Finset.univ.erase q, f j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Finset.ne_of_mem_erase hj]

/-- **Gottesman–Knill Hadamard conjugation**: `H_q (P ψ) = (conjH q P) (H_q ψ)`. -/
theorem hadamard_conj_pauli (q : Fin n) (P : PauliOp n) (ψ : QubitState n) :
    hadamardGate q (P.apply ψ) = (conjH q P).apply (hadamardGate q ψ) := by
  funext y
  simp only [hadamardGate, PauliOp.apply, conjH]
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have hphase : Complex.I ^ (P.phase + if P.xvec q && P.zvec q then 2 else 0).val =
      Complex.I ^ P.phase.val * (if P.xvec q && P.zvec q then (-1 : ℂ) else 1) := by
    by_cases hxz : P.xvec q && P.zvec q
    · simp only [hxz, ↓reduceIte]
      rw [PauliOp.I_pow_add, h2, Complex.I_sq]
    · simp [hxz]
  rw [hphase]
  -- Factor out the `j ≠ q` terms of the sign product
  have hprod_off : ∀ (w : Fin n → Bool) (hw : ∀ j ≠ q, w j = y j),
      (∏ j : Fin n, cond (P.zvec j && w j) (-1 : ℂ) 1) =
        cond (P.zvec q && w q) (-1 : ℂ) 1 *
          ∏ j ∈ Finset.univ.erase q, cond (P.zvec j && y j) (-1 : ℂ) 1 := by
    intro w hw
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hw j (Finset.ne_of_mem_erase hj)]
  have hprod_conj :
      (∏ j : Fin n, cond (update P.zvec q (P.xvec q) j && y j) (-1 : ℂ) 1) =
        cond (P.xvec q && y q) (-1 : ℂ) 1 *
          ∏ j ∈ Finset.univ.erase q, cond (P.zvec j && y j) (-1 : ℂ) 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    simp only [update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod_off _ (fun j hj => by simp [update_of_ne hj]),
    hprod_off _ (fun j hj => by simp [update_of_ne hj]),
    hprod_conj]
  -- Compare the `ψ` arguments on both sides
  have hargF : (fun j => xor (update y q false j) (P.xvec j)) =
      update (fun j => xor (y j) (update P.xvec q (P.zvec q) j)) q (P.xvec q) := by
    funext j
    by_cases hj : j = q
    · subst hj; simp
    · simp [update_of_ne hj]
  have hargT : (fun j => xor (update y q true j) (P.xvec j)) =
      update (fun j => xor (y j) (update P.xvec q (P.zvec q) j)) q (!P.xvec q) := by
    funext j
    by_cases hj : j = q
    · subst hj; simp
    · simp [update_of_ne hj]
  rw [hargF, hargT]
  set A := ψ (update (fun j => xor (y j) (update P.xvec q (P.zvec q) j)) q false)
  set B := ψ (update (fun j => xor (y j) (update P.xvec q (P.zvec q) j)) q true)
  have hA : ψ (update (fun j => xor (y j) (update P.xvec q (P.zvec q) j)) q (P.xvec q)) =
      if P.xvec q then B else A := by cases P.xvec q <;> rfl
  have hB : ψ (update (fun j => xor (y j) (update P.xvec q (P.zvec q) j)) q (!P.xvec q)) =
      if P.xvec q then A else B := by cases P.xvec q <;> rfl
  rw [hA, hB]
  simp only [update_self]
  cases P.xvec q <;> cases P.zvec q <;> cases y q <;> simp <;> ring

/-- **Gottesman–Knill Phase conjugation**: `S_q (P ψ) = (conjS q P) (S_q ψ)`. -/
theorem phase_conj_pauli (q : Fin n) (P : PauliOp n) (ψ : QubitState n) :
    phaseGate q (P.apply ψ) = (conjS q P).apply (phaseGate q ψ) := by
  funext y
  simp only [phaseGate, PauliOp.apply, conjS]
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hphase : Complex.I ^ (P.phase + if P.xvec q then 3 else 0).val =
      Complex.I ^ P.phase.val * (if P.xvec q then -Complex.I else 1) := by
    by_cases hx : P.xvec q
    · simp only [hx, ↓reduceIte]
      rw [PauliOp.I_pow_add, h3]
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]
        ring
      rw [hI3]
    · simp [hx]
  rw [hphase]
  have hprod :
      (∏ j : Fin n, cond (update P.zvec q (xor (P.zvec q) (P.xvec q)) j && y j) (-1 : ℂ) 1) =
        cond (xor (P.zvec q) (P.xvec q) && y q) (-1 : ℂ) 1 *
          ∏ j ∈ Finset.univ.erase q, cond (P.zvec j && y j) (-1 : ℂ) 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    simp only [update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod0 :
      (∏ j : Fin n, cond (P.zvec j && y j) (-1 : ℂ) 1) =
        cond (P.zvec q && y q) (-1 : ℂ) 1 *
          ∏ j ∈ Finset.univ.erase q, cond (P.zvec j && y j) (-1 : ℂ) 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  rw [hprod, hprod0]
  by_cases hx : P.xvec q <;> by_cases hy : y q
  · cases P.zvec q <;> simp [hx, hy] <;> ring
  · cases P.zvec q <;> simp [hx, hy] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  · cases P.zvec q <;> simp [hx, hy] <;> ring
  · cases P.zvec q <;> simp [hx, hy]

/-- **Gottesman–Knill CNOT conjugation**: `CNOT_{c,t} (P ψ) = (conjCNOT c t P) (CNOT_{c,t} ψ)`. -/
theorem cnot_conj_pauli {c t : Fin n} (hct : c ≠ t) (P : PauliOp n) (ψ : QubitState n) :
    cnotGate c t (P.apply ψ) = (conjCNOT c t P).apply (cnotGate c t ψ) := by
  funext y
  simp only [cnotGate, PauliOp.apply, conjCNOT]
  have harg :
      (fun j => xor (update y t (xor (y t) (y c)) j) (P.xvec j)) =
        update (fun j => xor (y j) (update P.xvec t (xor (P.xvec t) (P.xvec c)) j)) t
          (xor (xor (y t) (update P.xvec t (xor (P.xvec t) (P.xvec c)) t))
            (xor (y c) (update P.xvec t (xor (P.xvec t) (P.xvec c)) c))) := by
    funext j
    rcases eq_or_ne j t with rfl | hjt
    · simp only [update_self, update_of_ne hct]
      cases y j <;> cases y c <;> cases P.xvec j <;> cases P.xvec c <;> rfl
    · simp [update_of_ne hjt]
  have hprod :
      (∏ j : Fin n, cond (P.zvec j && update y t (xor (y t) (y c)) j) (-1 : ℂ) 1) =
        ∏ j : Fin n, cond (update P.zvec c (xor (P.zvec c) (P.zvec t)) j && y j) (-1 : ℂ) 1 := by
    have hsep : ∀ (f : Fin n → ℂ),
        (∏ j : Fin n, f j) = f c * f t * ∏ j ∈ (Finset.univ.erase c).erase t, f j := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c)]
      have ht_mem : t ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hct.symm, Finset.mem_univ t⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase c) f ht_mem]
      ring
    rw [hsep, hsep]
    congr 1
    · simp only [update_of_ne hct, update_of_ne hct.symm, update_self]
      cases P.zvec c <;> cases P.zvec t <;> cases y c <;> cases y t <;> norm_num
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjt : j ≠ t := Finset.ne_of_mem_erase hj
      have hjc : j ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [update_of_ne hjt, update_of_ne hjc]
  rw [harg, hprod]

end CliffordGates

section CliffordCircuits

/-- Elementary Clifford gates on `n` qubits. -/
inductive CliffordGate (n : ℕ)
  | H (q : Fin n)
  | S (q : Fin n)
  | CNOT (c t : Fin n) (hct : c ≠ t)

/-- A Clifford circuit is a list of elementary Clifford gates applied sequentially (head first). -/
abbrev CliffordCircuit (n : ℕ) := List (CliffordGate n)

variable {n : ℕ}

/-- Unitary state evolution under a single Clifford gate. -/
@[expose] noncomputable def evalGate : CliffordGate n → QubitState n → QubitState n
  | .H q => hadamardGate q
  | .S q => phaseGate q
  | .CNOT c t _ => cnotGate c t

/-- Classical `O(n)` symplectic update of a Pauli operator under a single Clifford gate. -/
@[expose] def conjGate : CliffordGate n → PauliOp n → PauliOp n
  | .H q => conjH q
  | .S q => conjS q
  | .CNOT c t _ => conjCNOT c t

theorem evalGate_conj_pauli (g : CliffordGate n) (P : PauliOp n) (ψ : QubitState n) :
    evalGate g (P.apply ψ) = (conjGate g P).apply (evalGate g ψ) := by
  cases g with
  | H q => exact hadamard_conj_pauli q P ψ
  | S q => exact phase_conj_pauli q P ψ
  | CNOT c t hct => exact cnot_conj_pauli hct P ψ

/-- Unitary state evolution under a Clifford circuit. -/
@[expose] noncomputable def evalCircuit : CliffordCircuit n → QubitState n → QubitState n
  | [], ψ => ψ
  | g :: gs, ψ => evalCircuit gs (evalGate g ψ)

/-- Classical symplectic update of a Pauli operator under a Clifford circuit. -/
@[expose] def updatePauli : CliffordCircuit n → PauliOp n → PauliOp n
  | [], P => P
  | g :: gs, P => updatePauli gs (conjGate g P)

/-- **Gottesman–Knill Clifford circuit conjugation**:
for any Clifford circuit `C`, `evalCircuit C (P.apply ψ) = (updatePauli C P).apply (evalCircuit C ψ)`. -/
theorem clifford_conj_pauli (C : CliffordCircuit n) (P : PauliOp n) (ψ : QubitState n) :
    evalCircuit C (P.apply ψ) = (updatePauli C P).apply (evalCircuit C ψ) := by
  induction C generalizing P ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalCircuit, updatePauli]
    rw [evalGate_conj_pauli g P ψ, ih (conjGate g P) (evalGate g ψ)]

/-- **Gottesman–Knill stabilizer tableau update**:
if `ψ` is stabilized by `P` (`P.apply ψ = ψ`), then `evalCircuit C ψ` is stabilized by the
classically updated Pauli operator `updatePauli C P`. -/
theorem clifford_stabilizer_update (C : CliffordCircuit n) (P : PauliOp n) (ψ : QubitState n)
    (hstab : P.apply ψ = ψ) :
    (updatePauli C P).apply (evalCircuit C ψ) = evalCircuit C ψ := by
  rw [← clifford_conj_pauli, hstab]

end CliffordCircuits

section Measurement

variable {n : ℕ}

/-- A state `ψ` is stabilized by `P : PauliOp n` if `P.apply ψ = ψ`. -/
@[expose] def Stabilizes (P : PauliOp n) (ψ : QubitState n) : Prop :=
  P.apply ψ = ψ

/-- **Deterministic measurement outcome `0` (`false`)**:
if `Z_q` stabilizes `ψ`, then measuring qubit `q` yields `1` (`true`) with probability `0`,
and `0` (`false`) with probability `normSq ψ` (`= 1` for normalized states). -/
theorem prob_eq_zero_of_stabilized_Z {q : Fin n} {ψ : QubitState n}
    (hZ : Stabilizes (PauliOp.Z q) ψ) :
    prob1 q ψ = 0 ∧ prob0 q ψ = normSq ψ := by
  have hzero : ∀ y : Fin n → Bool, y q = true → ψ y = 0 := by
    intro y hy
    have hval := congrFun hZ y
    simp only [PauliOp.apply, PauliOp.Z, ZMod.val_zero, pow_zero, one_mul, Bool.xor_false] at hval
    have hprod : (∏ j : Fin n, cond (decide (j = q) && y j) (-1 : ℂ) 1) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      simp only [decide_true, Bool.true_and, hy, Bool.cond_true]
      have hrest : ∏ j ∈ Finset.univ.erase q, cond (decide (j = q) && y j) (-1 : ℂ) 1 = 1 :=
        Finset.prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, mul_one]
    rw [hprod] at hval
    change -1 * ψ y = ψ y at hval
    have : ψ y + ψ y = 0 := by
      calc ψ y + ψ y = -1 * ψ y + ψ y := congrArg (· + ψ y) hval.symm
        _ = 0 := by ring
    rw [← two_mul] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hp1 : prob1 q ψ = 0 := by
    unfold prob1
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [hzero y (Finset.mem_filter.mp hy).2, Complex.normSq_zero]
  exact ⟨hp1, by linarith [prob0_add_prob1 q ψ]⟩

/-- **Deterministic measurement outcome `1` (`true`)**:
if `-Z_q` stabilizes `ψ`, then measuring qubit `q` yields `0` (`false`) with probability `0`,
and `1` (`true`) with probability `normSq ψ` (`= 1` for normalized states). -/
theorem prob_eq_zero_of_stabilized_neg_Z {q : Fin n} {ψ : QubitState n}
    (hZ : Stabilizes (PauliOp.Z q).neg ψ) :
    prob0 q ψ = 0 ∧ prob1 q ψ = normSq ψ := by
  have hzero : ∀ y : Fin n → Bool, y q = false → ψ y = 0 := by
    intro y hy
    have hval := congrFun hZ y
    rw [PauliOp.apply_neg] at hval
    simp only [PauliOp.apply, PauliOp.Z, ZMod.val_zero, pow_zero, one_mul, Bool.xor_false] at hval
    have hprod : (∏ j : Fin n, cond (decide (j = q) && y j) (-1 : ℂ) 1) = 1 :=
      Finset.prod_eq_one fun j _ => by
        by_cases hj : j = q
        · subst hj; simp [hy]
        · simp [hj]
    rw [hprod, one_mul] at hval
    change -ψ y = ψ y at hval
    have : ψ y + ψ y = 0 := by
      calc ψ y + ψ y = -ψ y + ψ y := congrArg (· + ψ y) hval.symm
        _ = 0 := by ring
    rw [← two_mul] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have hp0 : prob0 q ψ = 0 := by
    unfold prob0
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [hzero y (Finset.mem_filter.mp hy).2, Complex.normSq_zero]
  exact ⟨hp0, by linarith [prob0_add_prob1 q ψ]⟩

/-- **Random measurement outcome (`1/2, 1/2`)**:
if `ψ` is stabilized by some Pauli operator `g` that anticommutes with `Z_q` (`g.xvec q = true`),
then `prob0 q ψ = prob1 q ψ = normSq ψ / 2` (so `1 / 2` when `normSq ψ = 1`). -/
theorem prob_eq_half_of_anticommutes {q : Fin n} {g : PauliOp n} {ψ : QubitState n}
    (hg : Stabilizes g ψ) (hx : g.xvec q = true) :
    prob0 q ψ = normSq ψ / 2 ∧ prob1 q ψ = normSq ψ / 2 := by
  have hnorm_eq : ∀ y : Fin n → Bool,
      Complex.normSq (ψ (fun j => xor (y j) (g.xvec j))) = Complex.normSq (ψ y) := by
    intro y
    have hval := congrFun hg y
    simp only [PauliOp.apply] at hval
    conv_rhs => rw [← hval]
    rw [Complex.normSq_mul, Complex.normSq_mul, map_pow, Complex.normSq_I, one_pow,
      one_mul]
    have hprod_norm : Complex.normSq (∏ j : Fin n, cond (g.zvec j && y j) (-1 : ℂ) 1) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      cases g.zvec j && y j <;> simp
    rw [hprod_norm, one_mul]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y j => xor (y j) (g.xvec j)
      invFun := fun y j => xor (y j) (g.xvec j)
      left_inv := fun y => by funext j; simp
      right_inv := fun y => by funext j; simp }
  have hp : prob0 q ψ = prob1 q ψ := by
    unfold prob0 prob1
    refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      change xor (y q) (g.xvec q) = true
      rw [hy, hx]
      rfl
    · intro y₁ _ y₂ _ heq
      exact e.injective heq
    · intro y hy
      refine ⟨e y, ?_, e.left_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      change xor (y q) (g.xvec q) = false
      rw [hy, hx]
      rfl
    · intro y _
      exact (hnorm_eq y).symm
  have hsum := prob0_add_prob1 q ψ
  exact ⟨by linarith, by linarith⟩

/-- The post-measurement state `postMeas q b ψ` is stabilized by `Z_q` (if `b = false`) or
`-Z_q` (if `b = true`). -/
theorem postMeas_stabilized_Z (q : Fin n) (b : Bool) (ψ : QubitState n) :
    Stabilizes (if b then (PauliOp.Z q).neg else PauliOp.Z q) (postMeas q b ψ) := by
  funext y
  cases b with
  | false =>
    change (PauliOp.Z q).apply (postMeas q false ψ) y = postMeas q false ψ y
    simp only [PauliOp.apply, PauliOp.Z, ZMod.val_zero, pow_zero, one_mul, Bool.xor_false, postMeas]
    by_cases hy : y q = false
    · have hprod : (∏ j : Fin n, cond (decide (j = q) && y j) (-1 : ℂ) 1) = 1 :=
        Finset.prod_eq_one fun j _ => by
          by_cases hj : j = q
          · subst hj; simp [hy]
          · simp [hj]
      rw [hprod, one_mul]
    · simp [hy]
  | true =>
    change (PauliOp.Z q).neg.apply (postMeas q true ψ) y = postMeas q true ψ y
    rw [PauliOp.apply_neg]
    simp only [PauliOp.apply, PauliOp.Z, ZMod.val_zero, pow_zero, one_mul, Bool.xor_false, postMeas]
    by_cases hy : y q = true
    · have hprod : (∏ j : Fin n, cond (decide (j = q) && y j) (-1 : ℂ) 1) = -1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
        simp only [decide_true, Bool.true_and, hy, Bool.cond_true]
        have hrest : ∏ j ∈ Finset.univ.erase q, cond (decide (j = q) && y j) (-1 : ℂ) 1 = 1 :=
          Finset.prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hrest, mul_one]
      rw [hprod]
      simp [hy]
    · simp [hy]

/-- Any stabilizer `h` of `ψ` that commutes with `Z_q` (`h.xvec q = false`) continues to
stabilize the post-measurement state `postMeas q b ψ`. -/
theorem postMeas_stabilized_commuting {q : Fin n} (b : Bool) {h : PauliOp n} {ψ : QubitState n}
    (hh : Stabilizes h ψ) (hcomm : h.xvec q = false) :
    Stabilizes h (postMeas q b ψ) := by
  funext y
  simp only [PauliOp.apply, postMeas]
  have hyq : xor (y q) (h.xvec q) = y q := by rw [hcomm, Bool.xor_false]
  simp only [hyq]
  by_cases hy : y q = b
  · simp only [hy, ↓reduceIte]
    have hval := congrFun hh y
    simp only [PauliOp.apply] at hval
    calc Complex.I ^ h.phase.val * (∏ j : Fin n, cond (h.zvec j && y j) (-1 : ℂ) 1) *
          ((√2 : ℂ) * ψ (fun j => xor (y j) (h.xvec j)))
        = (√2 : ℂ) * (Complex.I ^ h.phase.val *
            (∏ j : Fin n, cond (h.zvec j && y j) (-1 : ℂ) 1) *
            ψ (fun j => xor (y j) (h.xvec j))) := by ring
      _ = (√2 : ℂ) * ψ y := by rw [hval]
  · simp [hy]

end Measurement

end GottesmanKnill

end
