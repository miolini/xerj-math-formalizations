module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kawasaki's Theorem (Origami Geometry)

This file formalizes **Kawasaki's theorem** (`Q6379715`) for single-vertex flat-foldable
origami crease patterns, together with the even-degree theorem.

We model a single-vertex crease pattern with `m` creases separating consecutive sector angles
`α : Fin m → ℝ` (`α i > 0`, `∑ i, α i = 2 * π`) via the `O(2)` monodromy (holonomy) matrix
`foldChain m α : Matrix (Fin 2) (Fin 2) ℝ`, obtained by composing the sector rotation `rot (α i)`
and crease reflection `refl` around each of the `m` creases.

## Main Definitions

* `Kawasaki.rot θ`: the `2 × 2` rotation matrix by angle `θ` in `SO(2)`.
* `Kawasaki.refl`: the `2 × 2` reflection matrix `diag(1, -1)` in `O(2)`.
* `Kawasaki.foldChain m α`: the `O(2)` holonomy matrix `∏_{i} (refl * rot (α i))` around a
  single vertex with `m` sector angles `α`.
* `Kawasaki.altSum`, `Kawasaki.evenSum`, `Kawasaki.oddSum`: the alternating, even-indexed,
  and odd-indexed sums of sector angles for `2 * n` creases.

## Main Results

* `Kawasaki.kawasaki_even_creases`: if `foldChain m α = 1`, then `Even m` (a flat-foldable
  vertex must have an even number of creases).
* `Kawasaki.foldChain_even`: `foldChain (2 * n) α = rot (altSum α)`.
* `Kawasaki.kawasaki_altSum_iff`: for `n ≥ 1`, `∀ i, 0 < α i`, `∑ i, α i = 2 * π`,
  `foldChain (2 * n) α = 1 ↔ altSum α = 0`.
* `Kawasaki.kawasaki_evenSum_iff`: `foldChain (2 * n) α = 1 ↔ evenSum α = Real.pi`.
* `Kawasaki.kawasaki_oddSum_iff`: `foldChain (2 * n) α = 1 ↔ oddSum α = Real.pi`.
* `Kawasaki.kawasaki_theorem`: full 4-way equivalence between flat-foldability
  (`foldChain (2 * n) α = 1`), `altSum α = 0`, `evenSum α = π`, and `oddSum α = π`.
-/

public section

namespace Kawasaki

open Matrix

/-- The `2 × 2` rotation matrix by angle `θ`. -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The `2 × 2` reflection matrix across the horizontal axis. -/
def refl : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- The `O(2)` holonomy matrix of folding around a single vertex with `m` consecutive sector
angles `α : Fin m → ℝ`: each step rotates by `α i` across sector `i` and reflects across the
next crease. -/
noncomputable def foldChain : (m : ℕ) → (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | m + 1, α => (refl * rot (α (Fin.last m))) * foldChain m (fun i => α i.castSucc)

/-- The alternating sum `∑ i : Fin (2 * n), (-1)^i * α_i`. -/
def altSum {n : ℕ} (α : Fin (2 * n) → ℝ) : ℝ :=
  ∑ i : Fin (2 * n), (-1 : ℝ) ^ i.val * α i

/-- The sum of even-indexed sector angles `∑ k : Fin n, α (2k)`. -/
def evenSum {n : ℕ} (α : Fin (2 * n) → ℝ) : ℝ :=
  ∑ k : Fin n, α ⟨2 * k.val, by omega⟩

/-- The sum of odd-indexed sector angles `∑ k : Fin n, α (2k + 1)`. -/
def oddSum {n : ℕ} (α : Fin (2 * n) → ℝ) : ℝ :=
  ∑ k : Fin n, α ⟨2 * k.val + 1, by omega⟩

private lemma rot_zero : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

private lemma rot_mul_rot (θ₁ θ₂ : ℝ) : rot θ₁ * rot θ₂ = rot (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma refl_mul_refl : refl * refl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refl, Matrix.mul_apply, Fin.sum_univ_two]

private lemma refl_mul_rot (θ : ℝ) : refl * rot θ = rot (-θ) * refl := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, refl, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

private lemma det_rot (θ : ℝ) : (rot θ).det = 1 := by
  simp only [rot, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one]
  have := Real.cos_sq_add_sin_sq θ
  linarith

private lemma det_refl : refl.det = -1 := by
  simp [refl, Matrix.det_fin_two]

/-- The determinant of the `m`-crease holonomy matrix is `(-1)^m`. -/
lemma det_foldChain (m : ℕ) (α : Fin m → ℝ) :
    (foldChain m α).det = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp [foldChain]
  | succ m ih =>
    simp only [foldChain, Matrix.det_mul, det_refl, det_rot, ih, pow_succ']
    ring

/-- **Even-Degree Theorem for Flat-Foldable Vertices**:
If the `O(2)` holonomy around a single vertex closes up to the identity, then the number of
creases `m` must be even. -/
theorem kawasaki_even_creases {m : ℕ} {α : Fin m → ℝ} (h : foldChain m α = 1) : Even m := by
  have hdet : (-1 : ℝ) ^ m = 1 := by
    rw [← det_foldChain m α, h, Matrix.det_one]
  rcases Nat.even_or_odd m with hev | ⟨k, rfl⟩
  · exact hev
  · rw [pow_add, pow_mul] at hdet
    norm_num at hdet

private lemma sum_two_mul_succ {n : ℕ} (f : Fin (2 * (n + 1)) → ℝ) :
    ∑ i : Fin (2 * (n + 1)), f i =
    (∑ i : Fin (2 * n), f i.castSucc.castSucc) +
      f (Fin.last (2 * n)).castSucc + f (Fin.last (2 * n + 1)) := by
  change ∑ i : Fin ((2 * n + 1) + 1), f i = _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

/-- Closed-form formula for the holonomy of an even number of creases:
`foldChain (2 * n) α = rot (altSum α)`. -/
theorem foldChain_even (n : ℕ) (α : Fin (2 * n) → ℝ) :
    foldChain (2 * n) α = rot (altSum α) := by
  induction n with
  | zero =>
    simp [foldChain, altSum, rot_zero]
  | succ n ih =>
    change (refl * rot (α (Fin.last (2 * n + 1)))) *
        ((refl * rot (α (Fin.last (2 * n)).castSucc)) *
          foldChain (2 * n) (fun i => α i.castSucc.castSucc)) =
      rot (altSum α)
    rw [ih (fun i => α i.castSucc.castSucc)]
    have hmul :
        (refl * rot (α (Fin.last (2 * n + 1)))) *
          ((refl * rot (α (Fin.last (2 * n)).castSucc)) *
            rot (altSum (fun i => α i.castSucc.castSucc))) =
        rot (altSum (fun i => α i.castSucc.castSucc) +
          α (Fin.last (2 * n)).castSucc - α (Fin.last (2 * n + 1))) := by
      calc (refl * rot (α (Fin.last (2 * n + 1)))) *
            ((refl * rot (α (Fin.last (2 * n)).castSucc)) *
              rot (altSum (fun i => α i.castSucc.castSucc)))
          = (refl * rot (α (Fin.last (2 * n + 1))) * refl) *
              (rot (α (Fin.last (2 * n)).castSucc) *
                rot (altSum (fun i => α i.castSucc.castSucc))) := by
              simp only [Matrix.mul_assoc]
        _ = (rot (-α (Fin.last (2 * n + 1))) * (refl * refl)) *
              rot (α (Fin.last (2 * n)).castSucc + altSum (fun i => α i.castSucc.castSucc)) := by
              rw [refl_mul_rot, rot_mul_rot]; simp only [Matrix.mul_assoc]
        _ = rot (-α (Fin.last (2 * n + 1))) *
              rot (α (Fin.last (2 * n)).castSucc + altSum (fun i => α i.castSucc.castSucc)) := by
              rw [refl_mul_refl, Matrix.mul_one]
        _ = rot (altSum (fun i => α i.castSucc.castSucc) +
              α (Fin.last (2 * n)).castSucc - α (Fin.last (2 * n + 1))) := by
              rw [rot_mul_rot]; congr 1; ring
    rw [hmul]
    congr 1
    unfold altSum
    rw [sum_two_mul_succ]
    have hev : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, hev]; norm_num
    simp only [Fin.val_castSucc, Fin.val_last, hev, hodd]
    ring

/-- Sum decomposition: `∑ i, α i = evenSum α + oddSum α`. -/
lemma sum_eq_evenSum_add_oddSum {n : ℕ} (α : Fin (2 * n) → ℝ) :
    ∑ i : Fin (2 * n), α i = evenSum α + oddSum α := by
  induction n with
  | zero => simp [evenSum, oddSum]
  | succ n ih =>
    unfold evenSum oddSum
    rw [sum_two_mul_succ, Fin.sum_univ_castSucc (n := n), Fin.sum_univ_castSucc (n := n)]
    have hih := ih (fun i => α i.castSucc.castSucc)
    unfold evenSum oddSum at hih
    simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢
    have h1 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) = (Fin.last (2 * n)).castSucc := by
      ext; simp
    have h2 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) = Fin.last (2 * n + 1) := by
      ext; simp
    rw [h1, h2]
    have hcast : ∀ k : Fin n,
        (⟨2 * k.val, by omega⟩ : Fin (2 * (n + 1))) =
        (⟨2 * k.val, by omega⟩ : Fin (2 * n)).castSucc.castSucc := fun k => by ext; simp
    have hcast2 : ∀ k : Fin n,
        (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (n + 1))) =
        (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)).castSucc.castSucc := fun k => by ext; simp
    simp_rw [hcast, hcast2]
    linarith

/-- Alternating sum decomposition: `altSum α = evenSum α - oddSum α`. -/
lemma altSum_eq_evenSum_sub_oddSum {n : ℕ} (α : Fin (2 * n) → ℝ) :
    altSum α = evenSum α - oddSum α := by
  induction n with
  | zero => simp [altSum, evenSum, oddSum]
  | succ n ih =>
    unfold altSum evenSum oddSum
    rw [sum_two_mul_succ, Fin.sum_univ_castSucc (n := n), Fin.sum_univ_castSucc (n := n)]
    have hih := ih (fun i => α i.castSucc.castSucc)
    unfold altSum evenSum oddSum at hih
    have hev : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, hev]; norm_num
    simp only [Fin.val_castSucc, Fin.val_last, hev, hodd] at hih ⊢
    have h1 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) = (Fin.last (2 * n)).castSucc := by
      ext; simp
    have h2 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) = Fin.last (2 * n + 1) := by
      ext; simp
    rw [h1, h2]
    have hcast : ∀ k : Fin n,
        (⟨2 * k.val, by omega⟩ : Fin (2 * (n + 1))) =
        (⟨2 * k.val, by omega⟩ : Fin (2 * n)).castSucc.castSucc := fun k => by ext; simp
    have hcast2 : ∀ k : Fin n,
        (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (n + 1))) =
        (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)).castSucc.castSucc := fun k => by ext; simp
    simp_rw [hcast, hcast2]
    linarith

private lemma rot_eq_one_iff (θ : ℝ) :
    rot θ = 1 ↔ ∃ k : ℤ, θ = k * (2 * Real.pi) := by
  constructor
  · intro h
    have hcos : Real.cos θ = 1 := by
      have := congr_fun (congr_fun h 0) 0
      simpa [rot] using this
    have hcos_ang : Real.Angle.cos (θ : Real.Angle) = Real.Angle.cos 0 := by
      simpa using hcos
    have hang : (θ : Real.Angle) = 0 := by
      rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hcos_ang with h0 | h0
      · exact h0
      · simpa using h0
    obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hang
    refine ⟨k, ?_⟩
    rw [← hk, zsmul_eq_mul]
  · rintro ⟨k, rfl⟩
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have h1 : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [h1]
      exact Real.sin_int_mul_pi (2 * k)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Real.cos_int_mul_two_pi, hsin]

/-- **Kawasaki's Theorem (alternating sum form)**:
For a single-vertex crease pattern with `2 * n` (`n ≥ 1`) positive sector angles summing to
`2 * π`, the `O(2)` holonomy closes up to the identity if and only if the alternating sum of
sector angles is `0`. -/
theorem kawasaki_altSum_iff {n : ℕ} (hn : 1 ≤ n) {α : Fin (2 * n) → ℝ}
    (hpos : ∀ i, 0 < α i) (hsum : ∑ i, α i = 2 * Real.pi) :
    foldChain (2 * n) α = 1 ↔ altSum α = 0 := by
  rw [foldChain_even, rot_eq_one_iff]
  have hev_pos : 0 < evenSum α :=
    Finset.sum_pos (fun k _ => hpos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hodd_pos : 0 < oddSum α :=
    Finset.sum_pos (fun k _ => hpos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have htot := sum_eq_evenSum_add_oddSum α
  have halt := altSum_eq_evenSum_sub_oddSum α
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rintro ⟨k, hk⟩
    have hgt : -(2 * Real.pi) < altSum α := by linarith
    have hlt : altSum α < 2 * Real.pi := by linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [hk, hk0]; simp
  · intro h0
    exact ⟨0, by simp [h0]⟩

/-- **Kawasaki's Theorem (even-angle sum form)**:
The vertex is flat-foldable iff the sum of even-indexed sector angles equals `π`. -/
theorem kawasaki_evenSum_iff {n : ℕ} (hn : 1 ≤ n) {α : Fin (2 * n) → ℝ}
    (hpos : ∀ i, 0 < α i) (hsum : ∑ i, α i = 2 * Real.pi) :
    foldChain (2 * n) α = 1 ↔ evenSum α = Real.pi := by
  rw [kawasaki_altSum_iff hn hpos hsum]
  have htot := sum_eq_evenSum_add_oddSum α
  have halt := altSum_eq_evenSum_sub_oddSum α
  constructor <;> intro h <;> linarith

/-- **Kawasaki's Theorem (odd-angle sum form)**:
The vertex is flat-foldable iff the sum of odd-indexed sector angles equals `π`. -/
theorem kawasaki_oddSum_iff {n : ℕ} (hn : 1 ≤ n) {α : Fin (2 * n) → ℝ}
    (hpos : ∀ i, 0 < α i) (hsum : ∑ i, α i = 2 * Real.pi) :
    foldChain (2 * n) α = 1 ↔ oddSum α = Real.pi := by
  rw [kawasaki_altSum_iff hn hpos hsum]
  have htot := sum_eq_evenSum_add_oddSum α
  have halt := altSum_eq_evenSum_sub_oddSum α
  constructor <;> intro h <;> linarith

/-- **Kawasaki's Theorem (full 4-way equivalence)**:
For a single-vertex crease pattern with `2 * n` (`n ≥ 1`) positive sector angles summing to
`2 * π`, flat-foldability (`foldChain (2 * n) α = 1`), vanishing alternating sum
(`altSum α = 0`), `evenSum α = π`, and `oddSum α = π` are all mutually equivalent. -/
theorem kawasaki_theorem {n : ℕ} (hn : 1 ≤ n) {α : Fin (2 * n) → ℝ}
    (hpos : ∀ i, 0 < α i) (hsum : ∑ i, α i = 2 * Real.pi) :
    (foldChain (2 * n) α = 1 ↔ altSum α = 0) ∧
    (altSum α = 0 ↔ evenSum α = Real.pi) ∧
    (evenSum α = Real.pi ↔ oddSum α = Real.pi) := by
  have h1 := kawasaki_altSum_iff hn hpos hsum
  have h2 := kawasaki_evenSum_iff hn hpos hsum
  have h3 := kawasaki_oddSum_iff hn hpos hsum
  exact ⟨h1, h1.symm.trans h2, h2.symm.trans h3⟩

end Kawasaki
