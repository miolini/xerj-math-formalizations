module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős-Nagy theorem

This file formalizes the Erdős-Nagy polygon-flipping theorem (`Q5385324` in the Xerj Math
observatory / Mathlib 1000+ list):

* `ErdosNagy.det2`, `ErdosNagy.reflectLine`: 2D determinant (signed area) and reflection across
  a line in `ℂ`.
* `ErdosNagy.signedArea`, `ErdosNagy.perimeter`, `ErdosNagy.IsConvexPolygon`: polygon
  observables and convexity.
* `ErdosNagy.IsPocket`, `ErdosNagy.flipPocket`: pockets on a supporting hull chord and pocket
  reflection.
* `ErdosNagy.flipPocket_edge_length`, `ErdosNagy.flipPocket_perimeter`: preservation of all cyclic
  edge lengths and perimeter.
* `ErdosNagy.flipPocket_dist_mono`, `ErdosNagy.flipPocket_dist_sum_strict`,
  `ErdosNagy.flipPocket_dist_interior_strict`: strict monotonicity of pairwise distances and
  distances from an interior point.
* `ErdosNagy.flipPocket_signedArea_eq`, `ErdosNagy.flipPocket_signedArea_strict`: exact change
  and strict increase of signed area under pocket flips.
* `ErdosNagy.exists_pocket_of_not_convex`: existence of a pocket for any non-convex polygon
  in general position.
* `ErdosNagy.erdos_nagy_compactness`, `ErdosNagy.erdos_nagy_of_finite_states`,
  `ErdosNagy.erdos_nagy_of_step_bound`: compactness and finite-step convexification theorems.
-/

@[expose] public section

namespace ErdosNagy

noncomputable section

open Finset

/-- 2D determinant (twice the signed area of the triangle `0, u, v`) in `ℂ`. -/
def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma det2_eq_im_star_mul (u v : ℂ) : det2 u v = (star u * v).im := by
  simp [det2, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma det2_self (u : ℂ) : det2 u u = 0 := by simp [det2]; ring

private lemma det2_skew (u v : ℂ) : det2 u v = -det2 v u := by simp [det2]; ring

/-- Reflection of `z : ℂ` across the line through `a` and `b` (identity if `a = b`). -/
def reflectLine (a b z : ℂ) : ℂ :=
  if a = b then z else a + ((b - a) / star (b - a)) * star (z - a)

@[simp]
lemma reflectLine_left (a b : ℂ) : reflectLine a b a = a := by
  by_cases h : a = b <;> simp [reflectLine, h]

@[simp]
lemma reflectLine_right (a b : ℂ) : reflectLine a b b = b := by
  by_cases h : a = b
  · simp [reflectLine, h]
  · simp only [reflectLine, h, ↓reduceIte]
    have hne : star (b - a) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
    rw [div_mul_cancel₀ _ hne]
    ring

lemma reflectLine_isometry (a b z w : ℂ) :
    ‖reflectLine a b z - reflectLine a b w‖ = ‖z - w‖ := by
  by_cases h : a = b
  · simp [reflectLine, h]
  · simp only [reflectLine, h, ↓reduceIte]
    have hsub : (a + (b - a) / star (b - a) * star (z - a)) -
        (a + (b - a) / star (b - a) * star (w - a)) =
        ((b - a) / star (b - a)) * star (z - w) := by
      calc (a + (b - a) / star (b - a) * star (z - a)) -
            (a + (b - a) / star (b - a) * star (w - a))
          = ((b - a) / star (b - a)) * (star (z - a) - star (w - a)) := by ring
        _ = ((b - a) / star (b - a)) * star ((z - a) - (w - a)) := by rw [← star_sub]
        _ = ((b - a) / star (b - a)) * star (z - w) := by rw [sub_sub_sub_cancel_right]
    rw [hsub, norm_mul, norm_div, norm_star, norm_star]
    have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    rw [div_self hne, one_mul]

lemma reflectLine_involutive (a b z : ℂ) : reflectLine a b (reflectLine a b z) = z := by
  by_cases h : a = b
  · simp [reflectLine, h]
  · simp only [reflectLine, h, ↓reduceIte]
    have hne1 : star (b - a) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
    have hne2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [add_sub_cancel_left, star_mul, star_div₀, star_star]
    field_simp
    ring

lemma reflectLine_det_neg (a b z : ℂ) :
    det2 (b - a) (reflectLine a b z - a) = -det2 (b - a) (z - a) := by
  by_cases h : a = b
  · simp [reflectLine, h, det2]
  · simp only [reflectLine, h, ↓reduceIte, add_sub_cancel_left]
    rw [det2_eq_im_star_mul, det2_eq_im_star_mul]
    have hne : star (b - a) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
    have h_eq : star (b - a) * ((b - a) / star (b - a) * star (z - a)) =
        star (star (b - a) * (z - a)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hne, star_mul, star_star, mul_comm]
    simp only [Complex.star_def] at h_eq ⊢
    rw [h_eq, Complex.conj_im]

lemma reflectLine_norm_sq_diff {a b : ℂ} (hab : a ≠ b) (z v : ℂ) :
    ‖reflectLine a b z - v‖ ^ 2 - ‖z - v‖ ^ 2 =
      4 * det2 (b - a) (z - a) * det2 (b - a) (v - a) / ‖b - a‖ ^ 2 := by
  let d := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hd_norm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  let p := (z - a) / d
  let q := (v - a) / d
  have h1 : ‖z - v‖ ^ 2 = ‖d‖ ^ 2 * ‖p - q‖ ^ 2 := by
    have : z - v = d * (p - q) := by dsimp [p, q, d]; field_simp; ring
    rw [this, norm_mul, mul_pow]
  have h2 : ‖reflectLine a b z - v‖ ^ 2 = ‖d‖ ^ 2 * ‖star p - q‖ ^ 2 := by
    have h_refl : reflectLine a b z - v = d * (star p - q) := by
      simp only [reflectLine, hab, ↓reduceIte, p, q, d]
      rw [star_div₀]
      field_simp
      ring
    rw [h_refl, norm_mul, mul_pow]
  have hp_im : p.im = det2 d (z - a) / ‖d‖ ^ 2 := by
    dsimp [p]
    rw [← Complex.normSq_eq_norm_sq, Complex.div_im, det2]
    ring
  have hq_im : q.im = det2 d (v - a) / ‖d‖ ^ 2 := by
    dsimp [q]
    rw [← Complex.normSq_eq_norm_sq, Complex.div_im, det2]
    ring
  have hdiff_pq : ‖star p - q‖ ^ 2 - ‖p - q‖ ^ 2 = 4 * p.im * q.im := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h2, h1, ← mul_sub, hdiff_pq, hp_im, hq_im]
  dsimp only [d]
  field_simp

lemma reflectLine_dist_le {a b : ℂ} (hab : a ≠ b) (s : ℝ) (hs : s ≠ 0) (z v : ℂ)
    (hz : 0 ≤ s * det2 (b - a) (z - a)) (hv : 0 ≤ s * det2 (b - a) (v - a)) :
    ‖z - v‖ ≤ ‖reflectLine a b z - v‖ := by
  have hsq : ‖z - v‖ ^ 2 ≤ ‖reflectLine a b z - v‖ ^ 2 := by
    have hdiff := reflectLine_norm_sq_diff hab z v
    have hprod : 0 ≤ det2 (b - a) (z - a) * det2 (b - a) (v - a) := by
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have hmul : 0 ≤ (s * det2 (b - a) (z - a)) * (s * det2 (b - a) (v - a)) :=
        mul_nonneg hz hv
      have heq : (s * det2 (b - a) (z - a)) * (s * det2 (b - a) (v - a)) =
          s ^ 2 * (det2 (b - a) (z - a) * det2 (b - a) (v - a)) := by ring
      rw [heq] at hmul
      exact nonneg_of_mul_nonneg_right hmul hs2
    have h4 : 0 ≤ 4 * det2 (b - a) (z - a) * det2 (b - a) (v - a) / ‖b - a‖ ^ 2 := by
      apply div_nonneg
      · linarith
      · positivity
    linarith
  nlinarith [norm_nonneg (z - v), norm_nonneg (reflectLine a b z - v)]

lemma reflectLine_dist_lt {a b : ℂ} (hab : a ≠ b) (s : ℝ) (hs : s ≠ 0) (z v : ℂ)
    (hz : 0 < s * det2 (b - a) (z - a)) (hv : 0 < s * det2 (b - a) (v - a)) :
    ‖z - v‖ < ‖reflectLine a b z - v‖ := by
  have hsq : ‖z - v‖ ^ 2 < ‖reflectLine a b z - v‖ ^ 2 := by
    have hdiff := reflectLine_norm_sq_diff hab z v
    have hprod : 0 < det2 (b - a) (z - a) * det2 (b - a) (v - a) := by
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have hmul : 0 < (s * det2 (b - a) (z - a)) * (s * det2 (b - a) (v - a)) :=
        mul_pos hz hv
      have heq : (s * det2 (b - a) (z - a)) * (s * det2 (b - a) (v - a)) =
          s ^ 2 * (det2 (b - a) (z - a) * det2 (b - a) (v - a)) := by ring
      rw [heq] at hmul
      exact pos_of_mul_pos_right hmul hs2.le
    have hba_pos : 0 < ‖b - a‖ ^ 2 := by
      have : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
      positivity
    have h4 : 0 < 4 * det2 (b - a) (z - a) * det2 (b - a) (v - a) / ‖b - a‖ ^ 2 := by
      apply div_pos
      · linarith
      · exact hba_pos
    linarith
  nlinarith [norm_nonneg (z - v), norm_nonneg (reflectLine a b z - v)]

/-- Signed area of a polygon `P : Fin n → ℂ` via the shoelace formula. -/
def signedArea {n : ℕ} [NeZero n] (P : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin n, det2 (P k) (P (k + 1))

/-- Perimeter (sum of cyclic edge lengths) of a polygon `P : Fin n → ℂ`. -/
def perimeter {n : ℕ} [NeZero n] (P : Fin n → ℂ) : ℝ :=
  ∑ k : Fin n, ‖P (k + 1) - P k‖

/-- A polygon `P : Fin n → ℂ` is convex if all vertices lie in the same closed half-plane
of every directed edge `P k → P (k + 1)`. -/
def IsConvexPolygon {n : ℕ} [NeZero n] (P : Fin n → ℂ) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ ∀ k m : Fin n, 0 ≤ s * det2 (P (k + 1) - P k) (P m - P k)

/-- The open cyclic arc strictly between `i` and `j` in `Fin n`. -/
def openArc {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k => 0 < (k - i).val ∧ (k - i).val < (j - i).val

lemma notMem_openArc_left {n : ℕ} [NeZero n] (i j : Fin n) : i ∉ openArc i j := by
  intro h
  have h1 := (mem_filter.mp h).2.1
  have h0 : i - i = 0 := sub_self i
  rw [h0, Fin.val_zero] at h1
  exact Nat.lt_irrefl 0 h1

lemma notMem_openArc_right {n : ℕ} (i j : Fin n) : j ∉ openArc i j := by
  simp [openArc]

/-- A pair `(i, j)` forms a **pocket** of `P` if `P i ≠ P j`, `openArc i j` is nonempty,
all vertices of `P` lie on one closed side of the line `P i P j`, and at least one vertex in
`openArc i j` lies strictly on that side. -/
def IsPocket {n : ℕ} (P : Fin n → ℂ) (i j : Fin n) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ P i ≠ P j ∧ (openArc i j).Nonempty ∧
    (∀ k : Fin n, 0 ≤ s * det2 (P j - P i) (P k - P i)) ∧
    (∃ u ∈ openArc i j, 0 < s * det2 (P j - P i) (P u - P i))

/-- Flipping the pocket `(i, j)` reflects all vertices in `openArc i j` across the line
through `P i` and `P j`, leaving all other vertices fixed. -/
def flipPocket {n : ℕ} (P : Fin n → ℂ) (i j : Fin n) : Fin n → ℂ :=
  fun k => if k ∈ openArc i j then reflectLine (P i) (P j) (P k) else P k

/-- Every pocket flip preserves all cyclic edge lengths. -/
theorem flipPocket_edge_length {n : ℕ} [NeZero n] (P : Fin n → ℂ) (i j k : Fin n) :
    ‖flipPocket P i j (k + 1) - flipPocket P i j k‖ = ‖P (k + 1) - P k‖ := by
  by_cases h1 : k ∈ openArc i j <;> by_cases h2 : k + 1 ∈ openArc i j
  · simp [flipPocket, h1, h2, reflectLine_isometry]
  · -- `k ∈ openArc i j`, `k + 1 ∉ openArc i j` => `k + 1 = j`!
    have hk_lt : (k - i).val < (j - i).val := (mem_filter.mp h1).2.2
    have hkj : k + 1 = j := by
      have h_not : ¬ (0 < (k + 1 - i).val ∧ (k + 1 - i).val < (j - i).val) := by
        simpa [openArc] using h2
      have hlt_n : (k - i).val + 1 < n := lt_of_le_of_lt hk_lt (j - i).isLt
      have hn1 : 1 < n := by omega
      have hk1 : (k + 1 - i).val = (k - i).val + 1 := by
        have h_eq : k + 1 - i = k - i + 1 := add_sub_right_comm k 1 i
        rw [h_eq, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hlt_n]
      have h_le : (j - i).val ≤ (k + 1 - i).val := by
        by_contra hlt
        push Not at hlt
        exact h_not ⟨by omega, hlt⟩
      have hval : (k + 1 - i).val = (j - i).val := by omega
      have hsub : k + 1 - i = j - i := Fin.ext hval
      calc k + 1 = (k + 1 - i) + i := (sub_add_cancel (k + 1) i).symm
        _ = (j - i) + i := by rw [hsub]
        _ = j := sub_add_cancel j i
    simp only [flipPocket, h1, h2, ↓reduceIte]
    have h_eq : P (k + 1) - reflectLine (P i) (P j) (P k) =
        reflectLine (P i) (P j) (P j) - reflectLine (P i) (P j) (P k) := by
      rw [hkj, reflectLine_right]
    rw [h_eq, reflectLine_isometry, hkj]
  · -- `k ∉ openArc i j`, `k + 1 ∈ openArc i j` => `k = i`!
    have hk1_pos : 0 < (k + 1 - i).val := (mem_filter.mp h2).2.1
    have hk1_lt : (k + 1 - i).val < (j - i).val := (mem_filter.mp h2).2.2
    have hki : k = i := by
      by_contra hne
      have hki_pos : 0 < (k - i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
      have hn1 : 1 < n := by
        have := (j - i).isLt
        omega
      have hk1_eq : (k + 1 - i).val = (k - i).val + 1 := by
        have h_eq : k + 1 - i = k - i + 1 := add_sub_right_comm k 1 i
        rw [h_eq]
        by_cases hmax : (k - i).val + 1 < n
        · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hmax]
        · have h_last : (k - i).val = n - 1 := by have := (k - i).isLt; omega
          have h_zero : k - i + 1 = 0 := Fin.ext (by
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, h_last, Fin.val_zero,
              Nat.sub_add_cancel (by omega), Nat.mod_self])
          rw [h_eq, h_zero, Fin.val_zero] at hk1_pos
          exact absurd hk1_pos (Nat.lt_irrefl 0)
      have h_mem : k ∈ openArc i j := by
        simp only [openArc, mem_filter, mem_univ, true_and]
        exact ⟨hki_pos, by omega⟩
      exact h1 h_mem
    simp only [flipPocket, h1, h2, ↓reduceIte]
    have h_eq : reflectLine (P i) (P j) (P (k + 1)) - P k =
        reflectLine (P i) (P j) (P (k + 1)) - reflectLine (P i) (P j) (P i) := by
      rw [hki, reflectLine_left]
    rw [h_eq, reflectLine_isometry, hki]
  · simp [flipPocket, h1, h2]

/-- Every pocket flip preserves the total perimeter of the polygon. -/
theorem flipPocket_perimeter {n : ℕ} [NeZero n] (P : Fin n → ℂ) (i j : Fin n) :
    perimeter (flipPocket P i j) = perimeter P := by
  dsimp [perimeter]
  refine sum_congr rfl fun k _ => flipPocket_edge_length P i j k

private lemma det2_add_left (a b c : ℂ) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring

private lemma det2_add_right (a b c : ℂ) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring

private lemma det2_sub_right (a b c : ℂ) : det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2]; ring

private lemma reflectLine_det2_area {a b : ℂ} (hab : a ≠ b) (z w : ℂ) :
    det2 (reflectLine a b z - a) (reflectLine a b w - a) = -det2 (z - a) (w - a) := by
  simp only [reflectLine, hab, ↓reduceIte, add_sub_cancel_left]
  rw [det2_eq_im_star_mul, det2_eq_im_star_mul]
  let u := (b - a) / star (b - a)
  have hu_norm : star u * u = 1 := by
    dsimp [u]
    have h1 : star (b - a) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr hab.symm)
    have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp only [map_div₀, Complex.conj_conj]
    field_simp
    exact div_self h1
  have h_prod : star (u * star (z - a)) * (u * star (w - a)) =
      star (star (z - a) * (w - a)) := by
    rw [star_mul, star_star]
    calc (z - a) * star u * (u * star (w - a))
        = (z - a) * (star u * u) * star (w - a) := by ring
      _ = (z - a) * 1 * star (w - a) := by rw [hu_norm]
      _ = star (star (z - a) * (w - a)) := by
          rw [mul_one, star_mul, star_star, mul_comm]
  rw [h_prod]
  simp only [Complex.star_def, Complex.conj_im]

/-- Exact change in `signedArea` under a pocket flip:
`signedArea (flipPocket P i j) = signedArea P - ∑ k ∈ insert i (openArc i j), det2 (P k - P i) (P (k + 1) - P i)`. -/
theorem flipPocket_signedArea_eq {n : ℕ} [NeZero n] (P : Fin n → ℂ) {i j : Fin n}
    (hij : P i ≠ P j) :
    signedArea (flipPocket P i j) =
      signedArea P - ∑ k ∈ insert i (openArc i j), det2 (P k - P i) (P (k + 1) - P i) := by
  let Q := flipPocket P i j
  let a := P i
  by_cases h_ne : (openArc i j).Nonempty
  · have hij_ne : i ≠ j := fun h => hij (congrArg P h)
    have h_succ_not : ∀ k ∉ insert i (openArc i j), k + 1 ∉ openArc i j := by
      intro k hk hk1
      have hki : k ≠ i := fun h => by rw [h] at hk; exact hk (mem_insert_self i _)
      have hki_pos : 0 < (k - i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hki)
      have hk1_lt : (k + 1 - i).val < (j - i).val := (mem_filter.mp hk1).2.2
      have hn1 : 1 < n := by have := (j - i).isLt; omega
      have hk1_eq : (k + 1 - i).val = (k - i).val + 1 := by
        have h_eq : k + 1 - i = k - i + 1 := add_sub_right_comm k 1 i
        rw [h_eq]
        by_cases hmax : (k - i).val + 1 < n
        · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hmax]
        · have h_last : (k - i).val = n - 1 := by have := (k - i).isLt; omega
          have h_zero : k - i + 1 = 0 := Fin.ext (by
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, h_last, Fin.val_zero,
              Nat.sub_add_cancel (by omega), Nat.mod_self])
          have hk1_pos : 0 < (k + 1 - i).val := (mem_filter.mp hk1).2.1
          rw [h_eq, h_zero, Fin.val_zero] at hk1_pos
          exact absurd hk1_pos (Nat.lt_irrefl 0)
      exact hk (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hki_pos, by omega⟩))
    have hQ_arc : ∀ k ∈ insert i (openArc i j), Q k = reflectLine a (P j) (P k) := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk'
      · simp [Q, flipPocket, notMem_openArc_left, a]
      · simp [Q, flipPocket, hk', a]
    have hQ_succ_arc : ∀ k ∈ insert i (openArc i j), Q (k + 1) = reflectLine a (P j) (P (k + 1)) := by
      intro k hk
      by_cases hk1 : k + 1 ∈ openArc i j
      · simp [Q, flipPocket, hk1, a]
      · rcases mem_insert.mp hk with hki | hk'
        · rw [hki] at hk1 ⊢
          obtain ⟨u, hu⟩ := h_ne
          have hu_pos : 0 < (u - i).val := (mem_filter.mp hu).2.1
          have hu_lt : (u - i).val < (j - i).val := (mem_filter.mp hu).2.2
          have hn1 : 1 < n := by have := (j - i).isLt; omega
          have h1_val : (i + 1 - i).val = 1 := by
            have h_eq : i + 1 - i = 1 := add_sub_cancel_left i 1
            rw [h_eq, Fin.val_one', Nat.mod_eq_of_lt hn1]
          have h1_mem : i + 1 ∈ openArc i j := by
            simp only [openArc, mem_filter, mem_univ, true_and]
            exact ⟨by omega, by omega⟩
          exact absurd h1_mem hk1
        · have hk_lt : (k - i).val < (j - i).val := (mem_filter.mp hk').2.2
          have hkj : k + 1 = j := by
            have h_not : ¬ (0 < (k + 1 - i).val ∧ (k + 1 - i).val < (j - i).val) := by
              simpa [openArc] using hk1
            have hlt_n : (k - i).val + 1 < n := lt_of_le_of_lt hk_lt (j - i).isLt
            have hn1 : 1 < n := by omega
            have hk1_eq : (k + 1 - i).val = (k - i).val + 1 := by
              have h_eq : k + 1 - i = k - i + 1 := add_sub_right_comm k 1 i
              rw [h_eq, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hlt_n]
            have h_le : (j - i).val ≤ (k + 1 - i).val := by
              by_contra hlt; push Not at hlt; exact h_not ⟨by omega, hlt⟩
            have hsub : k + 1 - i = j - i := Fin.ext (by omega)
            calc k + 1 = (k + 1 - i) + i := (sub_add_cancel (k + 1) i).symm
              _ = (j - i) + i := by rw [hsub]
              _ = j := sub_add_cancel j i
          simp only [Q, flipPocket, hkj, notMem_openArc_right, ↓reduceIte, reflectLine_right, a]
    have h_telescope : ∀ z : Fin n → ℂ,
        ∑ k ∈ insert i (openArc i j), (z (k + 1) - z k) = z j - z i := by
      intro z
      have hn : 0 < n := NeZero.pos n
      let d := (j - i).val
      have hd_pos : 0 < d := by
        obtain ⟨u, hu⟩ := h_ne
        have := (mem_filter.mp hu).2.1
        have := (mem_filter.mp hu).2.2
        omega
      have hd_lt : d < n := (j - i).isLt
      have h_bij : insert i (openArc i j) =
          (Finset.range d).image (fun t : ℕ => i + Fin.ofNat n t) := by
        ext k
        simp only [mem_insert, openArc, mem_filter, mem_univ, true_and, mem_image, mem_range]
        constructor
        · rintro (rfl | ⟨hpos, hlt⟩)
          · exact ⟨0, hd_pos, by simp⟩
          · refine ⟨(k - i).val, hlt, ?_⟩
            have h_eq : Fin.ofNat n (k - i).val = k - i := Fin.ext (Nat.mod_eq_of_lt (k - i).isLt)
            rw [h_eq, add_sub_cancel]
        · rintro ⟨t, ht, rfl⟩
          by_cases ht0 : t = 0
          · subst ht0; left; simp
          · right
            have htn : t < n := lt_trans ht hd_lt
            have hval : (i + Fin.ofNat n t - i).val = t := by
              rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt htn]
            exact ⟨by omega, by omega⟩
      have h_inj : ∀ t₁ ∈ Finset.range d, ∀ t₂ ∈ Finset.range d,
          i + Fin.ofNat n t₁ = i + Fin.ofNat n t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ < n := lt_trans (mem_range.mp ht₁) hd_lt
        have h2 : t₂ < n := lt_trans (mem_range.mp ht₂) hd_lt
        have h_val := congrArg Fin.val (add_left_cancel heq)
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h_val
      have h_succ : ∀ t : ℕ, i + Fin.ofNat n (t + 1) = (i + Fin.ofNat n t) + 1 := by
        intro t
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
        ring_nf
      rw [h_bij, Finset.sum_image h_inj]
      have h_sum_eq : ∑ t ∈ Finset.range d, (z ((i + Fin.ofNat n t) + 1) - z (i + Fin.ofNat n t)) =
          ∑ t ∈ Finset.range d, (z (i + Fin.ofNat n (t + 1)) - z (i + Fin.ofNat n t)) := by
        refine sum_congr rfl fun t _ => ?_; rw [h_succ t]
      rw [h_sum_eq, Finset.sum_range_sub (fun t => z (i + Fin.ofNat n t)) d]
      have hd_eq : Fin.ofNat n d = j - i := Fin.ext (Nat.mod_eq_of_lt hd_lt)
      rw [hd_eq, add_sub_cancel]
      simp
    have h_det_decomp : ∀ z : Fin n → ℂ, ∀ k : Fin n,
        det2 (z k) (z (k + 1)) =
          det2 a (z (k + 1) - z k) + det2 (z k - a) (z (k + 1) - a) := by
      intro z k
      simp [det2]; ring
    have h_sum_diff : (∑ k : Fin n, det2 (Q k) (Q (k + 1))) - ∑ k : Fin n, det2 (P k) (P (k + 1)) =
        -2 * ∑ k ∈ insert i (openArc i j), det2 (P k - a) (P (k + 1) - a) := by
      rw [← Finset.sum_sub_distrib]
      have h_outside : ∀ k ∉ insert i (openArc i j),
          det2 (Q k) (Q (k + 1)) - det2 (P k) (P (k + 1)) = 0 := by
        intro k hk
        have hk0 : k ∉ openArc i j := fun h => hk (mem_insert_of_mem h)
        have hk1 : k + 1 ∉ openArc i j := h_succ_not k hk
        simp [Q, flipPocket, hk0, hk1]
      rw [← Finset.sum_subset (subset_univ (insert i (openArc i j))) (fun k _ hk => h_outside k hk)]
      have h_inside : ∑ k ∈ insert i (openArc i j), (det2 (Q k) (Q (k + 1)) - det2 (P k) (P (k + 1))) =
          (∑ k ∈ insert i (openArc i j), det2 a (Q (k + 1) - Q k) -
            ∑ k ∈ insert i (openArc i j), det2 a (P (k + 1) - P k)) +
          ∑ k ∈ insert i (openArc i j),
            (det2 (Q k - a) (Q (k + 1) - a) - det2 (P k - a) (P (k + 1) - a)) := by
        simp_rw [h_det_decomp Q, h_det_decomp P]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      have h_lin : ∀ z : Fin n → ℂ,
          ∑ k ∈ insert i (openArc i j), det2 a (z (k + 1) - z k) =
            det2 a (∑ k ∈ insert i (openArc i j), (z (k + 1) - z k)) := by
        intro z
        induction insert i (openArc i j) using Finset.induction_on with
        | empty => simp [det2]
        | @insert k s hks ih =>
          rw [sum_insert hks, sum_insert hks, det2_add_right, ih]
      have hQ_i : Q i = P i := by simp [Q, flipPocket, notMem_openArc_left]
      have hQ_j : Q j = P j := by simp [Q, flipPocket, notMem_openArc_right]
      have h_cancel : ∑ k ∈ insert i (openArc i j), det2 a (Q (k + 1) - Q k) -
          ∑ k ∈ insert i (openArc i j), det2 a (P (k + 1) - P k) = 0 := by
        rw [h_lin Q, h_lin P, h_telescope Q, h_telescope P, hQ_i, hQ_j, sub_self]
      have h_neg : ∑ k ∈ insert i (openArc i j),
            (det2 (Q k - a) (Q (k + 1) - a) - det2 (P k - a) (P (k + 1) - a)) =
          -2 * ∑ k ∈ insert i (openArc i j), det2 (P k - a) (P (k + 1) - a) := by
        have h_term : ∀ k ∈ insert i (openArc i j),
            det2 (Q k - a) (Q (k + 1) - a) - det2 (P k - a) (P (k + 1) - a) =
              -2 * det2 (P k - a) (P (k + 1) - a) := by
          intro k hk
          rw [hQ_arc k hk, hQ_succ_arc k hk, reflectLine_det2_area hij]
          ring
        rw [sum_congr rfl h_term, ← Finset.mul_sum]
      rw [h_inside, h_cancel, zero_add, h_neg]
    dsimp [signedArea]
    linarith
  · rw [not_nonempty_iff_eq_empty] at h_ne
    have hQP : flipPocket P i j = P := by
      ext k; simp [flipPocket, h_ne]
    rw [hQP, h_ne, insert_empty_eq, sum_singleton, sub_self]
    simp [det2]

/-- If a pocket `(i, j)` has negative signed pocket area
`∑ k ∈ insert i (openArc i j), det2 (P k - P i) (P (k + 1) - P i) < 0`, then flipping it
strictly increases `signedArea P`. -/
theorem flipPocket_signedArea_strict {n : ℕ} [NeZero n] (P : Fin n → ℂ) {i j : Fin n}
    (hij : P i ≠ P j)
    (hpocket : ∑ k ∈ insert i (openArc i j), det2 (P k - P i) (P (k + 1) - P i) < 0) :
    signedArea P < signedArea (flipPocket P i j) := by
  rw [flipPocket_signedArea_eq P hij]
  linarith

/-- Every pairwise vertex distance is non-decreasing under a pocket flip. -/
theorem flipPocket_dist_mono {n : ℕ} {P : Fin n → ℂ} {i j : Fin n} (hp : IsPocket P i j)
    (a b : Fin n) :
    ‖P a - P b‖ ≤ ‖flipPocket P i j a - flipPocket P i j b‖ := by
  obtain ⟨s, hs, hij, _, hside, _⟩ := hp
  by_cases ha : a ∈ openArc i j <;> by_cases hb : b ∈ openArc i j
  · simp [flipPocket, ha, hb, reflectLine_isometry]
  · simp only [flipPocket, ha, hb, ↓reduceIte]
    exact reflectLine_dist_le hij s hs (P a) (P b) (hside a) (hside b)
  · simp only [flipPocket, ha, hb, ↓reduceIte]
    rw [norm_sub_rev (P a) (P b), norm_sub_rev (P a) (reflectLine (P i) (P j) (P b))]
    exact reflectLine_dist_le hij s hs (P b) (P a) (hside b) (hside a)
  · simp [flipPocket, ha, hb]

/-- If there is at least one vertex outside `openArc i j` strictly on the polygon's side
of `P i P j`, then the sum of all pairwise distances strictly increases under `flipPocket`. -/
theorem flipPocket_dist_sum_strict {n : ℕ} {P : Fin n → ℂ} {i j : Fin n} (hp : IsPocket P i j)
    (hv : ∃ v ∉ openArc i j, ∃ s : ℝ, s ≠ 0 ∧ (∀ k, 0 ≤ s * det2 (P j - P i) (P k - P i)) ∧
      0 < s * det2 (P j - P i) (P v - P i)) :
    ∑ a : Fin n, ∑ b : Fin n, ‖P a - P b‖ <
      ∑ a : Fin n, ∑ b : Fin n, ‖flipPocket P i j a - flipPocket P i j b‖ := by
  have ⟨s, hs, hij, _, hside, u, hu_arc, hu_pos⟩ := hp
  obtain ⟨v, hv_not, s', hs', hside', hv_pos'⟩ := hv
  have hv_pos : 0 < s * det2 (P j - P i) (P v - P i) := by
    have h_same : 0 < s * s' := by
      by_contra hle
      push Not at hle
      have h1 : 0 ≤ s * det2 (P j - P i) (P v - P i) := hside v
      have hmul : (s * det2 (P j - P i) (P v - P i)) * (s' * det2 (P j - P i) (P v - P i)) ≥ 0 :=
        mul_nonneg h1 hv_pos'.le
      have heq : (s * det2 (P j - P i) (P v - P i)) * (s' * det2 (P j - P i) (P v - P i)) =
          (s * s') * (det2 (P j - P i) (P v - P i)) ^ 2 := by ring
      rw [heq] at hmul
      have hdet_ne : det2 (P j - P i) (P v - P i) ≠ 0 := by
        intro h0; simp [h0] at hv_pos'
      have hdet_pos : 0 < (det2 (P j - P i) (P v - P i)) ^ 2 := sq_pos_of_ne_zero hdet_ne
      have hss : 0 ≤ s * s' := nonneg_of_mul_nonneg_left hmul hdet_pos
      have hss_ne : s * s' ≠ 0 := mul_ne_zero hs hs'
      exact absurd (lt_of_le_of_ne hss (Ne.symm hss_ne)) (not_lt_of_ge hle)
    have hmul : 0 < (s * s') * (s' * det2 (P j - P i) (P v - P i)) := mul_pos h_same hv_pos'
    have heq : (s * s') * (s' * det2 (P j - P i) (P v - P i)) =
        s' ^ 2 * (s * det2 (P j - P i) (P v - P i)) := by ring
    rw [heq] at hmul
    exact pos_of_mul_pos_right hmul (sq_pos_of_ne_zero hs').le
  have h_strict : ‖P u - P v‖ < ‖flipPocket P i j u - flipPocket P i j v‖ := by
    simp only [flipPocket, hu_arc, hv_not, ↓reduceIte]
    exact reflectLine_dist_lt hij s hs (P u) (P v) hu_pos hv_pos
  refine sum_lt_sum (fun a _ => sum_le_sum fun b _ => flipPocket_dist_mono hp a b) ?_
  refine ⟨u, mem_univ _, ?_⟩
  refine sum_lt_sum (fun b _ => flipPocket_dist_mono hp u b) ⟨v, mem_univ _, h_strict⟩

/-- For any point `x₀` strictly on the polygon's side of `P i P j`, the sum of distances from
`x₀` strictly increases under `flipPocket`. -/
theorem flipPocket_dist_interior_strict {n : ℕ} {P : Fin n → ℂ} {i j : Fin n}
    (hp : IsPocket P i j) {x₀ : ℂ}
    (hx₀ : ∀ s : ℝ, s ≠ 0 → (∀ k, 0 ≤ s * det2 (P j - P i) (P k - P i)) →
      0 < s * det2 (P j - P i) (x₀ - P i)) :
    ∑ k : Fin n, ‖P k - x₀‖ < ∑ k : Fin n, ‖flipPocket P i j k - x₀‖ := by
  have ⟨s, hs, hij, _, hside, u, hu_arc, hu_pos⟩ := hp
  have hx₀_pos := hx₀ s hs hside
  refine sum_lt_sum (fun k _ => ?_) ⟨u, mem_univ _, ?_⟩
  · by_cases hk : k ∈ openArc i j
    · simp only [flipPocket, hk, ↓reduceIte]
      exact reflectLine_dist_le hij s hs (P k) x₀ (hside k) hx₀_pos.le
    · simp [flipPocket, hk]
  · simp only [flipPocket, hu_arc, ↓reduceIte]
    exact reflectLine_dist_lt hij s hs (P u) x₀ hu_pos hx₀_pos

/-- Boundedness of any polygon `P : Fin n → ℂ` containing `x₀` in its convex hull: every
vertex lies within `perimeter P` of `x₀`. -/
theorem vertex_dist_le_perimeter {n : ℕ} [NeZero n] (P : Fin n → ℂ) {x₀ : ℂ}
    (hx₀ : x₀ ∈ convexHull ℝ (Set.range P)) (k : Fin n) :
    ‖P k - x₀‖ ≤ perimeter P := by
  have hn : 0 < n := NeZero.pos n
  have hball : Set.range P ⊆ Metric.closedBall (P k) (perimeter P) := by
    rintro _ ⟨m, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hwalk : ∀ d : ℕ, ‖P (k + Fin.ofNat n d) - P k‖ ≤
        ∑ t ∈ Finset.range d, ‖P (k + Fin.ofNat n (t + 1)) - P (k + Fin.ofNat n t)‖ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        calc ‖P (k + Fin.ofNat n (d + 1)) - P k‖
            ≤ ‖P (k + Fin.ofNat n (d + 1)) - P (k + Fin.ofNat n d)‖ +
              ‖P (k + Fin.ofNat n d) - P k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖P (k + Fin.ofNat n (d + 1)) - P (k + Fin.ofNat n d)‖ +
              ∑ t ∈ Finset.range d, ‖P (k + Fin.ofNat n (t + 1)) - P (k + Fin.ofNat n t)‖ :=
              add_le_add_right ih _
          _ = ∑ t ∈ Finset.range (d + 1),
              ‖P (k + Fin.ofNat n (t + 1)) - P (k + Fin.ofNat n t)‖ := by
              rw [Finset.sum_range_succ, add_comm]
    let d := (m - k).val
    have hd_lt : d < n := (m - k).isLt
    have hm_eq : k + Fin.ofNat n d = m := by
      have hd_eq : Fin.ofNat n d = m - k := Fin.ext (Nat.mod_eq_of_lt hd_lt)
      rw [hd_eq, add_sub_cancel]
    have hsum_le : (∑ t ∈ Finset.range d,
        ‖P (k + Fin.ofNat n (t + 1)) - P (k + Fin.ofNat n t)‖) ≤ perimeter P := by
      dsimp [perimeter]
      have h_inj : ∀ t₁ ∈ Finset.range d, ∀ t₂ ∈ Finset.range d,
          k + Fin.ofNat n t₁ = k + Fin.ofNat n t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ < n := lt_trans (mem_range.mp ht₁) hd_lt
        have h2 : t₂ < n := lt_trans (mem_range.mp ht₂) hd_lt
        have h_val := congrArg Fin.val (add_left_cancel heq)
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h_val
      have h_succ : ∀ t : ℕ, k + Fin.ofNat n (t + 1) = (k + Fin.ofNat n t) + 1 := by
        intro t
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
        ring_nf
      have h_eq1 : (∑ t ∈ Finset.range d,
          ‖P (k + Fin.ofNat n (t + 1)) - P (k + Fin.ofNat n t)‖) =
          ∑ q ∈ (Finset.range d).image (fun t : ℕ => k + Fin.ofNat n t), ‖P (q + 1) - P q‖ := by
        rw [Finset.sum_image h_inj]
        refine sum_congr rfl fun t _ => ?_
        rw [h_succ t]
      change (∑ t ∈ Finset.range d,
          ‖P (k + Fin.ofNat n (t + 1)) - P (k + Fin.ofNat n t)‖) ≤ ∑ q : Fin n, ‖P (q + 1) - P q‖
      rw [h_eq1]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)
    calc ‖P k - P m‖ = ‖P m - P k‖ := norm_sub_rev _ _
      _ ≤ _ := by rw [← hm_eq]; exact (hwalk d).trans hsum_le
  have hconv : convexHull ℝ (Set.range P) ⊆ Metric.closedBall (P k) (perimeter P) :=
    convexHull_min hball (convex_closedBall (P k) (perimeter P))
  have hx := hconv hx₀
  rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx

/-- **Erdős-Nagy theorem (uniform step bound)**: if a sequence of pocket flips `P 0, P 1, ...`
strictly increases a bounded potential `Φ` (such as `signedArea` or `∑ a b, ‖P a - P b‖`) by
at least `δ > 0` at every non-convex step, then it reaches a convex polygon in finitely many
steps. -/
theorem erdos_nagy_of_step_bound {n : ℕ} [NeZero n] (P : ℕ → Fin n → ℂ) (Φ : (Fin n → ℂ) → ℝ)
    (M δ : ℝ) (hδ : 0 < δ) (hM : ∀ t, Φ (P t) ≤ M)
    (hstep : ∀ t, ¬ IsConvexPolygon (P t) → Φ (P t) + δ ≤ Φ (P (t + 1))) :
    ∃ t : ℕ, IsConvexPolygon (P t) := by
  by_contra h_all
  push Not at h_all
  have hind : ∀ t : ℕ, Φ (P 0) + (t : ℝ) * δ ≤ Φ (P t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have ht := hstep t (h_all t)
      push_cast
      linarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((M - Φ (P 0)) / δ)
  have h1 := hind t
  have h2 := hM t
  have h3 : M - Φ (P 0) < (t : ℝ) * δ := (div_lt_iff₀ hδ).mp ht
  linarith

/-- **Compactness / Bolzano-Weierstrass for pocket-flip sequences**: if `P : ℕ → Fin n → ℂ`
preserves perimeter (`∀ t, perimeter (P t) = perimeter (P 0)`) and every `P t` contains a
fixed point `x₀` in its convex hull, then `P` stays in a compact ball and admits a
convergent subsequence. -/
theorem erdos_nagy_compactness {n : ℕ} [NeZero n] (P : ℕ → Fin n → ℂ) (x₀ : ℂ)
    (hper : ∀ t, perimeter (P t) = perimeter (P 0))
    (hx₀ : ∀ t, x₀ ∈ convexHull ℝ (Set.range (P t))) :
    ∃ (P_lim : Fin n → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (P ∘ φ) Filter.atTop (nhds P_lim) := by
  let K : Set (Fin n → ℂ) := { Q | ∀ k : Fin n, Q k ∈ Metric.closedBall x₀ (perimeter (P 0)) }
  have hK_eq : K = Set.pi Set.univ (fun _ : Fin n => Metric.closedBall x₀ (perimeter (P 0))) := by
    ext Q; simp [K]
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact isCompact_univ_pi fun _ => isCompact_closedBall x₀ (perimeter (P 0))
  have hP_mem : ∀ t, P t ∈ K := by
    intro t k
    rw [Metric.mem_closedBall, dist_eq_norm, ← hper t]
    exact vertex_dist_le_perimeter (P t) (hx₀ t) k
  obtain ⟨P_lim, _, φ, hφ, htend⟩ := hK_compact.tendsto_subseq hP_mem
  exact ⟨P_lim, φ, hφ, htend⟩

/-- **Erdős-Nagy termination (finite state space)**: if a sequence of pocket flips
`P (t + 1) = flipPocket (P t) (i t) (j t)` takes values in a finite set of polygons and each
non-convex step strictly increases a real-valued potential `Φ` (such as `signedArea` or
`∑ a b, ‖P a - P b‖`), then `P` reaches a convex polygon in finitely many steps. -/
theorem erdos_nagy_of_finite_states {n : ℕ} [NeZero n] (P : ℕ → Fin n → ℂ)
    (Φ : (Fin n → ℂ) → ℝ) (hfin : (Set.range P).Finite)
    (hstep : ∀ t, ¬ IsConvexPolygon (P t) → Φ (P t) < Φ (P (t + 1))) :
    ∃ t : ℕ, IsConvexPolygon (P t) := by
  by_contra h_all
  push Not at h_all
  have hmono : StrictMono (fun t => Φ (P t)) :=
    strictMono_nat_of_lt_succ fun t => hstep t (h_all t)
  have hinj : Function.Injective P := by
    intro t₁ t₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ne_of_lt (hmono hlt) (congrArg Φ heq)
    · exact ne_of_gt (hmono hlt) (congrArg Φ heq)
  exact Set.infinite_range_of_injective hinj hfin

private lemma det2_nonneg_of_cos_ge {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (him1 : 0 ≤ w₁.im) (him2 : 0 ≤ w₂.im)
    (hneg1 : w₁.im = 0 → w₁.re < 0) (hneg2 : w₂.im = 0 → w₂.re < 0)
    (hcos : w₂.re / ‖w₂‖ ≤ w₁.re / ‖w₁‖) :
    0 ≤ det2 w₁ w₂ := by
  by_cases h1 : w₁.im = 0
  · have hre1 : w₁.re < 0 := hneg1 h1
    have hnorm1 : ‖w₁‖ = -w₁.re := by
      have hsq : ‖w₁‖ ^ 2 = (-w₁.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1]; ring
      nlinarith [norm_nonneg w₁]
    have hcos1 : w₁.re / ‖w₁‖ = -1 := by
      rw [hnorm1, div_neg, div_self (ne_of_lt (by linarith))]
    have hcos2 : -1 ≤ w₂.re / ‖w₂‖ := by
      have hnorm2 : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
      rw [le_div_iff₀ hnorm2, neg_one_mul]
      linarith [neg_le_abs w₂.re, Complex.abs_re_le_norm w₂]
    have h_eq : w₂.re / ‖w₂‖ = -1 := le_antisymm (hcos.trans hcos1.le) hcos2
    have hnorm2 : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
    have hre2 : w₂.re = -‖w₂‖ := by
      rw [div_eq_iff (ne_of_gt hnorm2)] at h_eq; linarith
    have him2_eq : w₂.im = 0 := by
      have hsq : ‖w₂‖ ^ 2 = w₂.re ^ 2 + w₂.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hre2, neg_sq] at hsq
      have : w₂.im ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    simp [det2, h1, him2_eq]
  · have him1_pos : 0 < w₁.im := lt_of_le_of_ne him1 (Ne.symm h1)
    by_cases h2 : w₂.im = 0
    · have hre2 : w₂.re < 0 := hneg2 h2
      simp only [det2, h2, mul_zero, zero_sub]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos him1_pos.le hre2.le)
    · have him2_pos : 0 < w₂.im := lt_of_le_of_ne him2 (Ne.symm h2)
      have hnorm1 : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
      have hnorm2 : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
      let t₁ := w₁.re / w₁.im
      let t₂ := w₂.re / w₂.im
      have ht_le : t₂ ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        have ht12 : t₁ < t₂ := hlt
        have hsq1 : ‖w₁‖ ^ 2 = w₁.im ^ 2 * (1 + t₁ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [t₁]; field_simp; ring
        have hsq2 : ‖w₂‖ ^ 2 = w₂.im ^ 2 * (1 + t₂ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp [t₂]; field_simp; ring
        have hc1 : w₁.re / ‖w₁‖ = t₁ * (w₁.im / ‖w₁‖) := by dsimp [t₁]; field_simp
        have hc2 : w₂.re / ‖w₂‖ = t₂ * (w₂.im / ‖w₂‖) := by dsimp [t₂]; field_simp
        have h_sq_diff : (w₂.re / ‖w₂‖) ^ 2 - (w₁.re / ‖w₁‖) ^ 2 =
            (t₂ ^ 2 - t₁ ^ 2) / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
          have h1' : (w₁.re / ‖w₁‖) ^ 2 = t₁ ^ 2 / (1 + t₁ ^ 2) := by
            rw [div_pow, hsq1]; dsimp [t₁]; field_simp
          have h2' : (w₂.re / ‖w₂‖) ^ 2 = t₂ ^ 2 / (1 + t₂ ^ 2) := by
            rw [div_pow, hsq2]; dsimp [t₂]; field_simp
          rw [h1', h2']; field_simp; ring
        have h_signs : (t₂ ≤ 0 ∧ t₁ < 0) ∨ (0 ≤ t₁ ∧ 0 < t₂) ∨ (t₁ < 0 ∧ 0 ≤ t₂) := by
          rcases le_or_gt 0 t₁ with h | h <;> rcases le_or_gt 0 t₂ with h' | h'
          · exact Or.inr (Or.inl ⟨h, by linarith⟩)
          · exfalso; linarith
          · exact Or.inr (Or.inr ⟨h, h'⟩)
          · exact Or.inl ⟨by linarith, h⟩
        rcases h_signs with ⟨ht2_le, ht1_lt⟩ | ⟨ht1_ge, ht2_pos⟩ | ⟨ht1_lt, ht2_ge⟩
        · have h_lt_sq : t₂ ^ 2 < t₁ ^ 2 := by nlinarith
          have h_neg : (w₂.re / ‖w₂‖) ^ 2 < (w₁.re / ‖w₁‖) ^ 2 := by
            have hden : 0 < (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by positivity
            have : (w₂.re / ‖w₂‖) ^ 2 - (w₁.re / ‖w₁‖) ^ 2 < 0 := by
              rw [h_sq_diff]; exact div_neg_of_neg_of_pos (by linarith) hden
            linarith
          have hw1_neg : w₁.re / ‖w₁‖ < 0 := by
            rw [hc1]; exact mul_neg_of_neg_of_pos ht1_lt (div_pos him1_pos hnorm1)
          have hw2_le : w₂.re / ‖w₂‖ ≤ 0 := by
            rw [hc2]; exact mul_nonpos_of_nonpos_of_nonneg ht2_le (div_pos him2_pos hnorm2).le
          nlinarith
        · have h_lt_sq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
          have h_pos : (w₁.re / ‖w₁‖) ^ 2 < (w₂.re / ‖w₂‖) ^ 2 := by
            have hden : 0 < (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by positivity
            have : 0 < (w₂.re / ‖w₂‖) ^ 2 - (w₁.re / ‖w₁‖) ^ 2 := by
              rw [h_sq_diff]; exact div_pos (by linarith) hden
            linarith
          have hw1_ge : 0 ≤ w₁.re / ‖w₁‖ := by
            rw [hc1]; exact mul_nonneg ht1_ge (div_pos him1_pos hnorm1).le
          have hw2_pos : 0 < w₂.re / ‖w₂‖ := by
            rw [hc2]; exact mul_pos ht2_pos (div_pos him2_pos hnorm2)
          nlinarith
        · have hw1_neg : w₁.re / ‖w₁‖ < 0 := by
            rw [hc1]; exact mul_neg_of_neg_of_pos ht1_lt (div_pos him1_pos hnorm1)
          have hw2_ge : 0 ≤ w₂.re / ‖w₂‖ := by
            rw [hc2]; exact mul_nonneg ht2_ge (div_pos him2_pos hnorm2).le
          linarith
      have h_det : det2 w₁ w₂ = w₁.im * w₂.im * (t₁ - t₂) := by
        dsimp [det2, t₁, t₂]; field_simp
      rw [h_det]
      exact mul_nonneg (mul_nonneg him1_pos.le him2_pos.le) (sub_nonneg.mpr ht_le)

private lemma giftWrap_step {n : ℕ} (P : Fin n → ℂ) (hn : 2 ≤ n) (h_inj : Function.Injective P)
    (a : Fin n) (d : ℂ) (hd : d ≠ 0)
    (h_half : ∀ m ≠ a, 0 ≤ det2 d (P m - P a) ∧
      (det2 d (P m - P a) = 0 → (star d * (P m - P a)).re < 0)) :
    ∃ b ≠ a, ∀ m : Fin n, 0 ≤ det2 (P b - P a) (P m - P a) := by
  let S := Finset.univ.filter (· ≠ a)
  have hS : S.Nonempty := by
    by_cases ha0 : a = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, mem_filter.mpr ⟨mem_univ _, fun h => by simp [ha0, Fin.ext_iff] at h⟩⟩
    · exact ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, Ne.symm ha0⟩⟩
  let key : Fin n → ℝ := fun m => ((P m - P a) / d).re / ‖(P m - P a) / d‖
  obtain ⟨b, hbS, hb_max⟩ := Finset.exists_max_image S key hS
  have hba : b ≠ a := (mem_filter.mp hbS).2
  refine ⟨b, hba, fun m => ?_⟩
  by_cases hma : m = a
  · subst hma; simp [det2]
  · have hmS : m ∈ S := mem_filter.mpr ⟨mem_univ _, hma⟩
    have h_div_det : ∀ z w : ℂ, det2 (z / d) (w / d) = det2 z w / ‖d‖ ^ 2 := by
      intro z w
      rw [det2_eq_im_star_mul, det2_eq_im_star_mul]
      have h_eq : star (z / d) * (w / d) = (star z * w) / ((‖d‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.star_def, map_div₀]
        rw [div_mul_div_comm, mul_comm (starRingEnd ℂ d) d, Complex.mul_conj']
        push_cast; rfl
      rw [h_eq, Complex.div_ofReal_im]
    have h_im_eq : ∀ u, ((P u - P a) / d).im = det2 d (P u - P a) / ‖d‖ ^ 2 := by
      intro u
      rw [← Complex.normSq_eq_norm_sq, det2, Complex.div_im]
      ring
    have h_re_eq : ∀ u, ((P u - P a) / d).re = (star d * (P u - P a)).re / ‖d‖ ^ 2 := by
      intro u
      simp only [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
    have hw_ne : ∀ u ≠ a, (P u - P a) / d ≠ 0 := fun u hu =>
      div_ne_zero (sub_ne_zero.mpr (fun h => hu (h_inj h))) hd
    have hdet_div : 0 ≤ det2 ((P b - P a) / d) ((P m - P a) / d) := by
      refine det2_nonneg_of_cos_ge (hw_ne b hba) (hw_ne m hma) ?_ ?_ ?_ ?_ (hb_max m hmS)
      · rw [h_im_eq]; exact div_nonneg (h_half b hba).1 hd_pos.le
      · rw [h_im_eq]; exact div_nonneg (h_half m hma).1 hd_pos.le
      · intro h0; rw [h_im_eq, div_eq_zero_iff] at h0
        have h0' : det2 d (P b - P a) = 0 := h0.resolve_right hd_pos.ne'
        rw [h_re_eq]; exact div_neg_of_neg_of_pos ((h_half b hba).2 h0') hd_pos
      · intro h0; rw [h_im_eq, div_eq_zero_iff] at h0
        have h0' : det2 d (P m - P a) = 0 := h0.resolve_right hd_pos.ne'
        rw [h_re_eq]; exact div_neg_of_neg_of_pos ((h_half m hma).2 h0') hd_pos
    rw [h_div_det] at hdet_div
    exact nonneg_of_mul_nonneg_left (by simpa [div_eq_mul_inv] using hdet_div)
      (inv_pos.mpr hd_pos)

/-- **Existence of a pocket**: every non-convex polygon `P : Fin n → ℂ` (`3 ≤ n`) in general
position (no three collinear vertices) admits a pocket `(i, j)` (`IsPocket P i j`). -/
theorem exists_pocket_of_not_convex {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : Fin n → ℂ)
    (h_nc : ¬ IsConvexPolygon P)
    (h_gp : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → det2 (P j - P i) (P k - P i) ≠ 0) :
    ∃ i j : Fin n, IsPocket P i j := by
  have h_inj : Function.Injective P := by
    intro i j hij
    by_contra hne
    have hk : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      let S := (Finset.univ : Finset (Fin n)).filter (fun k => k ≠ i ∧ k ≠ j)
      have hcard : 1 ≤ S.card := by
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ S ∪ {i, j} := by
          intro k _; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [S, hki, hkj]
        have := Finset.card_le_card hsub
        have hu : (S ∪ {i, j}).card ≤ S.card + ({i, j} : Finset (Fin n)).card :=
          Finset.card_union_le _ _
        have h2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨k, (mem_filter.mp hk).2⟩
    obtain ⟨k, hki, hkj⟩ := hk
    have h0 := h_gp i j k hne hkj.symm hki.symm
    rw [hij, sub_self, det2] at h0
    simp at h0
  -- Find `i₀` maximizing `(P i).re`, and among those maximizing `(P i).im`.
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => (P i).re)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let S_re := Finset.univ.filter (fun i => (P i).re = (P i₀).re)
  obtain ⟨i₁, hi₁_mem, hi₁_max⟩ := Finset.exists_max_image S_re (fun i => (P i).im)
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hi₁_re : (P i₁).re = (P i₀).re := (mem_filter.mp hi₁_mem).2
  have h_first : ∀ m ≠ i₁, 0 ≤ det2 Complex.I (P m - P i₁) ∧
      (det2 Complex.I (P m - P i₁) = 0 → (star Complex.I * (P m - P i₁)).re < 0) := by
    intro m hm
    have hm_le : (P m).re ≤ (P i₁).re := by rw [hi₁_re]; exact hi₀_max m (mem_univ _)
    have hdet : det2 Complex.I (P m - P i₁) = (P i₁).re - (P m).re := by
      simp [det2]
    have hre : (star Complex.I * (P m - P i₁)).re = (P m).im - (P i₁).im := by
      simp
    refine ⟨by rw [hdet]; linarith, fun h0 => ?_⟩
    rw [hdet] at h0
    have hm_re : (P m).re = (P i₀).re := by linarith
    have hm_S : m ∈ S_re := mem_filter.mpr ⟨mem_univ _, hm_re⟩
    have hm_im : (P m).im ≤ (P i₁).im := hi₁_max m hm_S
    have hne_im : (P m).im ≠ (P i₁).im := by
      intro him_eq
      apply hm (h_inj (Complex.ext (by linarith) him_eq))
    rw [hre]
    exact sub_neg.mpr (lt_of_le_of_ne hm_im hne_im)
  have h_next : ∀ a b : Fin n, a ≠ b → (∀ m : Fin n, 0 ≤ det2 (P b - P a) (P m - P a)) →
      ∃ c ≠ b, ∀ m : Fin n, 0 ≤ det2 (P c - P b) (P m - P b) := by
    intro a b hab hside
    refine giftWrap_step P (by omega) h_inj b (P b - P a) (sub_ne_zero.mpr (fun h => hab (h_inj h).symm))
      fun m hm => ?_
    have hdet : det2 (P b - P a) (P m - P b) = det2 (P b - P a) (P m - P a) := by
      simp [det2]; ring
    refine ⟨by rw [hdet]; exact hside m, fun h0 => ?_⟩
    rw [hdet] at h0
    have hma : m = a := by
      by_contra hma_ne
      exact h_gp a b m hab hm.symm (Ne.symm hma_ne) h0
    rw [hma]
    have h_neg : star (P b - P a) * (P a - P b) = -(((‖P b - P a‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [Complex.star_def, show P a - P b = -(P b - P a) by ring, mul_neg,
        Complex.conj_mul']
      push_cast; rfl
    rw [h_neg, Complex.neg_re, Complex.ofReal_re]
    have hba : P b - P a ≠ 0 := sub_ne_zero.mpr (fun h => hab (h_inj h).symm)
    exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hba))
  -- Build a hull chain starting at `i₁`:
  obtain ⟨i₂, hi₂_ne, hi₂_side⟩ := giftWrap_step P (by omega) h_inj i₁ Complex.I
    Complex.I_ne_zero h_first
  -- Suppose no pair `(a, b)` with `a ≠ b` and `∀ m, 0 ≤ det2 (P b - P a) (P m - P a)` has `b ≠ a + 1`.
  by_cases h_exists : ∃ a b : Fin n, a ≠ b ∧ b ≠ a + 1 ∧
      (∀ m : Fin n, 0 ≤ det2 (P b - P a) (P m - P a))
  · obtain ⟨a, b, hab, hba1, hside⟩ := h_exists
    have h_arc : (openArc a b).Nonempty := by
      refine ⟨a + 1, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · have h_eq : a + 1 - a = 1 := add_sub_cancel_left a 1
        rw [h_eq, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        omega
      · have h_eq : a + 1 - a = 1 := add_sub_cancel_left a 1
        rw [h_eq, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hba_pos : 0 < (b - a).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hab.symm)
        have hba_ne1 : (b - a).val ≠ 1 := by
          intro h1
          apply hba1
          have hsub : b - a = 1 := Fin.ext (by
            rw [h1, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
          rw [← hsub, add_sub_cancel]
        omega
    obtain ⟨u, hu⟩ := h_arc
    have hua : u ≠ a := fun h => notMem_openArc_left a b (h ▸ hu)
    have hub : u ≠ b := fun h => notMem_openArc_right a b (h ▸ hu)
    have hdet_ne : det2 (P b - P a) (P u - P a) ≠ 0 := h_gp a b u hab hub.symm hua.symm
    have hdet_pos : 0 < 1 * det2 (P b - P a) (P u - P a) := by
      rw [one_mul]
      exact lt_of_le_of_ne (hside u) (Ne.symm hdet_ne)
    refine ⟨a, b, 1, one_ne_zero, fun h => hab (h_inj h), ⟨u, hu⟩, fun m => ?_, u, hu, hdet_pos⟩
    rw [one_mul]; exact hside m
  · push Not at h_exists
    exfalso
    apply h_nc
    refine ⟨1, one_ne_zero, fun k m => ?_⟩
    rw [one_mul]
    -- Show by induction on `t` that `(i₁ + t, i₁ + t + 1)` is a hull edge!
    have h_chain : ∀ t : ℕ, ∃ b : Fin n, (i₁ + Fin.ofNat n t) ≠ b ∧
        ∀ m : Fin n, 0 ≤ det2 (P b - P (i₁ + Fin.ofNat n t)) (P m - P (i₁ + Fin.ofNat n t)) := by
      intro t
      induction t with
      | zero =>
        simp only [Fin.ofNat_zero, add_zero]
        exact ⟨i₂, hi₂_ne.symm, hi₂_side⟩
      | succ t ih =>
        obtain ⟨b, hne, hside⟩ := ih
        have hb_eq : b = (i₁ + Fin.ofNat n t) + 1 := by
          by_contra hne1
          obtain ⟨m', hm'⟩ := h_exists (i₁ + Fin.ofNat n t) b hne hne1
          linarith [hside m']
        rw [hb_eq] at hne hside
        obtain ⟨c, hcb, hc_side⟩ := h_next (i₁ + Fin.ofNat n t) ((i₁ + Fin.ofNat n t) + 1) hne hside
        have h_succ : i₁ + Fin.ofNat n (t + 1) = (i₁ + Fin.ofNat n t) + 1 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
          ring_nf
        rw [h_succ]
        exact ⟨c, hcb.symm, hc_side⟩
    let d := (k - i₁).val
    have hd_lt : d < n := (k - i₁).isLt
    have hk_eq : i₁ + Fin.ofNat n d = k := by
      have hd_eq : Fin.ofNat n d = k - i₁ := Fin.ext (Nat.mod_eq_of_lt hd_lt)
      rw [hd_eq, add_sub_cancel]
    obtain ⟨b, hne, hside⟩ := h_chain d
    have hb_eq : b = (i₁ + Fin.ofNat n d) + 1 := by
      by_contra hne1
      obtain ⟨m', hm'⟩ := h_exists (i₁ + Fin.ofNat n d) b hne hne1
      linarith [hside m']
    rw [hk_eq] at hb_eq hside
    rw [hb_eq] at hside
    exact hside m

end

end ErdosNagy
