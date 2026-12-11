module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viviani's theorem

This file proves Viviani's theorem (`Q852183` in the Xerj Math observatory / Mathlib 1000+ list)
and its `n`-dimensional regular simplex generalization in any real inner product space:

* `Viviani.regularSimplex_sum_infDist`: For a regular `n`-simplex `v : Fin (n + 1) → E` (`1 ≤ n`)
  of side length `s > 0` in a real inner product space `E`, and any point
  `P ∈ convexHull ℝ (Set.range v)`, the sum of the distances from `P` to the `n + 1` opposite
  facet affine spans equals the altitude `s * Real.sqrt ((n + 1 : ℝ) / (2 * n))`.
* `Viviani.viviani`: For an equilateral triangle `A, B, C` of side length `s > 0` in any real
  inner product space `E` and any `P ∈ convexHull ℝ ({A, B, C} : Set E)`,
  `Metric.infDist P (affineSpan ℝ ({B, C} : Set E) : Set E) +`
  `Metric.infDist P (affineSpan ℝ ({C, A} : Set E) : Set E) +`
  `Metric.infDist P (affineSpan ℝ ({A, B} : Set E) : Set E) = s * Real.sqrt 3 / 2`.
* `Viviani.viviani_eq_altitude`: The same sum equals the altitude
  `Metric.infDist A (affineSpan ℝ ({B, C} : Set E) : Set E)`.
-/

open Finset

namespace Viviani

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization identity for pairwise equidistant points: if `dist (v i) (v j) = s` for `i ≠ j`,
then for `j ≠ i` and `k ≠ i`, `⟪v i - v j, v i - v k⟫ = s^2` if `j = k` and `s^2 / 2` if `j ≠ k`. -/
private lemma inner_sub_sub_of_regular {n : ℕ} {v : Fin (n + 1) → E} {s : ℝ}
    (hreg : ∀ i j : Fin (n + 1), i ≠ j → dist (v i) (v j) = s)
    {i j k : Fin (n + 1)} (hji : j ≠ i) (hki : k ≠ i) :
    inner ℝ (v i - v j) (v i - v k) = if j = k then s ^ 2 else s ^ 2 / 2 := by
  have hnorm : ∀ a b : Fin (n + 1), a ≠ b → ‖v a - v b‖ ^ 2 = s ^ 2 := by
    intro a b hab
    rw [← dist_eq_norm, hreg a b hab]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, hnorm i j hji.symm]
  · simp only [hjk, ↓reduceIte]
    have hdiff : (v i - v j) - (v i - v k) = v k - v j := by abel
    have hsq := norm_sub_sq_real (v i - v j) (v i - v k)
    rw [hdiff, hnorm k j (Ne.symm hjk), hnorm i j hji.symm, hnorm i k hki.symm] at hsq
    linarith

/-- For a regular `n`-simplex `v : Fin (n + 1) → E` (`1 ≤ n`) of side length `s > 0`, let `m_i`
be the centroid of the opposite facet `{v j | j ≠ i}`. Then `v i - m_i` is orthogonal to every
difference `v j - v k` (`j, k ≠ i`). -/
private lemma inner_altitude_sub_eq_zero {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → E} {s : ℝ}
    (hreg : ∀ i j : Fin (n + 1), i ≠ j → dist (v i) (v j) = s)
    (i j k : Fin (n + 1)) (hji : j ≠ i) (hki : k ≠ i) :
    inner ℝ (v i - ((n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, v l)) (v j - v k) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.univ.erase i : Finset (Fin (n + 1))).card : ℝ) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp
  have hrew : v i - (n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, v l =
      (n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, (v i - v l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_sub,
      smul_smul, inv_mul_cancel₀ hn0, one_smul]
  rw [hrew, inner_smul_left, show v j - v k = (v i - v k) - (v i - v j) by abel,
    sum_inner]
  have hsum : ∑ l ∈ Finset.univ.erase i, inner ℝ (v i - v l) ((v i - v k) - (v i - v j)) = 0 := by
    have hterm : ∀ l ∈ Finset.univ.erase i,
        inner ℝ (v i - v l) ((v i - v k) - (v i - v j)) =
          (if l = k then s ^ 2 else s ^ 2 / 2) - (if l = j then s ^ 2 else s ^ 2 / 2) := by
      intro l hl
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      rw [inner_sub_right, inner_sub_sub_of_regular hreg hli hki,
        inner_sub_sub_of_regular hreg hli hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hsum_eq : ∀ a ∈ Finset.univ.erase i,
        ∑ l ∈ Finset.univ.erase i, (if l = a then s ^ 2 else s ^ 2 / 2) =
          s ^ 2 + ((n : ℝ) - 1) * (s ^ 2 / 2) := by
      intro a ha
      rw [← Finset.add_sum_erase _ _ ha]
      simp only [↓reduceIte]
      have hrest : ∑ l ∈ (Finset.univ.erase i).erase a, (if l = a then s ^ 2 else s ^ 2 / 2) =
          ∑ _l ∈ (Finset.univ.erase i).erase a, (s ^ 2 / 2) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        simp [(Finset.mem_erase.mp hl).1]
      rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [Nat.add_sub_cancel, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hsum_eq k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩),
      hsum_eq j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), sub_self]
  rw [hsum, mul_zero]

/-- Squared altitude of a regular `n`-simplex of side length `s`:
`‖v i - m_i‖ ^ 2 = ((n + 1 : ℝ) / (2 * n)) * s ^ 2`. -/
private lemma norm_sq_altitude_of_regular {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → E} {s : ℝ}
    (hreg : ∀ i j : Fin (n + 1), i ≠ j → dist (v i) (v j) = s) (i : Fin (n + 1)) :
    ‖v i - ((n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, v l)‖ ^ 2 =
      ((n + 1 : ℝ) / (2 * n)) * s ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.univ.erase i : Finset (Fin (n + 1))).card : ℝ) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp
  have hrew : v i - (n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, v l =
      (n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, (v i - v l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_sub,
      smul_smul, inv_mul_cancel₀ hn0, one_smul]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n),
    mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
  have hdouble : ∑ l ∈ Finset.univ.erase i,
      inner ℝ (v i - v l) (∑ r ∈ Finset.univ.erase i, (v i - v r)) =
      (n : ℝ) * (s ^ 2 + ((n : ℝ) - 1) * (s ^ 2 / 2)) := by
    have hinner : ∀ l ∈ Finset.univ.erase i,
        inner ℝ (v i - v l) (∑ r ∈ Finset.univ.erase i, (v i - v r)) =
          s ^ 2 + ((n : ℝ) - 1) * (s ^ 2 / 2) := by
      intro l hl
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      rw [inner_sum]
      have hterm : ∀ r ∈ Finset.univ.erase i,
          inner ℝ (v i - v l) (v i - v r) = if l = r then s ^ 2 else s ^ 2 / 2 :=
        fun r hr => inner_sub_sub_of_regular hreg hli (Finset.mem_erase.mp hr).1
      rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hl]
      simp only [↓reduceIte]
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase l, (if l = r then s ^ 2 else s ^ 2 / 2) =
          ∑ _r ∈ (Finset.univ.erase i).erase l, (s ^ 2 / 2) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp [Ne.symm (Finset.mem_erase.mp hr).1]
      rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hl,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [Nat.add_sub_cancel, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hdouble]
  field_simp [hn0]
  ring

/-- Distance from a convex combination `P = ∑ j, w j • v j` to the `i`-th opposite facet equals
`w i` times the altitude. -/
private lemma infDist_facet_eq_weight_mul_altitude {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (n + 1) → E} {s : ℝ} (hs : 0 ≤ s)
    (hreg : ∀ i j : Fin (n + 1), i ≠ j → dist (v i) (v j) = s)
    {w : Fin (n + 1) → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (i : Fin (n + 1)) :
    Metric.infDist (∑ j, w j • v j) (affineSpan ℝ (v '' {j : Fin (n + 1) | j ≠ i}) : Set E) =
      w i * (s * Real.sqrt ((n + 1 : ℝ) / (2 * n))) := by
  set F : AffineSubspace ℝ E := affineSpan ℝ (v '' {j : Fin (n + 1) | j ≠ i})
  set P : E := ∑ j, w j • v j
  set m : E := (n : ℝ)⁻¹ • ∑ l ∈ Finset.univ.erase i, v l
  set Q : E := w i • m + ∑ j ∈ Finset.univ.erase i, w j • v j
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.univ.erase i : Finset (Fin (n + 1))).card : ℝ) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp
  -- `Q` lies in the facet `F` as an affine combination of `{v j | j ≠ i}`.
  have hQ_mem : Q ∈ (F : Set E) := by
    let ι := {j : Fin (n + 1) // j ≠ i}
    let v' : ι → E := fun j => v j.1
    let u : ι → ℝ := fun j => w j.1 + w i * (n : ℝ)⁻¹
    have hsum_eq : ∀ f : Fin (n + 1) → ℝ, ∑ j : ι, f j.1 = ∑ j ∈ Finset.univ.erase i, f j := by
      intro f
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hsum_vec : ∀ f : Fin (n + 1) → E, ∑ j : ι, f j.1 = ∑ j ∈ Finset.univ.erase i, f j := by
      intro f
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hu_sum : ∑ j : ι, u j = 1 := by
      rw [hsum_eq (fun j => w j + w i * (n : ℝ)⁻¹), Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, hcard, mul_comm (w i), ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
        add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i), hw1]
    have hQ_eq : Q = Finset.univ.affineCombination ℝ v' u := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum,
        hsum_vec (fun j => (w j + w i * (n : ℝ)⁻¹) • v j)]
      simp only [Q, m, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
      rw [add_comm]
    have hrange_v' : Set.range v' = v '' {j : Fin (n + 1) | j ≠ i} := by
      ext x
      simp [v', ι]
    rw [hQ_eq]
    have hmem := affineCombination_mem_affineSpan hu_sum v'
    simpa [F, hrange_v'] using hmem
  -- `P - Q = w i • (v i - m)`.
  have hPQ : P - Q = w i • (v i - m) := by
    have hP : P = w i • v i + ∑ j ∈ Finset.univ.erase i, w j • v j := by
      simp only [P]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hP]
    simp only [Q, smul_sub]
    abel
  -- `v i - m` is orthogonal to the direction of `F`.
  have horth : ∀ x ∈ (F : Set E), inner ℝ (P - Q) (Q - x) = 0 := by
    intro x hx
    have hQx_dir : Q - x ∈ F.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hQ_mem hx
    rw [hPQ, inner_smul_left]
    suffices h0 : inner ℝ (v i - m) (Q - x) = 0 by rw [h0, mul_zero]
    have hdir : F.direction = vectorSpan ℝ (v '' {j : Fin (n + 1) | j ≠ i}) :=
      direction_affineSpan ℝ _
    rw [hdir, vectorSpan_def] at hQx_dir
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQx_dir
    · rintro y ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      exact inner_altitude_sub_eq_zero hn hreg i j k hj hk
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [inner_add_right, hx₁, hx₂, add_zero]
    · intro r x₁ _ hx₁
      rw [inner_smul_right, hx₁, mul_zero]
  -- Compute `dist P Q = w i * (s * √((n+1)/(2n)))`.
  have hnorm_alt : ‖v i - m‖ = s * Real.sqrt ((n + 1 : ℝ) / (2 * n)) := by
    have hsq := norm_sq_altitude_of_regular hn hreg i
    have hnn : 0 ≤ s * Real.sqrt ((n + 1 : ℝ) / (2 * n)) := by positivity
    rw [← Real.sqrt_sq (norm_nonneg (v i - m)), hsq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs, mul_comm]
  have hdistPQ : dist P Q = w i * (s * Real.sqrt ((n + 1 : ℝ) / (2 * n))) := by
    rw [dist_eq_norm, hPQ, norm_smul, Real.norm_of_nonneg (hw0 i), hnorm_alt]
  refine le_antisymm ?_ ?_
  · rw [← hdistPQ]
    exact Metric.infDist_le_dist_of_mem hQ_mem
  · refine (Metric.le_infDist ⟨Q, hQ_mem⟩).mpr fun x hx => ?_
    rw [← hdistPQ, dist_eq_norm, dist_eq_norm]
    have hpyth : ‖P - x‖ ^ 2 = ‖P - Q‖ ^ 2 + ‖Q - x‖ ^ 2 := by
      have hadd : P - x = (P - Q) + (Q - x) := by abel
      rw [hadd, norm_add_sq_real, horth x hx]
      ring
    have hsq_le : ‖P - Q‖ ^ 2 ≤ ‖P - x‖ ^ 2 := by nlinarith [sq_nonneg ‖Q - x‖]
    nlinarith [norm_nonneg (P - Q), norm_nonneg (P - x)]

end Helpers

end Viviani

public section

namespace Viviani

/-- **Generalized Viviani's theorem** (regular `n`-simplex): for a regular `n`-simplex
`v : Fin (n + 1) → E` (`1 ≤ n`) of side length `s ≥ 0` in any real inner product space `E`, and any
point `P ∈ convexHull ℝ (Set.range v)`, the sum of the distances from `P` to the `n + 1` opposite
facet affine spans equals the altitude `s * Real.sqrt ((n + 1 : ℝ) / (2 * n))`. -/
theorem regularSimplex_sum_infDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → E} {s : ℝ} (hs : 0 ≤ s)
    (hreg : ∀ i j : Fin (n + 1), i ≠ j → dist (v i) (v j) = s)
    {P : E} (hP : P ∈ convexHull ℝ (Set.range v)) :
    ∑ i : Fin (n + 1),
        Metric.infDist P (affineSpan ℝ (v '' {j : Fin (n + 1) | j ≠ i}) : Set E) =
      s * Real.sqrt ((n + 1 : ℝ) / (2 * n)) := by
  rw [convexHull_range_eq_exists_affineCombination] at hP
  obtain ⟨t, w, hw0, hw1, hPeq⟩ := hP
  -- Extend `w` by `0` outside `t` to a weight function on all of `Fin (n + 1)`.
  classical
  let w' : Fin (n + 1) → ℝ := fun j => if j ∈ t then w j else 0
  have hw'0 : ∀ j, 0 ≤ w' j := by
    intro j
    by_cases hj : j ∈ t
    · simp [w', hj, hw0 j hj]
    · simp [w', hj]
  have hw'1 : ∑ j : Fin (n + 1), w' j = 1 := by
    rw [← hw1]
    simp [w', Finset.sum_ite_mem]
  have hPeq' : P = ∑ j : Fin (n + 1), w' j • v j := by
    rw [← hPeq, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp [w', Finset.sum_ite_mem]
  rw [hPeq']
  have hterm : ∀ i : Fin (n + 1),
      Metric.infDist (∑ j, w' j • v j)
          (affineSpan ℝ (v '' {j : Fin (n + 1) | j ≠ i}) : Set E) =
        w' i * (s * Real.sqrt ((n + 1 : ℝ) / (2 * n))) :=
    fun i => infDist_facet_eq_weight_mul_altitude hn hs hreg hw'0 hw'1 i
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, hw'1, one_mul]

/-- **Viviani's theorem**: for an equilateral triangle `A, B, C` of side length `s ≥ 0` in any real
inner product space `E` and any point `P ∈ convexHull ℝ ({A, B, C} : Set E)`, the sum of the
distances from `P` to the three side lines equals `s * Real.sqrt 3 / 2`. -/
theorem viviani {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C P : E} {s : ℝ} (hs : 0 ≤ s)
    (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s)
    (hP : P ∈ convexHull ℝ ({A, B, C} : Set E)) :
    Metric.infDist P (affineSpan ℝ ({B, C} : Set E) : Set E) +
      Metric.infDist P (affineSpan ℝ ({C, A} : Set E) : Set E) +
      Metric.infDist P (affineSpan ℝ ({A, B} : Set E) : Set E) = s * Real.sqrt 3 / 2 := by
  let v : Fin 3 → E := ![A, B, C]
  have hreg : ∀ i j : Fin 3, i ≠ j → dist (v i) (v j) = s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v] at hij ⊢
    · exact (hij rfl).elim
    · exact hAB
    · rw [dist_comm]; exact hCA
    · rw [dist_comm]; exact hAB
    · exact (hij rfl).elim
    · exact hBC
    · exact hCA
    · rw [dist_comm]; exact hBC
    · exact (hij rfl).elim
  have hrange : Set.range v = {A, B, C} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hP' : P ∈ convexHull ℝ (Set.range v) := hrange.symm ▸ hP
  have hsum := regularSimplex_sum_infDist (n := 2) (by decide) hs hreg hP'
  rw [Fin.sum_univ_three] at hsum
  have h0 : v '' {j : Fin 3 | j ≠ 0} = {B, C} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j <;> simp_all [v]
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have h1 : v '' {j : Fin 3 | j ≠ 1} = {C, A} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j <;> simp_all [v]
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
  have h2 : v '' {j : Fin 3 | j ≠ 2} = {A, B} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j <;> simp_all [v]
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  rw [h0, h1, h2] at hsum
  have hsqrt : s * Real.sqrt ((2 + 1 : ℝ) / (2 * 2)) = s * Real.sqrt 3 / 2 := by
    rw [show (2 + 1 : ℝ) / (2 * 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  linarith

/-- **Viviani's theorem** (altitude form): for an equilateral triangle `A, B, C` and any point
`P ∈ convexHull ℝ ({A, B, C} : Set E)`, the sum of the distances from `P` to the three side lines
equals the altitude `Metric.infDist A (affineSpan ℝ ({B, C} : Set E) : Set E)`. -/
theorem viviani_eq_altitude {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C P : E} {s : ℝ} (hs : 0 ≤ s)
    (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s)
    (hP : P ∈ convexHull ℝ ({A, B, C} : Set E)) :
    Metric.infDist P (affineSpan ℝ ({B, C} : Set E) : Set E) +
      Metric.infDist P (affineSpan ℝ ({C, A} : Set E) : Set E) +
      Metric.infDist P (affineSpan ℝ ({A, B} : Set E) : Set E) =
      Metric.infDist A (affineSpan ℝ ({B, C} : Set E) : Set E) := by
  have hA_mem : A ∈ convexHull ℝ ({A, B, C} : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hsumP := viviani hs hAB hBC hCA hP
  have hsumA := viviani hs hAB hBC hCA hA_mem
  have hA_CA : Metric.infDist A (affineSpan ℝ ({C, A} : Set E) : Set E) = 0 :=
    Metric.infDist_zero_of_mem (subset_affineSpan ℝ _ (by simp))
  have hA_AB : Metric.infDist A (affineSpan ℝ ({A, B} : Set E) : Set E) = 0 :=
    Metric.infDist_zero_of_mem (subset_affineSpan ℝ _ (by simp))
  linarith

end Viviani

end
