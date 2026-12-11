module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Ray

import Mathlib.Analysis.Normed.Module.Ray

/-!
# The Intercept Theorem (Thales's Theorem)

This file formalizes **Thales's intercept theorem** (also known as the **basic proportionality
theorem**) and its **converse** in any real affine / normed affine space.

## Main results

### Affine form (arbitrary real affine space `P` over `V`)
* `InterceptTheorem.parallel_iff_lineMap_param_eq`: for non-collinear `S, A, B` and
  `A' = AffineMap.lineMap S A t`, `B' = AffineMap.lineMap S B u` with `t ≠ 0`,
  `line[ℝ, A, B] ∥ line[ℝ, A', B'] ↔ t = u`.
* `InterceptTheorem.exists_scale_of_parallel`: if `¬ Collinear ℝ {S, A, B}`, `A' ∈ line[ℝ, S, A]`,
  `B' ∈ line[ℝ, S, B]`, `A' ≠ S`, and `line[ℝ, A, B] ∥ line[ℝ, A', B']`, then there exists a
  unique nonzero `t : ℝ` such that `A' -ᵥ S = t • (A -ᵥ S)`, `B' -ᵥ S = t • (B -ᵥ S)`, and
  `B' -ᵥ A' = t • (B -ᵥ A)`.

### Metric / Euclidean form (arbitrary real normed affine space `P` over `V`)
* `InterceptTheorem.first_intercept_theorem`:
  `dist S A' / dist S A = dist S B' / dist S B` and
  `dist A A' / dist S A = dist B B' / dist S B`.
* `InterceptTheorem.second_intercept_theorem`:
  `dist A' B' / dist A B = dist S A' / dist S A` and
  `dist A' B' / dist A B = dist S B' / dist S B`.
* `InterceptTheorem.intercept_theorem_ratios`: combined statement giving
  `dist S A' / dist S A = dist S B' / dist S B ∧ dist S B' / dist S B = dist A' B' / dist A B`.
* `InterceptTheorem.third_intercept_theorem`: for three rays from `S` through collinear points
  `A, B, C` (`A ≠ B`, `B ≠ C`, `S ∉ line[ℝ, A, C]`) cut by a parallel line at `A', B', C'`,
  `dist A' B' / dist A B = dist B' C' / dist B C`.
* `InterceptTheorem.intercept_converse`: **converse of the intercept theorem**: if `A'` and `B'`
  lie on the rays `SA` and `SB` (`SameRay`) with `A' ≠ S` and
  `dist S A' / dist S A = dist S B' / dist S B`, then `line[ℝ, A, B] ∥ line[ℝ, A', B']`.
-/

public section

namespace InterceptTheorem

open AffineMap

section Affine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private lemma linearIndependent_vsub_of_not_collinear {S A B : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P)) :
    LinearIndependent ℝ ![A -ᵥ S, B -ᵥ S] := by
  have hind : AffineIndependent ℝ ![S, A, B] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact hnc
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![S, A, B] (0 : Fin 3)] at hind
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i => i.1.pred i.2
      left_inv := fun i => by simp
      right_inv := fun i => by ext; simp }
  have hcomp : (![A -ᵥ S, B -ᵥ S] : Fin 2 → V) =
      (fun i : {i : Fin 3 // i ≠ 0} => ![S, A, B] i.1 -ᵥ ![S, A, B] 0) ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp]
  exact hind.comp e e.injective

private lemma exists_lineMap_of_mem_line {S A X : P} (hX : X ∈ line[ℝ, S, A]) :
    ∃ t : ℝ, lineMap S A t = X := by
  have hv : X -ᵥ S ∈ vectorSpan ℝ ({S, A} : Set P) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hX (left_mem_affineSpan_pair ℝ S A)
  rw [vectorSpan_pair_rev, Submodule.mem_span_singleton] at hv
  obtain ⟨t, ht⟩ := hv
  refine ⟨t, ?_⟩
  rw [lineMap_apply, ht, vsub_vadd]

/-- **Affine Intercept theorem (and converse)**:
for non-collinear `S, A, B` and points `A' = lineMap S A t`, `B' = lineMap S B u` with `t ≠ 0`,
the lines `line[ℝ, A, B]` and `line[ℝ, A', B']` are parallel if and only if `t = u`. -/
theorem parallel_iff_lineMap_param_eq {S A B : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P)) {t u : ℝ} (ht : t ≠ 0) :
    line[ℝ, A, B].Parallel line[ℝ, lineMap S A t, lineMap S B u] ↔ t = u := by
  set A' := lineMap S A t
  set B' := lineMap S B u
  have hA' : A' -ᵥ S = t • (A -ᵥ S) := by simp [A', lineMap_apply]
  have hB' : B' -ᵥ S = u • (B -ᵥ S) := by simp [B', lineMap_apply]
  have hne_AB : A ≠ B := fun h => by
    subst h
    apply hnc
    have : ({S, A, A} : Set P) = {S, A} := by ext x; simp
    rw [this]
    exact collinear_pair ℝ S A
  have hne_SA : A ≠ S := fun h => by
    subst h
    apply hnc
    have : ({A, A, B} : Set P) = {A, B} := by ext x; simp
    rw [this]
    exact collinear_pair ℝ A B
  have hli := linearIndependent_vsub_of_not_collinear hnc
  have hAB_ne : A -ᵥ B ≠ (0 : V) := vsub_ne_zero.mpr hne_AB
  constructor
  · intro hpar
    have hdir : (line[ℝ, A', B']).direction = (line[ℝ, A, B]).direction :=
      hpar.direction_eq.symm
    have hmem : B' -ᵥ A' ∈ vectorSpan ℝ ({A, B} : Set P) := by
      rw [← direction_affineSpan, ← hdir, direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)
    rw [vectorSpan_pair_rev, Submodule.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hvec : (u - k) • (B -ᵥ S) + (k - t) • (A -ᵥ S) = 0 := by
      have h1 : B' -ᵥ A' = u • (B -ᵥ S) - t • (A -ᵥ S) := by
        rw [← vsub_sub_vsub_cancel_right B' A' S, hB', hA']
      have h2 : B -ᵥ A = (B -ᵥ S) - (A -ᵥ S) := (vsub_sub_vsub_cancel_right B A S).symm
      rw [h1, h2] at hk
      have h3 : u • (B -ᵥ S) - t • (A -ᵥ S) - k • ((B -ᵥ S) - (A -ᵥ S)) = 0 := by
        rw [hk, sub_self]
      calc (u - k) • (B -ᵥ S) + (k - t) • (A -ᵥ S)
          = u • (B -ᵥ S) - t • (A -ᵥ S) - k • ((B -ᵥ S) - (A -ᵥ S)) := by module
        _ = 0 := h3
    have hsum : ∑ i : Fin 2, (![k - t, u - k] : Fin 2 → ℝ) i • ![A -ᵥ S, B -ᵥ S] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm]
      exact hvec
    have h0 := Fintype.linearIndependent_iff.mp hli ![k - t, u - k] hsum 0
    have h1 := Fintype.linearIndependent_iff.mp hli ![k - t, u - k] hsum 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  · intro htu
    subst htu
    have hBA' : B' -ᵥ A' = t • (B -ᵥ A) := by
      rw [← vsub_sub_vsub_cancel_right B' A' S, hB', hA', ← smul_sub,
        vsub_sub_vsub_cancel_right]
    rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
    refine ⟨?_, by simp [affineSpan_eq_bot]⟩
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev, hBA']
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht) (B -ᵥ A)).symm

/-- **Scaling characterization**: if `S, A, B` are non-collinear, `A' ∈ line[ℝ, S, A]` with
`A' ≠ S`, `B' ∈ line[ℝ, S, B]`, and `line[ℝ, A, B] ∥ line[ℝ, A', B']`, then there exists a
nonzero scalar `t : ℝ` such that `A' -ᵥ S = t • (A -ᵥ S)`, `B' -ᵥ S = t • (B -ᵥ S)`, and
`B' -ᵥ A' = t • (B -ᵥ A)`. -/
theorem exists_scale_of_parallel {S A B A' B' : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P))
    (hA' : A' ∈ line[ℝ, S, A]) (hB' : B' ∈ line[ℝ, S, B])
    (hA'_ne : A' ≠ S) (hpar : line[ℝ, A, B].Parallel line[ℝ, A', B']) :
    ∃ t : ℝ, t ≠ 0 ∧
      A' -ᵥ S = t • (A -ᵥ S) ∧
      B' -ᵥ S = t • (B -ᵥ S) ∧
      B' -ᵥ A' = t • (B -ᵥ A) := by
  obtain ⟨t, ht_eq⟩ := exists_lineMap_of_mem_line hA'
  obtain ⟨u, hu_eq⟩ := exists_lineMap_of_mem_line hB'
  have ht : t ≠ 0 := by
    intro h0
    rw [h0, lineMap_apply_zero] at ht_eq
    exact hA'_ne ht_eq.symm
  rw [← ht_eq, ← hu_eq] at hpar
  have htu : t = u := (parallel_iff_lineMap_param_eq hnc ht).mp hpar
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [← ht_eq, lineMap_apply, vadd_vsub]
  · rw [← hu_eq, ← htu, lineMap_apply, vadd_vsub]
  · have h1 : A' -ᵥ S = t • (A -ᵥ S) := by rw [← ht_eq, lineMap_apply, vadd_vsub]
    have h2 : B' -ᵥ S = t • (B -ᵥ S) := by rw [← hu_eq, ← htu, lineMap_apply, vadd_vsub]
    rw [← vsub_sub_vsub_cancel_right B' A' S, h2, h1, ← smul_sub, vsub_sub_vsub_cancel_right]

end Affine

section Normed

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma dist_pos_of_not_collinear {S A B : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P)) :
    0 < dist S A ∧ 0 < dist S B ∧ 0 < dist A B := by
  refine ⟨dist_pos.mpr ?_, dist_pos.mpr ?_, dist_pos.mpr ?_⟩
  · intro h; subst h; apply hnc
    have : ({S, S, B} : Set P) = {S, B} := by ext x; simp
    rw [this]; exact collinear_pair ℝ S B
  · intro h; subst h; apply hnc
    have : ({S, A, S} : Set P) = {S, A} := by ext x; simp [or_comm]
    rw [this]; exact collinear_pair ℝ S A
  · intro h; subst h; apply hnc
    have : ({S, A, A} : Set P) = {S, A} := by ext x; simp
    rw [this]; exact collinear_pair ℝ S A

/-- **First Intercept theorem (ray ratios)**:
if two lines intersecting at `S` (through non-collinear `S, A, B`) are cut by parallel lines
`line[ℝ, A, B] ∥ line[ℝ, A', B']` with `A' ∈ line[ℝ, S, A]`, `B' ∈ line[ℝ, S, B]`, `A' ≠ S`, then
`dist S A' / dist S A = dist S B' / dist S B` and `dist A A' / dist S A = dist B B' / dist S B`. -/
theorem first_intercept_theorem {S A B A' B' : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P))
    (hA' : A' ∈ line[ℝ, S, A]) (hB' : B' ∈ line[ℝ, S, B])
    (hA'_ne : A' ≠ S) (hpar : line[ℝ, A, B].Parallel line[ℝ, A', B']) :
    dist S A' / dist S A = dist S B' / dist S B ∧
    dist A A' / dist S A = dist B B' / dist S B := by
  obtain ⟨t, _, hA'S, hB'S, _⟩ := exists_scale_of_parallel hnc hA' hB' hA'_ne hpar
  obtain ⟨hSA, hSB, _⟩ := dist_pos_of_not_collinear hnc
  have h1 : dist S A' = |t| * dist S A := by
    rw [dist_comm S A', dist_comm S A, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hA'S,
      norm_smul, Real.norm_eq_abs]
  have h2 : dist S B' = |t| * dist S B := by
    rw [dist_comm S B', dist_comm S B, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hB'S,
      norm_smul, Real.norm_eq_abs]
  have hAA' : A' -ᵥ A = (t - 1) • (A -ᵥ S) := by
    rw [← vsub_sub_vsub_cancel_right A' A S, hA'S, sub_smul, one_smul]
  have hBB' : B' -ᵥ B = (t - 1) • (B -ᵥ S) := by
    rw [← vsub_sub_vsub_cancel_right B' B S, hB'S, sub_smul, one_smul]
  have h3 : dist A A' = |t - 1| * dist S A := by
    rw [dist_comm A A', dist_comm S A, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hAA',
      norm_smul, Real.norm_eq_abs]
  have h4 : dist B B' = |t - 1| * dist S B := by
    rw [dist_comm B B', dist_comm S B, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hBB',
      norm_smul, Real.norm_eq_abs]
  constructor
  · rw [h1, h2, mul_div_cancel_right₀ _ hSA.ne', mul_div_cancel_right₀ _ hSB.ne']
  · rw [h3, h4, mul_div_cancel_right₀ _ hSA.ne', mul_div_cancel_right₀ _ hSB.ne']

/-- **Second Intercept theorem (parallel-segment ratio)**:
under the same hypotheses, `dist A' B' / dist A B = dist S A' / dist S A` and
`dist A' B' / dist A B = dist S B' / dist S B`. -/
theorem second_intercept_theorem {S A B A' B' : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P))
    (hA' : A' ∈ line[ℝ, S, A]) (hB' : B' ∈ line[ℝ, S, B])
    (hA'_ne : A' ≠ S) (hpar : line[ℝ, A, B].Parallel line[ℝ, A', B']) :
    dist A' B' / dist A B = dist S A' / dist S A ∧
    dist A' B' / dist A B = dist S B' / dist S B := by
  obtain ⟨t, _, hA'S, hB'S, hB'A'⟩ := exists_scale_of_parallel hnc hA' hB' hA'_ne hpar
  obtain ⟨hSA, hSB, hAB⟩ := dist_pos_of_not_collinear hnc
  have h1 : dist S A' = |t| * dist S A := by
    rw [dist_comm S A', dist_comm S A, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hA'S,
      norm_smul, Real.norm_eq_abs]
  have h2 : dist S B' = |t| * dist S B := by
    rw [dist_comm S B', dist_comm S B, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hB'S,
      norm_smul, Real.norm_eq_abs]
  have h3 : dist A' B' = |t| * dist A B := by
    rw [dist_comm A' B', dist_comm A B, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hB'A',
      norm_smul, Real.norm_eq_abs]
  constructor
  · rw [h1, h3, mul_div_cancel_right₀ _ hSA.ne', mul_div_cancel_right₀ _ hAB.ne']
  · rw [h2, h3, mul_div_cancel_right₀ _ hSB.ne', mul_div_cancel_right₀ _ hAB.ne']

/-- **Combined Intercept theorem**:
`dist S A' / dist S A = dist S B' / dist S B` and `dist S B' / dist S B = dist A' B' / dist A B`. -/
theorem intercept_theorem_ratios {S A B A' B' : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P))
    (hA' : A' ∈ line[ℝ, S, A]) (hB' : B' ∈ line[ℝ, S, B])
    (hA'_ne : A' ≠ S) (hpar : line[ℝ, A, B].Parallel line[ℝ, A', B']) :
    dist S A' / dist S A = dist S B' / dist S B ∧
    dist S B' / dist S B = dist A' B' / dist A B := by
  have h1 := (first_intercept_theorem hnc hA' hB' hA'_ne hpar).1
  have h2 := (second_intercept_theorem hnc hA' hB' hA'_ne hpar).2
  exact ⟨h1, h2.symm⟩

/-- **Third Intercept theorem**:
if three rays from `S` through distinct collinear points `A, B, C` (with `S ∉ line[ℝ, A, C]`) are
cut by a parallel line at `A', B', C'` (`line[ℝ, A, B] ∥ line[ℝ, A', B']` and
`line[ℝ, B, C] ∥ line[ℝ, B', C']`), then `dist A' B' / dist A B = dist B' C' / dist B C`. -/
theorem third_intercept_theorem {S A B C A' B' C' : P}
    (hnc1 : ¬Collinear ℝ ({S, A, B} : Set P))
    (hnc2 : ¬Collinear ℝ ({S, B, C} : Set P))
    (hA' : A' ∈ line[ℝ, S, A]) (hB' : B' ∈ line[ℝ, S, B]) (hC' : C' ∈ line[ℝ, S, C])
    (hA'_ne : A' ≠ S) (hB'_ne : B' ≠ S)
    (hpar1 : line[ℝ, A, B].Parallel line[ℝ, A', B'])
    (hpar2 : line[ℝ, B, C].Parallel line[ℝ, B', C']) :
    dist A' B' / dist A B = dist B' C' / dist B C := by
  have h1 := (second_intercept_theorem hnc1 hA' hB' hA'_ne hpar1).2
  have h2 := (second_intercept_theorem hnc2 hB' hC' hB'_ne hpar2).1
  exact h1.trans h2.symm

/-- **Converse of the Intercept theorem**:
given non-collinear `S, A, B` and points `A', B'` on the rays `SA` and `SB`
(`SameRay ℝ (A -ᵥ S) (A' -ᵥ S)` and `SameRay ℝ (B -ᵥ S) (B' -ᵥ S)`) with `A' ≠ S`, if
`dist S A' / dist S A = dist S B' / dist S B`, then `line[ℝ, A, B] ∥ line[ℝ, A', B']`. -/
theorem intercept_converse {S A B A' B' : P}
    (hnc : ¬Collinear ℝ ({S, A, B} : Set P))
    (hrayA : SameRay ℝ (A -ᵥ S) (A' -ᵥ S))
    (hrayB : SameRay ℝ (B -ᵥ S) (B' -ᵥ S))
    (hA'_ne : A' ≠ S)
    (hratio : dist S A' / dist S A = dist S B' / dist S B) :
    line[ℝ, A, B].Parallel line[ℝ, A', B'] := by
  obtain ⟨hSA, hSB, _⟩ := dist_pos_of_not_collinear hnc
  have hA_ne : A -ᵥ S ≠ (0 : V) := vsub_ne_zero.mpr (dist_pos.mp hSA).symm
  have hB_ne : B -ᵥ S ≠ (0 : V) := vsub_ne_zero.mpr (dist_pos.mp hSB).symm
  have hA'_vne : A' -ᵥ S ≠ (0 : V) := vsub_ne_zero.mpr hA'_ne
  set t : ℝ := dist S A' / dist S A
  have ht_pos : 0 < t := div_pos (dist_pos.mpr hA'_ne.symm) hSA
  have hA'_eq : A' = lineMap S A t := by
    rw [sameRay_iff_norm_smul_eq] at hrayA
    have hnorm : ‖A -ᵥ S‖ = dist S A := by rw [dist_comm, dist_eq_norm_vsub V]
    have hnorm' : ‖A' -ᵥ S‖ = dist S A' := by rw [dist_comm, dist_eq_norm_vsub V]
    rw [hnorm, hnorm'] at hrayA
    have hv : A' -ᵥ S = t • (A -ᵥ S) := by
      have h1 := congrArg (fun v : V => (dist S A)⁻¹ • v) hrayA.symm
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hSA.ne', one_smul] at h1
      rw [← h1, ← div_eq_inv_mul]
    rw [lineMap_apply, ← hv, vsub_vadd]
  have hB'_eq : B' = lineMap S B t := by
    rw [sameRay_iff_norm_smul_eq] at hrayB
    have hnorm : ‖B -ᵥ S‖ = dist S B := by rw [dist_comm, dist_eq_norm_vsub V]
    have hnorm' : ‖B' -ᵥ S‖ = dist S B' := by rw [dist_comm, dist_eq_norm_vsub V]
    rw [hnorm, hnorm'] at hrayB
    have hv : B' -ᵥ S = t • (B -ᵥ S) := by
      have h1 := congrArg (fun v : V => (dist S B)⁻¹ • v) hrayB.symm
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hSB.ne', one_smul] at h1
      rw [← h1, ← div_eq_inv_mul, ← hratio]
    rw [lineMap_apply, ← hv, vsub_vadd]
  rw [hA'_eq, hB'_eq]
  exact (parallel_iff_lineMap_param_eq hnc ht_pos.ne').mpr rfl

end Normed

end InterceptTheorem

end
