module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Minkowski-Hlawka Theorem (Hlawka's Averaging Theorem)

This file formalizes **Hlawka's averaging theorem** and the **Minkowski-Hlawka theorem** in
geometry of numbers for `ℝ^n` (`Fin n → ℝ`, `n ≥ 2`):

1. **Hlawka's averaging theorem** (`hlawka_averaging`):
   For any continuous, non-negative, compactly supported function `f : (Fin n → ℝ) → ℝ` (`n ≥ 2`),
   the average of `∑_{k ∈ ℤ^n \ {0}} f(B_u k)` over prime-index unimodular lattices
   `B_u = p^(-1/n) M_u` (`det B_u = 1`, `u ∈ Fin (n - 1) → ZMod p`) converges to `∫ f` as
   `p → ∞`. In particular, if `∫ f < 1`, there exists `B` with `B.det = 1` such that
   `∑' k : {k : Fin n → ℤ // k ≠ 0}, f (B.mulVec (Int.cast ∘ k.1)) < 1`.
2. **Minkowski-Hlawka theorem** (`minkowski_hlawka`, `minkowski_hlawka_symmetric`):
   For any compact set `S ⊆ Fin n → ℝ` with `volume S < 1` (or symmetric compact `S` with
   `-S = S` and `volume S < 2`), there exists a unimodular matrix `B : Matrix (Fin n) (Fin n) ℝ`
   (`B.det = 1`) such that the lattice `B(ℤ^n)` contains no nonzero point of `S`.
-/

public section

namespace MinkowskiHlawka

open MeasureTheory Set Filter Matrix

section PrimeSublattice

/-- The integer prime-index sublattice matrix `M_u : Matrix (Fin n) (Fin n) ℤ` (`n ≥ 2`)
associated to `u : Fin (n - 1) → ZMod p`: lower triangular with diagonal `(1, ..., 1, p)`
and bottom row `(-(u 0).val, ..., -(u (n-2)).val, p)`. -/
def sublatticeMatrix {n p : ℕ} (u : Fin (n - 1) → ZMod p) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i = j then (if i.1 = n - 1 then (p : ℤ) else 1)
    else if h : i.1 = n - 1 ∧ j.1 < n - 1 then -((u ⟨j.1, h.2⟩).val : ℤ)
    else 0

lemma sublatticeMatrix_lowerTriangular {n p : ℕ} (u : Fin (n - 1) → ZMod p) :
    (sublatticeMatrix u).IsLowerTriangular := by
  intro i j hij
  dsimp only [sublatticeMatrix]
  have hij' : i < j := hij
  have hne : i ≠ j := hij'.ne
  have hnot : ¬ (i.1 = n - 1 ∧ j.1 < n - 1) := by
    intro ⟨hi, hj⟩
    have : i.1 < j.1 := hij'
    omega
  simp [hne, hnot]

lemma sublatticeMatrix_det {n p : ℕ} (hn : 2 ≤ n) (u : Fin (n - 1) → ZMod p) :
    (sublatticeMatrix u).det = p := by
  rw [Matrix.det_of_isLowerTriangular (sublatticeMatrix u) (sublatticeMatrix_lowerTriangular u)]
  have h_prod : (∏ i : Fin n, sublatticeMatrix u i i) =
      ∏ i : Fin n, (if i.1 = n - 1 then (p : ℤ) else 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [sublatticeMatrix]
  rw [h_prod]
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have h_last : (if last.1 = n - 1 then (p : ℤ) else 1) = p := by simp [last]
  have h_rest : (∏ i ∈ Finset.univ.erase last, (if i.1 = n - 1 then (p : ℤ) else 1)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hne1 : i.1 ≠ n - 1 := fun h => hne (Fin.ext h)
    simp [hne1]
  rw [h_last, h_rest, mul_one]

/-- The unimodular rescaled matrix `B_u = p^(-1/n) • M_u` over `ℝ`. -/
noncomputable def unimodularMatrix {n p : ℕ} (u : Fin (n - 1) → ZMod p) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((p : ℝ) ^ (-(1 : ℝ) / (n : ℝ))) • (sublatticeMatrix u).map Int.cast

lemma unimodularMatrix_det {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    (u : Fin (n - 1) → ZMod p) : (unimodularMatrix u).det = 1 := by
  dsimp only [unimodularMatrix]
  rw [Matrix.det_smul, Fintype.card_fin]
  have hmap : ((sublatticeMatrix u).map Int.cast).det = ((sublatticeMatrix u).det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix (sublatticeMatrix u)).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hmap, sublatticeMatrix_det hn u]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  have h_exp : (-(1 : ℝ) / (n : ℝ)) * (n : ℝ) = -1 := by
    field_simp [hn_pos.ne']
  rw [h_exp, Real.rpow_neg_one]
  push_cast
  exact inv_mul_cancel₀ hp_pos.ne'

private lemma sum_erase_last {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℤ) :
    ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, f i =
      ∑ j : Fin (n - 1), f ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.sum_attach (Finset.univ.erase last)]
  refine Fintype.sum_equiv
    { toFun := fun i => ⟨i.1.1, by
        have hne : i.1 ≠ last := (Finset.mem_erase.mp i.2).1
        have hne1 : i.1.1 ≠ n - 1 := fun h => hne (Fin.ext h)
        exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt i.1.2) hne1⟩
      invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩, Finset.mem_erase.mpr
        ⟨fun h => absurd (congr_arg Fin.val h) j.2.ne, Finset.mem_univ _⟩⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun j => Fin.ext rfl }
    (fun i => f i.1) (fun j => f ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) fun _ => rfl

lemma sublatticeMatrix_mulVec_iff {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    (u : Fin (n - 1) → ZMod p) (x : Fin n → ℤ) :
    (∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x) ↔
      (∑ j : Fin (n - 1), u j * (x ⟨j.1, by omega⟩ : ZMod p)) +
        (x ⟨n - 1, by omega⟩ : ZMod p) = 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  constructor
  · rintro ⟨k, rfl⟩
    have h_coord : ∀ j : Fin (n - 1),
        (sublatticeMatrix u).mulVec k ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ =
          k ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ := by
      intro j
      have hj := j.2
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩]
      · simp [sublatticeMatrix, hj.ne]
      · intro i _ hij
        simp only [sublatticeMatrix]
        have hj_lt : j.1 ≠ n - 1 := by omega
        split_ifs <;> simp_all
      · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
    have h_last : (sublatticeMatrix u).mulVec k ⟨n - 1, by omega⟩ =
        (p : ℤ) * k ⟨n - 1, by omega⟩ -
          ∑ j : Fin (n - 1), ((u j).val : ℤ) * k ⟨j.1, by omega⟩ := by
      rw [Matrix.mulVec, dotProduct]
      let last : Fin n := ⟨n - 1, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      have h1 : sublatticeMatrix u last last * k last = (p : ℤ) * k last := by
        simp [sublatticeMatrix, last]
      have h2 : ∑ i ∈ Finset.univ.erase last, sublatticeMatrix u last i * k i =
          -∑ j : Fin (n - 1), ((u j).val : ℤ) * k ⟨j.1, by omega⟩ := by
        rw [sum_erase_last hn, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := j.2
        have hne : last ≠ (⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n) :=
          fun h => absurd (congr_arg Fin.val h).symm j.2.ne
        simp [sublatticeMatrix, last, hne, hj]
      rw [h1, h2]
      ring
    rw [show (∑ j : Fin (n - 1), u j * ((sublatticeMatrix u).mulVec k ⟨j.1, by omega⟩ : ZMod p)) =
        ∑ j : Fin (n - 1), u j * (k ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : ZMod p) from
      Finset.sum_congr rfl fun j _ => by congr 2; exact h_coord j]
    rw [h_last]
    push_cast
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_sub]
    ring
  · intro h_cong
    let k : Fin n → ℤ := fun i =>
      if h : i.1 = n - 1 then
        (x ⟨n - 1, by omega⟩ + ∑ j : Fin (n - 1), ((u j).val : ℤ) * x ⟨j.1, by omega⟩) / p
      else x i
    refine ⟨k, ?_⟩
    have h_dvd : (p : ℤ) ∣
        x ⟨n - 1, by omega⟩ + ∑ j : Fin (n - 1), ((u j).val : ℤ) * x ⟨j.1, by omega⟩ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      rw [add_comm]
      exact h_cong
    ext i
    by_cases hi : i.1 = n - 1
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi
      rw [hi_eq]
      rw [Matrix.mulVec, dotProduct]
      let last : Fin n := ⟨n - 1, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      have h1 : sublatticeMatrix u last last * k last =
          x last + ∑ j : Fin (n - 1), ((u j).val : ℤ) * x ⟨j.1, by omega⟩ := by
        have hk : k last =
            (x last + ∑ j : Fin (n - 1), ((u j).val : ℤ) * x ⟨j.1, by omega⟩) / p := by
          simp [k, last]
        have hsub : sublatticeMatrix u last last = p := by simp [sublatticeMatrix, last]
        rw [hsub, hk, Int.mul_ediv_cancel' h_dvd]
      have h2 : ∑ i ∈ Finset.univ.erase last, sublatticeMatrix u last i * k i =
          -∑ j : Fin (n - 1), ((u j).val : ℤ) * x ⟨j.1, by omega⟩ := by
        rw [sum_erase_last hn, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := j.2
        have hne : last ≠ (⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n) :=
          fun h => absurd (congr_arg Fin.val h).symm j.2.ne
        have hj_ne : j.1 ≠ n - 1 := by omega
        simp [sublatticeMatrix, last, hne, hj, k, hj_ne]
      rw [h1, h2]
      ring
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [sublatticeMatrix, k, hi]
      · intro j _ hij
        simp only [sublatticeMatrix]
        split_ifs <;> simp_all
      · intro h_abs; exact absurd (Finset.mem_univ i) h_abs

open Classical in
lemma count_sublattice_mem_le {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p) [NeZero p]
    {x : Fin n → ℤ} (hx : ∃ i : Fin n, (x i : ZMod p) ≠ 0) :
    (Finset.univ.filter fun u : Fin (n - 1) → ZMod p =>
      ∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x).card ≤ p ^ (n - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  simp_rw [sublatticeMatrix_mulVec_iff hn hp.pos]
  by_cases h_front : ∃ j : Fin (n - 1), (x ⟨j.1, by omega⟩ : ZMod p) ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h_front
    let f : (Fin (n - 1) → ZMod p) → {j : Fin (n - 1) // j ≠ j₀} → ZMod p :=
      fun u j => u j.1
    have hf_inj : Set.InjOn f (Finset.univ.filter fun u : Fin (n - 1) → ZMod p =>
        (∑ j : Fin (n - 1), u j * (x ⟨j.1, by omega⟩ : ZMod p)) +
          (x ⟨n - 1, by omega⟩ : ZMod p) = 0) := by
      intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
      ext j
      by_cases hj : j = j₀
      · rw [hj]
        have h1 := hu₁.2
        have h2 := hu₂.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1 h2
        have h_sum_eq : (∑ j ∈ Finset.univ.erase j₀, u₁ j * (x ⟨j.1, by omega⟩ : ZMod p)) =
            ∑ j ∈ Finset.univ.erase j₀, u₂ j * (x ⟨j.1, by omega⟩ : ZMod p) := by
          refine Finset.sum_congr rfl fun j hj' => ?_
          have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj').1
          have := congr_fun heq ⟨j, hj_ne⟩
          dsimp only [f] at this
          rw [this]
        have h_mul_eq : u₁ j₀ * (x ⟨j₀.1, by omega⟩ : ZMod p) =
            u₂ j₀ * (x ⟨j₀.1, by omega⟩ : ZMod p) := by
          linear_combination h1 - h2 - h_sum_eq
        exact mul_right_cancel₀ hj₀ h_mul_eq
      · have := congr_fun heq ⟨j, hj⟩
        exact this
    have h_card := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf_inj
    have h_univ : (Finset.univ : Finset ({j : Fin (n - 1) // j ≠ j₀} → ZMod p)).card =
        p ^ (n - 2) := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
      rfl
    exact h_card.trans_eq h_univ
  · push Not at h_front
    obtain ⟨i₀, hi₀⟩ := hx
    have hi₀_last : i₀.1 = n - 1 := by
      by_contra hne
      exact hi₀ (h_front ⟨i₀.1, by omega⟩)
    have h_empty : (Finset.univ.filter fun u : Fin (n - 1) → ZMod p =>
        (∑ j : Fin (n - 1), u j * (x ⟨j.1, by omega⟩ : ZMod p)) +
          (x ⟨n - 1, by omega⟩ : ZMod p) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ h_eq
      have h_zero : (∑ j : Fin (n - 1), u j * (x ⟨j.1, by omega⟩ : ZMod p)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [h_front j, mul_zero]
      rw [h_zero, zero_add] at h_eq
      have hi₀_eq : i₀ = ⟨n - 1, by omega⟩ := Fin.ext hi₀_last
      rw [← hi₀_eq] at h_eq
      exact hi₀ h_eq
    rw [h_empty, Finset.card_empty]
    exact Nat.zero_le _

end PrimeSublattice

section RiemannSum

private def intBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => Finset.Ico (-(M : ℤ)) (M : ℤ)

private noncomputable def dyadicCube {n : ℕ} (h : ℝ) (x : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Ico (h * (x i : ℝ)) (h * ((x i : ℝ) + 1))

private lemma dyadicCube_measurableSet {n : ℕ} (h : ℝ) (x : Fin n → ℤ) :
    MeasurableSet (dyadicCube h x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma dyadicCube_pairwiseDisjoint {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (Set.univ : Set (Fin n → ℤ)).PairwiseDisjoint (dyadicCube h) := by
  intro x _ y _ hxy
  rw [Function.onFun, Set.disjoint_iff]
  intro z ⟨hzx, hzy⟩
  have hne : ∃ i, x i ≠ y i := by
    by_contra h_all
    push Not at h_all
    exact hxy (funext h_all)
  obtain ⟨i, hi⟩ := hne
  have hzx_i := hzx i (mem_univ i)
  have hzy_i := hzy i (mem_univ i)
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have h_le : (x i : ℝ) + 1 ≤ (y i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    nlinarith [hzx_i.2, hzy_i.1]
  · have h_le : (y i : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    nlinarith [hzy_i.2, hzx_i.1]

private lemma dyadicCube_volume_real {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℤ) :
    volume.real (dyadicCube h x) = h ^ n := by
  rw [Measure.real, dyadicCube, volume_pi_pi]
  simp only [Real.volume_Ico]
  have h_diff : ∀ i : Fin n, h * ((x i : ℝ) + 1) - h * (x i : ℝ) = h := fun i => by ring
  simp_rw [h_diff]
  simp [ENNReal.toReal_ofReal hh.le]

private lemma riemann_sum_tendsto {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      ∃ M : ℕ, (∀ x : Fin n → ℤ, x ∉ intBox n M → f (fun i => h * (x i : ℝ)) = 0) ∧
        |h ^ n * (∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ))) - ∫ y : Fin n → ℝ, f y| < ε := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := hf_supp.isBounded.subset_closedBall 0
  let R : ℕ := Nat.ceil (max R0 1) + 1
  have hR_pos : (0 : ℝ) < R := by positivity
  have h_vanish : ∀ y : Fin n → ℝ, (∃ i : Fin n, (R : ℝ) ≤ |y i|) → f y = 0 := by
    intro y ⟨i, hi⟩
    by_contra hy0
    have hy_supp : y ∈ tsupport f := subset_tsupport f hy0
    have hy_ball : y ∈ Metric.closedBall (0 : Fin n → ℝ) R0 := hR0 hy_supp
    rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
    have h_norm : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
    have hR0_lt : R0 < (R : ℝ) := by
      have h1 : R0 ≤ (Nat.ceil (max R0 1) : ℝ) := (le_max_left R0 1).trans (Nat.le_ceil _)
      dsimp only [R]
      push_cast
      linarith
    linarith
  have hf_uc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
  rw [Metric.uniformContinuous_iff] at hf_uc
  let V : ℝ := (2 * ((R : ℝ) + 3)) ^ n
  have hV_pos : 0 < V := by positivity
  obtain ⟨δ0, hδ0, hδ0_uc⟩ := hf_uc (ε / (2 * V)) (div_pos hε (by positivity))
  refine ⟨min δ0 1, lt_min hδ0 one_pos, fun h hh h_lt => ?_⟩
  have h_lt_δ0 : h < δ0 := lt_of_lt_of_le h_lt (min_le_left _ _)
  have h_lt_1 : h < 1 := lt_of_lt_of_le h_lt (min_le_right _ _)
  let M : ℕ := Nat.ceil ((R : ℝ) / h) + 2
  have hM_bound : (M : ℝ) * h ≤ (R : ℝ) + 3 := by
    have h_ceil : (Nat.ceil ((R : ℝ) / h) : ℝ) < (R : ℝ) / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hR_pos.le hh.le)
    have h_le : (Nat.ceil ((R : ℝ) / h) : ℝ) + 2 ≤ (R : ℝ) / h + 1 + 2 := by linarith
    have h1 : ((Nat.ceil ((R : ℝ) / h) : ℝ) + 2) * h ≤ ((R : ℝ) / h + 1 + 2) * h :=
      mul_le_mul_of_nonneg_right h_le hh.le
    have h2 : ((R : ℝ) / h + 1 + 2) * h = (R : ℝ) + 3 * h := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hh.ne']; ring
    dsimp only [M]; push_cast
    linarith
  have h_out_pt : ∀ x : Fin n → ℤ, x ∉ intBox n M → f (fun i => h * (x i : ℝ)) = 0 := by
    intro x hx
    rw [intBox, Fintype.mem_piFinset] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.mem_Ico] at hi
    apply h_vanish
    refine ⟨i, ?_⟩
    by_cases h_lo : x i < -(M : ℤ)
    · have h1 : (x i : ℝ) < -(M : ℝ) := by exact_mod_cast h_lo
      have h2 : (R : ℝ) ≤ -(h * (x i : ℝ)) := by
        have hRM : (R : ℝ) / h ≤ (M : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith)
        rw [div_le_iff₀ hh] at hRM
        nlinarith
      exact h2.trans (neg_le_abs _)
    · have h_hi : (M : ℤ) ≤ x i := by
        by_contra hlt
        exact hi ⟨not_lt.mp h_lo, not_le.mp hlt⟩
      have h1 : (M : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h_hi
      have h2 : (R : ℝ) ≤ h * (x i : ℝ) := by
        have hRM : (R : ℝ) / h ≤ (M : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp only [M]; push_cast; linarith)
        rw [div_le_iff₀ hh] at hRM
        nlinarith
      exact h2.trans (le_abs_self _)
  refine ⟨M, h_out_pt, ?_⟩
  let B_set : Set (Fin n → ℝ) := ⋃ x ∈ intBox n M, dyadicCube h x
  have hB_meas : MeasurableSet B_set :=
    Finset.measurableSet_biUnion (intBox n M) fun x _ => dyadicCube_measurableSet h x
  have h_supp_in_B : ∀ y : Fin n → ℝ, y ∉ B_set → f y = 0 := by
    intro y hy
    let x : Fin n → ℤ := fun i => Int.floor (y i / h)
    have hy_cube : y ∈ dyadicCube h x := by
      intro i _
      have hlo : (x i : ℝ) ≤ y i / h := Int.floor_le (y i / h)
      have hhi : y i / h < (x i : ℝ) + 1 := Int.lt_floor_add_one (y i / h)
      rw [le_div_iff₀ hh] at hlo
      rw [div_lt_iff₀ hh] at hhi
      exact ⟨by linarith, by linarith⟩
    have hx_not : x ∉ intBox n M := fun hx => hy (mem_biUnion hx hy_cube)
    rw [intBox, Fintype.mem_piFinset] at hx_not
    push Not at hx_not
    obtain ⟨i, hi⟩ := hx_not
    rw [Finset.mem_Ico] at hi
    apply h_vanish
    refine ⟨i, ?_⟩
    have hyi := hy_cube i (mem_univ i)
    have hRM : (R : ℝ) / h + 1 ≤ (M : ℝ) := by
      have h1 : (R : ℝ) / h ≤ (Nat.ceil ((R : ℝ) / h) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    by_cases h_lo : x i < -(M : ℤ)
    · have h1 : (x i : ℝ) + 1 ≤ -(M : ℝ) + 1 :=
        by exact_mod_cast (by omega : x i + 1 ≤ -(M : ℤ) + 1)
      have h2 : y i ≤ -((R : ℝ) / h) * h := by
        have h3 : h * ((x i : ℝ) + 1) ≤ h * (-(M : ℝ) + 1) := by gcongr
        have h4 : h * (-(M : ℝ) + 1) ≤ -((R : ℝ) / h) * h := by nlinarith
        linarith [hyi.2]
      have h3 : (R : ℝ) ≤ -y i := by
        rw [neg_mul, div_mul_cancel₀ _ hh.ne'] at h2
        linarith
      exact h3.trans (neg_le_abs _)
    · have h_hi : (M : ℤ) ≤ x i := by
        by_contra hlt
        exact hi ⟨not_lt.mp h_lo, not_le.mp hlt⟩
      have h1 : (M : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h_hi
      have h2 : (R : ℝ) ≤ h * (x i : ℝ) := by
        have h3 : (R : ℝ) / h ≤ (M : ℝ) := by linarith
        rw [div_le_iff₀ hh] at h3
        nlinarith
      exact (h2.trans hyi.1).trans (le_abs_self _)
  have hf_int : Integrable f volume :=
    (hf_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Fin n → ℝ) R0)).integrable_of_forall_notMem_eq_zero
      fun y hy => by by_contra hy0; exact hy (hR0 (subset_tsupport f hy0))
  have h_int_eq_B : ∫ y : Fin n → ℝ, f y = ∫ y in B_set, f y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => h_supp_in_B y hy).symm
  have h_int_split : ∫ y in B_set, f y = ∑ x ∈ intBox n M, ∫ y in dyadicCube h x, f y :=
    integral_biUnion_finset (intBox n M) (fun x _ => dyadicCube_measurableSet h x)
      (fun x _ y _ hxy => dyadicCube_pairwiseDisjoint hh (mem_univ x) (mem_univ y) hxy)
      (fun x _ => hf_int.integrableOn)
  have h_sum_eq : h ^ n * (∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ))) =
      ∑ x ∈ intBox n M, ∫ y in dyadicCube h x, f (fun i => h * (x i : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [setIntegral_const, dyadicCube_volume_real hh x, smul_eq_mul]
  have h_cube_ne_top : ∀ x : Fin n → ℤ, volume (dyadicCube h x) ≠ ⊤ := fun x =>
    ne_of_lt (by
      rw [dyadicCube, volume_pi_pi]
      exact ENNReal.prod_lt_top (f := fun i => volume (Ico (h * (x i : ℝ)) (h * ((x i : ℝ) + 1))))
        fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  have h_diff_each : ∀ x ∈ intBox n M,
      |∫ y in dyadicCube h x, (f (fun i => h * (x i : ℝ)) - f y)| ≤
        h ^ n * (ε / (2 * V)) := by
    intro x _
    have h_int_sub : IntegrableOn (fun y => f (fun i => h * (x i : ℝ)) - f y)
        (dyadicCube h x) volume :=
      (integrableOn_const (hs := h_cube_ne_top x)).sub hf_int.integrableOn
    have h_norm := norm_integral_le_integral_norm
      (fun y => f (fun i => h * (x i : ℝ)) - f y) (μ := volume.restrict (dyadicCube h x))
    rw [Real.norm_eq_abs] at h_norm
    have h_pt_bound : ∀ y ∈ dyadicCube h x,
        ‖f (fun i => h * (x i : ℝ)) - f y‖ ≤ ε / (2 * V) := by
      intro y hy
      have h_dist : dist (fun i => h * (x i : ℝ)) y < δ0 := by
        rw [dist_pi_lt_iff hδ0]
        intro i
        have hyi := hy i (mem_univ i)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hyi.1, hyi.2]
      have huc := hδ0_uc h_dist
      rw [Real.dist_eq] at huc
      rw [Real.norm_eq_abs]
      exact huc.le
    have h_mono := setIntegral_mono_on (hf := h_int_sub.norm)
      (hg := integrableOn_const (hs := h_cube_ne_top x))
      (dyadicCube_measurableSet h x) h_pt_bound
    rw [setIntegral_const, dyadicCube_volume_real hh x, smul_eq_mul] at h_mono
    exact h_norm.trans h_mono
  have h_sum_abs : |∑ x ∈ intBox n M,
      ((∫ y in dyadicCube h x, f (fun i => h * (x i : ℝ))) - ∫ y in dyadicCube h x, f y)| ≤
      ∑ x ∈ intBox n M, |∫ y in dyadicCube h x, (f (fun i => h * (x i : ℝ)) - f y)| := by
    calc |∑ x ∈ intBox n M,
          ((∫ y in dyadicCube h x, f (fun i => h * (x i : ℝ))) - ∫ y in dyadicCube h x, f y)|
        ≤ ∑ x ∈ intBox n M,
            |(∫ y in dyadicCube h x, f (fun i => h * (x i : ℝ))) - ∫ y in dyadicCube h x, f y| :=
          Finset.abs_sum_le_sum_abs (fun x =>
            (∫ y in dyadicCube h x, f (fun i => h * (x i : ℝ))) - ∫ y in dyadicCube h x, f y)
            (intBox n M)
      _ = ∑ x ∈ intBox n M, |∫ y in dyadicCube h x, (f (fun i => h * (x i : ℝ)) - f y)| := by
          refine Finset.sum_congr rfl fun x _ => congrArg abs ?_
          exact (integral_sub (integrableOn_const (hs := h_cube_ne_top x)) hf_int.integrableOn).symm
  have h_card : ((intBox n M).card : ℝ) * h ^ n < 2 * V := by
    have h_box_card : (intBox n M).card = (2 * M) ^ n := by
      dsimp only [intBox]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Ico]
      omega
    rw [h_box_card]
    push_cast
    rw [← mul_pow]
    have h_base : 2 * (M : ℝ) * h ≤ 2 * ((R : ℝ) + 3) := by linarith
    have h_pow : (2 * (M : ℝ) * h) ^ n ≤ V := pow_le_pow_left₀ (by positivity) h_base n
    linarith
  calc |h ^ n * ∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ)) - ∫ y : Fin n → ℝ, f y|
      = |∑ x ∈ intBox n M, ((∫ (y : Fin n → ℝ) in dyadicCube h x, f (fun i => h * (x i : ℝ))) -
          ∫ (y : Fin n → ℝ) in dyadicCube h x, f y)| := by
          rw [h_sum_eq, h_int_eq_B, h_int_split, ← Finset.sum_sub_distrib]
    _ ≤ ∑ x ∈ intBox n M, |∫ (y : Fin n → ℝ) in dyadicCube h x, (f (fun i => h * (x i : ℝ)) - f y)| :=
        h_sum_abs
    _ ≤ ∑ _x ∈ intBox n M, h ^ n * (ε / (2 * V)) := Finset.sum_le_sum h_diff_each
    _ = ((intBox n M).card : ℝ) * h ^ n * (ε / (2 * V)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ < (2 * V) * (ε / (2 * V)) :=
        mul_lt_mul_of_pos_right h_card (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

end RiemannSum

section Hlawka

/-- **Hlawka's Averaging Theorem**:
For `n ≥ 2` and any continuous, non-negative, compactly supported function `f : (Fin n → ℝ) → ℝ`
with `∫ y, f y < 1`, there exists a unimodular matrix `B : Matrix (Fin n) (Fin n) ℝ` (`B.det = 1`)
such that `∑' k : {k : Fin n → ℤ // k ≠ 0}, f (B.mulVec (fun i => (k.1 i : ℝ))) < 1`. -/
theorem hlawka_averaging {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_int : (∫ y : Fin n → ℝ, f y) < 1) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det = 1 ∧
      (∑' k : {k : Fin n → ℤ // k ≠ 0}, f (B.mulVec (fun i => (k.1 i : ℝ)))) < 1 := by
  classical
  let ε : ℝ := (1 - ∫ y : Fin n → ℝ, f y) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨δ, hδ, h_riemann⟩ := riemann_sum_tendsto hf_cont hf_supp ε hε
  obtain ⟨R0, hR0⟩ := hf_supp.isBounded.subset_closedBall 0
  let R : ℕ := Nat.ceil (max R0 1) + 1
  have h_vanish : ∀ y : Fin n → ℝ, (∃ i : Fin n, (R : ℝ) ≤ |y i|) → f y = 0 := by
    intro y ⟨i, hi⟩
    by_contra hy0
    have hy_supp : y ∈ tsupport f := subset_tsupport f hy0
    have hy_ball : y ∈ Metric.closedBall (0 : Fin n → ℝ) R0 := hR0 hy_supp
    rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
    have h_norm : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
    have hR0_lt : R0 < (R : ℝ) := by
      have h1 : R0 ≤ (Nat.ceil (max R0 1) : ℝ) := (le_max_left R0 1).trans (Nat.le_ceil _)
      dsimp only [R]; push_cast; linarith
    linarith
  let P0 : ℕ := Nat.ceil (max (δ⁻¹ ^ n) ((R : ℝ) ^ n)) + 2
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes P0
  have hp_pos : 0 < p := hp_prime.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hp_real_pos : (0 : ℝ) < p := by positivity
  let h : ℝ := (p : ℝ) ^ (-(1 : ℝ) / (n : ℝ))
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hp_real_pos _
  have hh_pow : h ^ n = 1 / (p : ℝ) := by
    dsimp only [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_real_pos.le]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [show (-(1 : ℝ) / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn_ne], Real.rpow_neg_one, one_div]
  have hh_lt_δ : h < δ := by
    have h_p_gt : δ⁻¹ ^ n < (p : ℝ) := by
      have h1 : δ⁻¹ ^ n ≤ (Nat.ceil (max (δ⁻¹ ^ n) ((R : ℝ) ^ n)) : ℝ) :=
        (le_max_left _ _).trans (Nat.le_ceil _)
      have h2 : (P0 : ℝ) ≤ p := by exact_mod_cast hp_ge
      dsimp only [P0] at h2; push_cast at h2; linarith
    have h_pow_lt : h ^ n < δ ^ n := by
      rw [hh_pow, one_div]
      exact inv_lt_of_inv_lt₀ (pow_pos hδ n) (by rwa [← inv_pow])
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hδ.le hge n
    linarith
  have hp_R : (R : ℝ) < (p : ℝ) * h := by
    have h_p_gt : (R : ℝ) ^ n < (p : ℝ) := by
      have h1 : (R : ℝ) ^ n ≤ (Nat.ceil (max (δ⁻¹ ^ n) ((R : ℝ) ^ n)) : ℝ) :=
        (le_max_right _ _).trans (Nat.le_ceil _)
      have h2 : (P0 : ℝ) ≤ p := by exact_mod_cast hp_ge
      dsimp only [P0] at h2; push_cast at h2; linarith
    have h_pow_lt : (R : ℝ) ^ n < ((p : ℝ) * h) ^ n := by
      rw [mul_pow, hh_pow, one_div, ← div_eq_mul_inv]
      have hn2 : 1 ≤ n - 1 := by omega
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_pos
      calc (R : ℝ) ^ n < (p : ℝ) := h_p_gt
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ hp1 hn2
        _ = (p : ℝ) ^ n / (p : ℝ) := by
            have h_eq : (p : ℝ) ^ (n - 1) * (p : ℝ) = (p : ℝ) ^ n := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
            exact eq_div_of_mul_eq hp_real_pos.ne' h_eq
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge n
    linarith
  obtain ⟨M, hM_out, hM_riem⟩ := h_riemann h hh_pos hh_lt_δ
  have h_riem_lt : (1 / (p : ℝ)) * ∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ)) < 1 := by
    rw [← hh_pow]
    have h1 := (abs_lt.mp hM_riem).2
    dsimp only [ε] at h1
    linarith
  have h_div_p_vanish : ∀ x : Fin n → ℤ, x ≠ 0 → (∀ i : Fin n, (x i : ZMod p) = 0) →
      f (fun i => h * (x i : ℝ)) = 0 := by
    intro x hx_ne hx_mod
    have hne : ∃ i, x i ≠ 0 := by
      by_contra h0; push Not at h0; exact hx_ne (funext h0)
    obtain ⟨i, hi⟩ := hne
    have hdvd : (p : ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) p).mp (hx_mod i)
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun hq0 => hi (by simp [hq, hq0])
    have hq_abs : 1 ≤ |q| := Int.one_le_abs hq_ne
    have hx_abs : (p : ℝ) ≤ |(x i : ℝ)| := by
      rw [hq]; push_cast; rw [abs_mul, abs_of_pos hp_real_pos]
      exact le_mul_of_one_le_right hp_real_pos.le (by exact_mod_cast hq_abs)
    apply h_vanish
    refine ⟨i, ?_⟩
    rw [abs_mul, abs_of_pos hh_pos]
    calc (R : ℝ) ≤ (p : ℝ) * h := hp_R.le
      _ = h * (p : ℝ) := mul_comm _ _
      _ ≤ h * |(x i : ℝ)| := mul_le_mul_of_nonneg_left hx_abs hh_pos.le
  have h_inj : ∀ u : Fin (n - 1) → ZMod p, Function.Injective (sublatticeMatrix u).mulVec := by
    intro u k₁ k₂ heq
    have hdet : ((sublatticeMatrix u).map Int.cast : Matrix (Fin n) (Fin n) ℚ).det ≠ 0 := by
      have hmap : ((sublatticeMatrix u).map Int.cast : Matrix (Fin n) (Fin n) ℚ).det =
          ((sublatticeMatrix u).det : ℚ) := by
        change ((Int.castRingHom ℚ).mapMatrix (sublatticeMatrix u)).det = _
        rw [← RingHom.map_det]; rfl
      rw [hmap, sublatticeMatrix_det hn u]
      exact_mod_cast hp_pos.ne'
    have h_rat : (fun i => (k₁ i : ℚ)) = fun i => (k₂ i : ℚ) := by
      let A : Matrix (Fin n) (Fin n) ℚ := (sublatticeMatrix u).map Int.cast
      have h_mul : A.mulVec (fun i => (k₁ i : ℚ)) = A.mulVec (fun i => (k₂ i : ℚ)) := by
        ext i
        have := congr_fun heq i
        simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
        exact_mod_cast this
      have h_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
      calc (fun i => (k₁ i : ℚ)) = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec (fun i => (k₁ i : ℚ)) :=
            (Matrix.one_mulVec _).symm
        _ = (A⁻¹ * A).mulVec (fun i => (k₁ i : ℚ)) := by rw [h_inv_mul]
        _ = A⁻¹.mulVec (A.mulVec (fun i => (k₁ i : ℚ))) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = A⁻¹.mulVec (A.mulVec (fun i => (k₂ i : ℚ))) := by rw [h_mul]
        _ = (A⁻¹ * A).mulVec (fun i => (k₂ i : ℚ)) := Matrix.mulVec_mulVec _ _ _
        _ = fun i => (k₂ i : ℚ) := by rw [h_inv_mul, Matrix.one_mulVec]
    ext i
    exact_mod_cast congr_fun h_rat i
  have h_each_u : ∀ u : Fin (n - 1) → ZMod p,
      (∑' k : {k : Fin n → ℤ // k ≠ 0},
        f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ)))) =
      ∑ x ∈ (intBox n M).filter (· ≠ 0),
        (if ∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x
         then f (fun i => h * (x i : ℝ)) else 0) := by
    intro u
    classical
    have h_mulVec_eq : ∀ k : Fin n → ℤ,
        (unimodularMatrix u).mulVec (fun i => (k i : ℝ)) =
          fun i => h * (((sublatticeMatrix u).mulVec k i : ℤ) : ℝ) := by
      intro k
      ext i
      dsimp only [unimodularMatrix, h]
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      push_cast
      rfl
    simp_rw [h_mulVec_eq]
    let T_u : Finset (Fin n → ℤ) :=
      ((intBox n M).filter (· ≠ 0)).filter fun x => ∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x
    let g_u : T_u → {k : Fin n → ℤ // k ≠ 0} := fun x =>
      let hx := (Finset.mem_filter.mp x.2).2
      ⟨Classical.choose hx, fun hk0 => by
        have h0 := Classical.choose_spec hx
        rw [hk0, Matrix.mulVec_zero] at h0
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2 h0.symm⟩
    let S_u : Finset {k : Fin n → ℤ // k ≠ 0} := Finset.univ.image g_u
    rw [tsum_eq_sum (s := S_u)]
    · rw [Finset.sum_image]
      · have h_sum_T : ∑ x ∈ T_u, f (fun i => h * (x i : ℝ)) =
            ∑ x ∈ (intBox n M).filter (· ≠ 0),
              (if ∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x
               then f (fun i => h * (x i : ℝ)) else 0) := by
          dsimp only [T_u]
          rw [Finset.sum_filter]
        rw [← h_sum_T, ← Finset.sum_attach T_u]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [g_u]
        have hx := (Finset.mem_filter.mp x.2).2
        simp_rw [Classical.choose_spec hx]
      · intro x _ y _ heq
        apply Subtype.ext
        have hx := (Finset.mem_filter.mp x.2).2
        have hy := (Finset.mem_filter.mp y.2).2
        have h_cho : Classical.choose hx = Classical.choose hy := congr_arg Subtype.val heq
        rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, h_cho]
    · intro k hk
      by_contra h_ne0
      apply hk
      have h_mem_box : (sublatticeMatrix u).mulVec k.1 ∈ intBox n M := by
        by_contra h_not
        exact h_ne0 (hM_out _ h_not)
      have h_mem_ne0 : (sublatticeMatrix u).mulVec k.1 ≠ 0 := by
        intro h0
        apply k.2
        apply h_inj u
        rw [h0, Matrix.mulVec_zero]
      have h_mem_T : (sublatticeMatrix u).mulVec k.1 ∈ T_u :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h_mem_box, h_mem_ne0⟩, ⟨k.1, rfl⟩⟩
      rw [Finset.mem_image]
      refine ⟨⟨_, h_mem_T⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      apply h_inj u
      exact Classical.choose_spec (Finset.mem_filter.mp h_mem_T).2
  have h_avg_bound : (∑ u : Fin (n - 1) → ZMod p,
      ∑' k : {k : Fin n → ℤ // k ≠ 0},
        f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ)))) ≤
      (p : ℝ) ^ (n - 2) * ∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ)) := by
    simp_rw [h_each_u]
    rw [Finset.sum_comm]
    have h_each_x : ∀ x ∈ (intBox n M).filter (· ≠ 0),
        (∑ u : Fin (n - 1) → ZMod p,
          (if ∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x
           then f (fun i => h * (x i : ℝ)) else 0)) ≤
          (p : ℝ) ^ (n - 2) * f (fun i => h * (x i : ℝ)) := by
      intro x hx
      have hx_ne : x ≠ 0 := (Finset.mem_filter.mp hx).2
      by_cases h_div : ∀ i : Fin n, (x i : ZMod p) = 0
      · rw [h_div_p_vanish x hx_ne h_div]
        simp
      · push Not at h_div
        classical
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        gcongr
        · exact hf_nonneg _
        · exact_mod_cast count_sublattice_mem_le hn hp_prime h_div
    calc ∑ x ∈ (intBox n M).filter (· ≠ 0), ∑ u : Fin (n - 1) → ZMod p,
            (if ∃ k : Fin n → ℤ, (sublatticeMatrix u).mulVec k = x
             then f (fun i => h * (x i : ℝ)) else 0)
        ≤ ∑ x ∈ (intBox n M).filter (· ≠ 0), (p : ℝ) ^ (n - 2) * f (fun i => h * (x i : ℝ)) :=
          Finset.sum_le_sum h_each_x
      _ = (p : ℝ) ^ (n - 2) * ∑ x ∈ (intBox n M).filter (· ≠ 0), f (fun i => h * (x i : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (p : ℝ) ^ (n - 2) * ∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => hf_nonneg _)
            (by positivity)
  have h_sum_lt : (∑ u : Fin (n - 1) → ZMod p,
      ∑' k : {k : Fin n → ℤ // k ≠ 0},
        f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ)))) <
      (Fintype.card (Fin (n - 1) → ZMod p) : ℝ) * 1 := by
    have h_card_u : (Fintype.card (Fin (n - 1) → ZMod p) : ℝ) = (p : ℝ) ^ (n - 1) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      rfl
    rw [h_card_u, mul_one]
    have h_pow_eq : (p : ℝ) ^ (n - 2) = (p : ℝ) ^ (n - 1) * (1 / (p : ℝ)) := by
      have h_sub : n - 2 = n - 1 - 1 := by omega
      rw [h_sub, pow_sub₀ (p : ℝ) hp_real_pos.ne' (by omega : 1 ≤ n - 1), pow_one, mul_one_div,
        div_eq_mul_inv]
    calc (∑ u : Fin (n - 1) → ZMod p,
            ∑' k : {k : Fin n → ℤ // k ≠ 0},
              f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ))))
        ≤ (p : ℝ) ^ (n - 2) * ∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ)) := h_avg_bound
      _ = (p : ℝ) ^ (n - 1) * ((1 / (p : ℝ)) * ∑ x ∈ intBox n M, f (fun i => h * (x i : ℝ))) := by
          rw [h_pow_eq, mul_assoc]
      _ < (p : ℝ) ^ (n - 1) * 1 := mul_lt_mul_of_pos_left h_riem_lt (by positivity)
      _ = (p : ℝ) ^ (n - 1) := mul_one _
  have h_exists : ∃ u ∈ (Finset.univ : Finset (Fin (n - 1) → ZMod p)),
      (∑' k : {k : Fin n → ℤ // k ≠ 0},
        f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ)))) < 1 := by
    by_contra h_all
    push Not at h_all
    have h_ge : (Fintype.card (Fin (n - 1) → ZMod p) : ℝ) * 1 ≤
        ∑ u : Fin (n - 1) → ZMod p,
          ∑' k : {k : Fin n → ℤ // k ≠ 0},
            f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ))) := by
      calc (Fintype.card (Fin (n - 1) → ZMod p) : ℝ) * 1
          = ∑ _u : Fin (n - 1) → ZMod p, (1 : ℝ) := by simp
        _ ≤ ∑ u : Fin (n - 1) → ZMod p,
              ∑' k : {k : Fin n → ℤ // k ≠ 0},
                f ((unimodularMatrix u).mulVec (fun i => (k.1 i : ℝ))) :=
            Finset.sum_le_sum fun u hu => h_all u hu
    linarith
  obtain ⟨u, _, hu⟩ := h_exists
  exact ⟨unimodularMatrix u, unimodularMatrix_det hn hp_pos u, hu⟩

/-- **Minkowski-Hlawka Theorem** (compact set with `volume S < 1`):
For `n ≥ 2` and any compact set `S : Set (Fin n → ℝ)` with `volume S < 1`, there exists a
unimodular matrix `B : Matrix (Fin n) (Fin n) ℝ` (`B.det = 1`) such that the lattice
`B(ℤ^n)` contains no nonzero point of `S`. -/
theorem minkowski_hlawka {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n → ℝ)}
    (hS_comp : IsCompact S) (hS_vol : volume S < 1) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det = 1 ∧
      ∀ k : Fin n → ℤ, k ≠ 0 → B.mulVec (fun i => (k i : ℝ)) ∉ S := by
  by_cases hS_ne : S.Nonempty
  · obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall 0
    have hR_nonneg : 0 ≤ R := dist_nonneg.trans (hR hS_ne.some_mem)
    let f : ℕ → (Fin n → ℝ) → ℝ := fun m x =>
      max 0 (1 - Metric.infDist x S * ((m : ℝ) + 1))
    have hf_cont : ∀ m, Continuous (f m) := fun m =>
      continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt S).mul continuous_const))
    have hf_nonneg : ∀ m x, 0 ≤ f m x := fun m x => le_max_left _ _
    have hf_le1 : ∀ m x, f m x ≤ 1 := fun m x => by
      dsimp only [f]
      exact max_le (by norm_num) (sub_le_self 1 (mul_nonneg Metric.infDist_nonneg (by positivity)))
    have hf_supp_sub : ∀ m x, f m x ≠ 0 → x ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) := by
      intro m x hx
      have h_pos : 0 < 1 - Metric.infDist x S * ((m : ℝ) + 1) := by
        by_contra hle
        push Not at hle
        exact hx (max_eq_left hle)
      have h_inf_lt : Metric.infDist x S < 1 := by
        have h1 : Metric.infDist x S * ((m : ℝ) + 1) < 1 := by linarith
        have h2 : 1 ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
        nlinarith [Metric.infDist_nonneg (x := x) (s := S)]
      obtain ⟨s, hs, hxs⟩ := (Metric.infDist_lt_iff hS_ne).mp h_inf_lt
      have hs_ball : dist s 0 ≤ R := hR hs
      rw [Metric.mem_closedBall]
      exact (dist_triangle x s 0).trans (by linarith)
    have hf_supp : ∀ m, HasCompactSupport (f m) := fun m =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
        (fun x hx => hf_supp_sub m x (Function.mem_support.mp hx))
    let bound : (Fin n → ℝ) → ℝ :=
      (Metric.closedBall (0 : Fin n → ℝ) (R + 1)).indicator (fun _ => (1 : ℝ))
    have h_bound_int : Integrable bound volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Fin n → ℝ) (R + 1)).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have h_tend : Tendsto (fun m => ∫ x : Fin n → ℝ, f m x) atTop
        (nhds (∫ x : Fin n → ℝ, S.indicator (fun _ => (1 : ℝ)) x)) := by
      refine tendsto_integral_of_dominated_convergence bound
        (fun m => (hf_cont m).aestronglyMeasurable) h_bound_int ?_ ?_
      · intro m
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg m x)]
        by_cases hx : f m x = 0
        · rw [hx]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
        · dsimp only [bound]
          rw [Set.indicator_of_mem (hf_supp_sub m x hx)]
          exact hf_le1 m x
      · filter_upwards with x
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, Metric.infDist_zero_of_mem hx, zero_mul, sub_zero, f]
          norm_num
        · rw [Set.indicator_of_notMem hx]
          have h_pos : 0 < Metric.infDist x S := by
            by_contra hle
            push Not at hle
            have h0 : Metric.infDist x S = 0 := le_antisymm hle Metric.infDist_nonneg
            exact hx ((hS_comp.isClosed.mem_iff_infDist_zero hS_ne).mpr h0)
          obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist x S)
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm => ?_
          dsimp only [f]
          apply max_eq_left
          have h1 : 1 < Metric.infDist x S * ((m : ℝ) + 1) := by
            rw [div_lt_iff₀ h_pos] at hM
            have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
            nlinarith
          linarith
    have h_lim_lt : (∫ x : Fin n → ℝ, S.indicator (fun _ => (1 : ℝ)) x) < 1 := by
      rw [integral_indicator hS_comp.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
      exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using hS_vol)
    obtain ⟨m, hm⟩ := (tendsto_order.mp h_tend).2 1 h_lim_lt |>.exists
    obtain ⟨B, hB_det, hB_sum⟩ := hlawka_averaging hn (hf_cont m) (hf_supp m) (hf_nonneg m) hm
    refine ⟨B, hB_det, fun k hk h_mem => ?_⟩
    have h_f1 : f m (B.mulVec (fun i => (k i : ℝ))) = 1 := by
      dsimp only [f]
      rw [Metric.infDist_zero_of_mem h_mem, zero_mul, sub_zero]
      norm_num
    have h_summable : Summable (fun j : {j : Fin n → ℤ // j ≠ 0} =>
        f m (B.mulVec (fun i => (j.1 i : ℝ)))) := by
      have hB_unit : IsUnit B.det := by rw [hB_det]; exact isUnit_one
      let K_bnd : ℕ := Nat.ceil (∑ i : Fin n, ∑ j : Fin n, |B⁻¹ i j| * (R + 1)) + 1
      let S_fin : Finset {j : Fin n → ℤ // j ≠ 0} :=
        (intBox n K_bnd).subtype (· ≠ 0)
      refine summable_of_ne_finset_zero (s := S_fin) fun j hj => ?_
      by_contra h_ne0
      apply hj
      rw [Finset.mem_subtype, intBox, Fintype.mem_piFinset]
      intro i
      have hy_ball : B.mulVec (fun r => (j.1 r : ℝ)) ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) :=
        hf_supp_sub m _ h_ne0
      rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
      have h_inv : (fun r => (j.1 r : ℝ)) = B⁻¹.mulVec (B.mulVec (fun r => (j.1 r : ℝ))) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec]
      have hj_le : |(j.1 i : ℝ)| < (K_bnd : ℝ) := by
        have h_row : |(j.1 i : ℝ)| ≤ ∑ r : Fin n, |B⁻¹ i r| * (R + 1) := by
          rw [congr_fun h_inv i, Matrix.mulVec, dotProduct]
          calc |∑ r : Fin n, B⁻¹ i r * B.mulVec (fun s => (j.1 s : ℝ)) r|
              ≤ ∑ r : Fin n, |B⁻¹ i r * B.mulVec (fun s => (j.1 s : ℝ)) r| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ r : Fin n, |B⁻¹ i r| * |B.mulVec (fun s => (j.1 s : ℝ)) r| := by
                simp_rw [abs_mul]
            _ ≤ ∑ r : Fin n, |B⁻¹ i r| * (R + 1) := by
                refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact (norm_le_pi_norm (B.mulVec (fun s => (j.1 s : ℝ))) r).trans hy_ball
        have h_sum_le : (∑ r : Fin n, |B⁻¹ i r| * (R + 1)) ≤
            ∑ i' : Fin n, ∑ r : Fin n, |B⁻¹ i' r| * (R + 1) :=
          Finset.single_le_sum (f := fun i' : Fin n => ∑ r : Fin n, |B⁻¹ i' r| * (R + 1))
            (fun i' _ => Finset.sum_nonneg fun r _ => by positivity) (Finset.mem_univ i)
        have h_ceil : (∑ i' : Fin n, ∑ r : Fin n, |B⁻¹ i' r| * (R + 1)) ≤
            (Nat.ceil (∑ i' : Fin n, ∑ r : Fin n, |B⁻¹ i' r| * (R + 1)) : ℝ) :=
          Nat.le_ceil _
        dsimp only [K_bnd]; push_cast; linarith
      rw [abs_lt] at hj_le
      rw [Finset.mem_Ico]
      exact ⟨by exact_mod_cast hj_le.1.le, by exact_mod_cast hj_le.2⟩
    have h_le_sum : f m (B.mulVec (fun i => (k i : ℝ))) ≤
        ∑' j : {j : Fin n → ℤ // j ≠ 0}, f m (B.mulVec (fun i => (j.1 i : ℝ))) :=
      h_summable.le_tsum ⟨k, hk⟩ (fun j _ => hf_nonneg m _)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    exact ⟨1, Matrix.det_one, fun _ _ => Set.notMem_empty _⟩

/-- **Minkowski-Hlawka Theorem** (origin-symmetric compact set with `volume S < 2`):
For `n ≥ 2` and any origin-symmetric (`-S = S`) compact set `S : Set (Fin n → ℝ)` with
`volume S < 2`, there exists a unimodular matrix `B : Matrix (Fin n) (Fin n) ℝ` (`B.det = 1`)
such that `B(ℤ^n) ∩ S ⊆ {0}`. -/
theorem minkowski_hlawka_symmetric {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n → ℝ)}
    (hS_comp : IsCompact S) (hS_symm : ∀ x ∈ S, -x ∈ S)
    (hS_vol : volume S < 2) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det = 1 ∧
      ∀ k : Fin n → ℤ, k ≠ 0 → B.mulVec (fun i => (k i : ℝ)) ∉ S := by
  by_cases hS_ne : S.Nonempty
  · obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall 0
    have hR_nonneg : 0 ≤ R := dist_nonneg.trans (hR hS_ne.some_mem)
    let f : ℕ → (Fin n → ℝ) → ℝ := fun m x =>
      (1 / 2 : ℝ) * max 0 (1 - Metric.infDist x S * ((m : ℝ) + 1))
    have hf_cont : ∀ m, Continuous (f m) := fun m =>
      continuous_const.mul
        (continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt S).mul continuous_const)))
    have hf_nonneg : ∀ m x, 0 ≤ f m x := fun m x => mul_nonneg (by norm_num) (le_max_left _ _)
    have hf_le : ∀ m x, f m x ≤ 1 / 2 := fun m x => by
      dsimp only [f]
      have h1 : max 0 (1 - Metric.infDist x S * ((m : ℝ) + 1)) ≤ 1 :=
        max_le (by norm_num) (sub_le_self 1 (mul_nonneg Metric.infDist_nonneg (by positivity)))
      linarith
    have hf_supp_sub : ∀ m x, f m x ≠ 0 → x ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) := by
      intro m x hx
      have h_pos : 0 < 1 - Metric.infDist x S * ((m : ℝ) + 1) := by
        by_contra hle
        push Not at hle
        apply hx
        dsimp only [f]
        rw [max_eq_left hle, mul_zero]
      have h_inf_lt : Metric.infDist x S < 1 := by
        have h1 : Metric.infDist x S * ((m : ℝ) + 1) < 1 := by linarith
        have h2 : 1 ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
        nlinarith [Metric.infDist_nonneg (x := x) (s := S)]
      obtain ⟨s, hs, hxs⟩ := (Metric.infDist_lt_iff hS_ne).mp h_inf_lt
      have hs_ball : dist s 0 ≤ R := hR hs
      rw [Metric.mem_closedBall]
      exact (dist_triangle x s 0).trans (by linarith)
    have hf_supp : ∀ m, HasCompactSupport (f m) := fun m =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
        (fun x hx => hf_supp_sub m x (Function.mem_support.mp hx))
    let bound : (Fin n → ℝ) → ℝ :=
      (Metric.closedBall (0 : Fin n → ℝ) (R + 1)).indicator (fun _ => (1 / 2 : ℝ))
    have h_bound_int : Integrable bound volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Fin n → ℝ) (R + 1)).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have h_tend : Tendsto (fun m => ∫ x : Fin n → ℝ, f m x) atTop
        (nhds (∫ x : Fin n → ℝ, S.indicator (fun _ => (1 / 2 : ℝ)) x)) := by
      refine tendsto_integral_of_dominated_convergence bound
        (fun m => (hf_cont m).aestronglyMeasurable) h_bound_int ?_ ?_
      · intro m
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg m x)]
        by_cases hx : f m x = 0
        · rw [hx]; exact Set.indicator_nonneg (fun _ _ => by norm_num) x
        · dsimp only [bound]
          rw [Set.indicator_of_mem (hf_supp_sub m x hx)]
          exact hf_le m x
      · filter_upwards with x
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, Metric.infDist_zero_of_mem hx, zero_mul, sub_zero, f]
          norm_num
        · rw [Set.indicator_of_notMem hx]
          have h_pos : 0 < Metric.infDist x S := by
            by_contra hle
            push Not at hle
            have h0 : Metric.infDist x S = 0 := le_antisymm hle Metric.infDist_nonneg
            exact hx ((hS_comp.isClosed.mem_iff_infDist_zero hS_ne).mpr h0)
          obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist x S)
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm => ?_
          dsimp only [f]
          rw [max_eq_left, mul_zero]
          have h1 : 1 < Metric.infDist x S * ((m : ℝ) + 1) := by
            rw [div_lt_iff₀ h_pos] at hM
            have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
            nlinarith
          linarith
    have h_lim_lt : (∫ x : Fin n → ℝ, S.indicator (fun _ => (1 / 2 : ℝ)) x) < 1 := by
      rw [integral_indicator hS_comp.measurableSet, setIntegral_const, smul_eq_mul, Measure.real]
      have h_vol_real : (volume S).toReal < 2 :=
        ENNReal.toReal_lt_of_lt_ofReal (by simpa using hS_vol)
      linarith
    obtain ⟨m, hm⟩ := (tendsto_order.mp h_tend).2 1 h_lim_lt |>.exists
    obtain ⟨B, hB_det, hB_sum⟩ := hlawka_averaging hn (hf_cont m) (hf_supp m) (hf_nonneg m) hm
    refine ⟨B, hB_det, fun k hk h_mem => ?_⟩
    have h_neg_mem : B.mulVec (fun i => ((-k) i : ℝ)) ∈ S := by
      have h_eq : B.mulVec (fun i => ((-k) i : ℝ)) = -B.mulVec (fun i => (k i : ℝ)) := by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
      rw [h_eq]
      exact hS_symm _ h_mem
    have h_f1 : f m (B.mulVec (fun i => (k i : ℝ))) = 1 / 2 := by
      dsimp only [f]
      rw [Metric.infDist_zero_of_mem h_mem, zero_mul, sub_zero]
      norm_num
    have h_f2 : f m (B.mulVec (fun i => ((-k) i : ℝ))) = 1 / 2 := by
      dsimp only [f]
      rw [Metric.infDist_zero_of_mem h_neg_mem, zero_mul, sub_zero]
      norm_num
    have h_summable : Summable (fun j : {j : Fin n → ℤ // j ≠ 0} =>
        f m (B.mulVec (fun i => (j.1 i : ℝ)))) := by
      have hB_unit : IsUnit B.det := by rw [hB_det]; exact isUnit_one
      let K_bnd : ℕ := Nat.ceil (∑ i : Fin n, ∑ j : Fin n, |B⁻¹ i j| * (R + 1)) + 1
      let S_fin : Finset {j : Fin n → ℤ // j ≠ 0} :=
        (intBox n K_bnd).subtype (· ≠ 0)
      refine summable_of_ne_finset_zero (s := S_fin) fun j hj => ?_
      by_contra h_ne0
      apply hj
      rw [Finset.mem_subtype, intBox, Fintype.mem_piFinset]
      intro i
      have hy_ball : B.mulVec (fun r => (j.1 r : ℝ)) ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) :=
        hf_supp_sub m _ h_ne0
      rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
      have h_inv : (fun r => (j.1 r : ℝ)) = B⁻¹.mulVec (B.mulVec (fun r => (j.1 r : ℝ))) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec]
      have hj_le : |(j.1 i : ℝ)| < (K_bnd : ℝ) := by
        have h_row : |(j.1 i : ℝ)| ≤ ∑ r : Fin n, |B⁻¹ i r| * (R + 1) := by
          rw [congr_fun h_inv i, Matrix.mulVec, dotProduct]
          calc |∑ r : Fin n, B⁻¹ i r * B.mulVec (fun s => (j.1 s : ℝ)) r|
              ≤ ∑ r : Fin n, |B⁻¹ i r * B.mulVec (fun s => (j.1 s : ℝ)) r| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ r : Fin n, |B⁻¹ i r| * |B.mulVec (fun s => (j.1 s : ℝ)) r| := by
                simp_rw [abs_mul]
            _ ≤ ∑ r : Fin n, |B⁻¹ i r| * (R + 1) := by
                refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact (norm_le_pi_norm (B.mulVec (fun s => (j.1 s : ℝ))) r).trans hy_ball
        have h_sum_le : (∑ r : Fin n, |B⁻¹ i r| * (R + 1)) ≤
            ∑ i' : Fin n, ∑ r : Fin n, |B⁻¹ i' r| * (R + 1) :=
          Finset.single_le_sum (f := fun i' : Fin n => ∑ r : Fin n, |B⁻¹ i' r| * (R + 1))
            (fun i' _ => Finset.sum_nonneg fun r _ => by positivity) (Finset.mem_univ i)
        have h_ceil : (∑ i' : Fin n, ∑ r : Fin n, |B⁻¹ i' r| * (R + 1)) ≤
            (Nat.ceil (∑ i' : Fin n, ∑ r : Fin n, |B⁻¹ i' r| * (R + 1)) : ℝ) :=
          Nat.le_ceil _
        dsimp only [K_bnd]; push_cast; linarith
      rw [abs_lt] at hj_le
      rw [Finset.mem_Ico]
      exact ⟨by exact_mod_cast hj_le.1.le, by exact_mod_cast hj_le.2⟩
    have h_pair_ne : (⟨k, hk⟩ : {j : Fin n → ℤ // j ≠ 0}) ≠ ⟨-k, neg_ne_zero.mpr hk⟩ := by
      intro heq
      have h_eq : k = -k := congr_arg Subtype.val heq
      have hk0 : k = 0 := by
        ext i
        have hi := congr_fun h_eq i
        simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
        linarith
      exact hk hk0
    have h_sum_pair :
        f m (B.mulVec (fun i => (k i : ℝ))) + f m (B.mulVec (fun i => ((-k) i : ℝ))) ≤
          ∑' j : {j : Fin n → ℤ // j ≠ 0}, f m (B.mulVec (fun i => (j.1 i : ℝ))) := by
      let P : Finset {j : Fin n → ℤ // j ≠ 0} := {⟨k, hk⟩, ⟨-k, neg_ne_zero.mpr hk⟩}
      have h_le := h_summable.sum_le_tsum P (fun j _ => hf_nonneg m _)
      rw [Finset.sum_pair h_pair_ne] at h_le
      exact h_le
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    exact ⟨1, Matrix.det_one, fun _ _ => Set.notMem_empty _⟩

end Hlawka

end MinkowskiHlawka
