module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Brunn–Minkowski Theorem (Xerj Math Q3915398)

This file formalizes the Brunn–Minkowski inequality in `Fin n → ℝ` and
`EuclideanSpace ℝ (Fin n)` via the classic Hadwiger–Ohmann (1956) proof:

1. **Single coordinate boxes (`brunn_minkowski_box`)**: Proved directly from AM-GM
   (`Real.geom_mean_le_arith_mean_weighted`).
2. **Finite unions of pairwise disjoint open boxes (`brunn_minkowski_boxes`)**: Proved by
   strong induction on the total number of boxes via coordinate hyperplane slicing and
   the Intermediate Value Theorem.
3. **Compact sets (`brunn_minkowski_compact`, `brunn_minkowski_compact_ennreal`)**:
   Proved by dyadic cube approximation and continuity of measure from above.
4. **Measurable sets (`brunn_minkowski_measurable`, `brunn_minkowski_measurable_ennreal`)**:
   Proved from the compact case by inner regularity of Lebesgue measure.
5. **Euclidean space (`brunn_minkowski_euclidean_compact`, `brunn_minkowski_euclidean`)**:
   Transferred to `EuclideanSpace ℝ (Fin n)` via `EuclideanSpace.volume_preserving_measurableEquiv`.
-/

open MeasureTheory Finset Filter Topology
open scoped Pointwise ENNReal

public section

namespace BrunnMinkowski

/-- An open coordinate box `∏ i, (lo i, hi i)` in `Fin n → ℝ`. -/
structure Box (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  lt : ∀ i, lo i < hi i

namespace Box

/-- The underlying open subset of `Fin n → ℝ`. -/
def toSet {n : ℕ} (B : Box n) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Ioo (B.lo i) (B.hi i)

/-- The Lebesgue volume of a box as a positive real number. -/
def vol {n : ℕ} (B : Box n) : ℝ :=
  ∏ i : Fin n, (B.hi i - B.lo i)

lemma vol_pos {n : ℕ} (B : Box n) : 0 < B.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (B.lt i)

lemma measurableSet_toSet {n : ℕ} (B : Box n) : MeasurableSet B.toSet :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma volume_toSet {n : ℕ} (B : Box n) :
    volume B.toSet = ENNReal.ofReal B.vol := by
  unfold toSet vol
  rw [Real.volume_pi_Ioo]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (B.lt i).le]

lemma volume_toSet_toReal {n : ℕ} (B : Box n) :
    (volume B.toSet).toReal = B.vol := by
  rw [volume_toSet, ENNReal.toReal_ofReal (vol_pos B).le]

lemma volume_toSet_ne_top {n : ℕ} (B : Box n) : volume B.toSet ≠ ⊤ := by
  rw [volume_toSet]; exact ENNReal.ofReal_ne_top

/-- Minkowski sum of two boxes. -/
def add {n : ℕ} (A B : Box n) : Box n where
  lo i := A.lo i + B.lo i
  hi i := A.hi i + B.hi i
  lt i := add_lt_add (A.lt i) (B.lt i)

lemma add_toSet_subset {n : ℕ} (A B : Box n) :
    (A.add B).toSet ⊆ A.toSet + B.toSet := by
  intro x hx
  simp only [toSet, add, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hx
  -- Write `x i = (A.lo i + t i * (A.hi i - A.lo i)) + (B.lo i + t i * (B.hi i - B.lo i))`
  let t : Fin n → ℝ := fun i =>
    (x i - (A.lo i + B.lo i)) / ((A.hi i - A.lo i) + (B.hi i - B.lo i))
  have ht : ∀ i, 0 < t i ∧ t i < 1 := fun i => by
    have hden : 0 < (A.hi i - A.lo i) + (B.hi i - B.lo i) :=
      add_pos (sub_pos.mpr (A.lt i)) (sub_pos.mpr (B.lt i))
    have h1 := (hx i).1
    have h2 := (hx i).2
    refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  refine ⟨fun i => A.lo i + t i * (A.hi i - A.lo i), ?_,
          fun i => B.lo i + t i * (B.hi i - B.lo i), ?_, ?_⟩
  · intro i _
    have hlen : 0 < A.hi i - A.lo i := sub_pos.mpr (A.lt i)
    exact ⟨by nlinarith [(ht i).1], by nlinarith [(ht i).2]⟩
  · intro i _
    have hlen : 0 < B.hi i - B.lo i := sub_pos.mpr (B.lt i)
    exact ⟨by nlinarith [(ht i).1], by nlinarith [(ht i).2]⟩
  · ext i
    have hden : (A.hi i - A.lo i) + (B.hi i - B.lo i) ≠ 0 :=
      (add_pos (sub_pos.mpr (A.lt i)) (sub_pos.mpr (B.lt i))).ne'
    dsimp [t]
    field_simp [hden]
    ring

/-- Left slice of box `B` along hyperplane `x j = c` when `B.lo j < c`. -/
def sliceLeft {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) (h : B.lo j < c) : Box n where
  lo := B.lo
  hi := Function.update B.hi j (min (B.hi j) c)
  lt i := by
    by_cases hij : i = j
    · subst hij; simp [lt_min (B.lt i) h]
    · simp [Function.update_of_ne hij, B.lt i]

/-- Right slice of box `B` along hyperplane `x j = c` when `c < B.hi j`. -/
def sliceRight {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) (h : c < B.hi j) : Box n where
  lo := Function.update B.lo j (max (B.lo j) c)
  hi := B.hi
  lt i := by
    by_cases hij : i = j
    · subst hij; simp [max_lt (B.lt i) h]
    · simp [Function.update_of_ne hij, B.lt i]

lemma sliceLeft_toSet_subset {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) (h : B.lo j < c) :
    (B.sliceLeft j c h).toSet ⊆ B.toSet ∩ {x | x j < c} := by
  intro x hx
  simp only [toSet, sliceLeft, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hx
  refine ⟨fun i _ => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hi := hx i
      simp only [Function.update_self] at hi
      exact ⟨hi.1, lt_of_lt_of_le hi.2 (min_le_left _ _)⟩
    · have hi := hx i
      simpa [Function.update_of_ne hij] using hi
  · have hj := hx j
    simp only [Function.update_self] at hj
    exact lt_of_lt_of_le hj.2 (min_le_right _ _)

lemma sliceRight_toSet_subset {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) (h : c < B.hi j) :
    (B.sliceRight j c h).toSet ⊆ B.toSet ∩ {x | c < x j} := by
  intro x hx
  simp only [toSet, sliceRight, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hx
  refine ⟨fun i _ => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hi := hx i
      simp only [Function.update_self] at hi
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hi.1, hi.2⟩
    · have hi := hx i
      simpa [Function.update_of_ne hij] using hi
  · have hj := hx j
    simp only [Function.update_self] at hj
    exact lt_of_le_of_lt (le_max_right _ _) hj.1

/-- Left-slice volume of a box at coordinate `j` and threshold `c`, defined for all `c : ℝ`. -/
def leftVol {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i)) * max 0 (min (B.hi j) c - B.lo j)

/-- Right-slice volume of a box at coordinate `j` and threshold `c`, defined for all `c : ℝ`. -/
def rightVol {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i)) * max 0 (B.hi j - max (B.lo j) c)

lemma leftVol_eq_sliceLeft {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) (h : B.lo j < c) :
    (B.sliceLeft j c h).vol = B.leftVol j c := by
  unfold vol sliceLeft leftVol
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · simp only [Function.update_self]
    rw [max_eq_right (sub_nonneg.mpr (le_min (B.lt j).le h.le))]

lemma rightVol_eq_sliceRight {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) (h : c < B.hi j) :
    (B.sliceRight j c h).vol = B.rightVol j c := by
  unfold vol sliceRight rightVol
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · simp only [Function.update_self]
    rw [max_eq_right (sub_nonneg.mpr (max_le (B.lt j).le h.le))]

lemma leftVol_add_rightVol {n : ℕ} (B : Box n) (j : Fin n) (c : ℝ) :
    B.leftVol j c + B.rightVol j c = B.vol := by
  unfold leftVol rightVol vol
  rw [← mul_add, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  congr 1
  have hlt := B.lt j
  by_cases h1 : c ≤ B.lo j
  · rw [min_eq_right (h1.trans hlt.le), max_eq_left (by linarith),
        max_eq_left h1, max_eq_right (by linarith)]
    ring
  · push Not at h1
    by_cases h2 : c ≤ B.hi j
    · rw [min_eq_right h2, max_eq_right (by linarith),
          max_eq_right h1.le, max_eq_right (by linarith)]
      ring
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by linarith),
          max_eq_right h1.le, max_eq_left (by linarith)]
      ring

end Box

/-! ### Step 1: Brunn–Minkowski for two single boxes (AM-GM) -/

/-- **Brunn–Minkowski inequality for two coordinate boxes** (via AM-GM). -/
theorem brunn_minkowski_box {n : ℕ} (hn : 0 < n) (A B : Box n) :
    A.vol ^ ((1 : ℝ) / n) + B.vol ^ ((1 : ℝ) / n) ≤ (A.add B).vol ^ ((1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hApos : 0 < A.vol := A.vol_pos
  have hBpos : 0 < B.vol := B.vol_pos
  have hABpos : 0 < (A.add B).vol := (A.add B).vol_pos
  have hw_sum : ∑ _i : Fin n, ((1 : ℝ) / n) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (1 : ℝ) / n := fun _ _ => by
    positivity
  let a : Fin n → ℝ := fun i => A.hi i - A.lo i
  let b : Fin n → ℝ := fun i => B.hi i - B.lo i
  have ha_pos : ∀ i, 0 < a i := fun i => sub_pos.mpr (A.lt i)
  have hb_pos : ∀ i, 0 < b i := fun i => sub_pos.mpr (B.lt i)
  have hAB_eq : (A.add B).vol = ∏ i : Fin n, (a i + b i) := by
    unfold Box.vol Box.add
    apply Finset.prod_congr rfl
    intro i _; dsimp [a, b]; ring
  have ham1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / n)
    (fun i => a i / (a i + b i)) hw_nn hw_sum
    (fun i _ => div_nonneg (ha_pos i).le (add_pos (ha_pos i) (hb_pos i)).le)
  have ham2 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / n)
    (fun i => b i / (a i + b i)) hw_nn hw_sum
    (fun i _ => div_nonneg (hb_pos i).le (add_pos (ha_pos i) (hb_pos i)).le)
  have hfin_rpow : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ) (p : ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
    intro s f p hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.mul_rpow (hf i (Finset.mem_cons_self ..))
          (Finset.prod_nonneg fun k hk => hf k (Finset.mem_cons_of_mem hk)),
        ih fun k hk => hf k (Finset.mem_cons_of_mem hk)]
  have hprod1 : ∏ i : Fin n, (a i / (a i + b i)) ^ ((1 : ℝ) / n) =
      (A.vol / (A.add B).vol) ^ ((1 : ℝ) / n) := by
    rw [← hfin_rpow Finset.univ _ _ (fun i _ => div_nonneg (ha_pos i).le (add_pos (ha_pos i) (hb_pos i)).le)]
    rw [Finset.prod_div_distrib, ← hAB_eq]
    rfl
  have hprod2 : ∏ i : Fin n, (b i / (a i + b i)) ^ ((1 : ℝ) / n) =
      (B.vol / (A.add B).vol) ^ ((1 : ℝ) / n) := by
    rw [← hfin_rpow Finset.univ _ _ (fun i _ => div_nonneg (hb_pos i).le (add_pos (ha_pos i) (hb_pos i)).le)]
    rw [Finset.prod_div_distrib, ← hAB_eq]
    rfl
  rw [hprod1, Real.div_rpow hApos.le hABpos.le] at ham1
  rw [hprod2, Real.div_rpow hBpos.le hABpos.le] at ham2
  have hsum_rhs :
      (∑ i : Fin n, (1 : ℝ) / n * (a i / (a i + b i))) +
      (∑ i : Fin n, (1 : ℝ) / n * (b i / (a i + b i))) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin n,
        (1 : ℝ) / n * (a i / (a i + b i)) + (1 : ℝ) / n * (b i / (a i + b i)) = (1 : ℝ) / n := by
      intro i
      have hne : a i + b i ≠ 0 := (add_pos (ha_pos i) (hb_pos i)).ne'
      field_simp [hne]
    simp_rw [hterm]
    exact hw_sum
  have hdiv_le :
      (A.vol ^ ((1 : ℝ) / n) + B.vol ^ ((1 : ℝ) / n)) / (A.add B).vol ^ ((1 : ℝ) / n) ≤ 1 := by
    rw [add_div]
    linarith
  have hrpow_pos : 0 < (A.add B).vol ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hABpos _
  exact (div_le_one hrpow_pos).mp hdiv_le

/-! ### Step 2: Finite unions of pairwise disjoint open boxes (Hadwiger–Ohmann) -/

/-- The union of a finite list of open boxes in `Fin n → ℝ`. -/
def boxListSet {n : ℕ} (L : List (Box n)) : Set (Fin n → ℝ) :=
  ⋃ B ∈ L, B.toSet

/-- Total volume of a list of pairwise disjoint boxes. -/
def boxListVol {n : ℕ} (L : List (Box n)) : ℝ :=
  (L.map Box.vol).sum

private lemma boxListVol_pos {n : ℕ} {L : List (Box n)} (hL : L ≠ []) :
    0 < boxListVol L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons B rest =>
    unfold boxListVol
    simp only [List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (rest.map Box.vol).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨C, _, rfl⟩
        exact C.vol_pos.le
    linarith [B.vol_pos]

private lemma volume_boxListSet {n : ℕ} (L : List (Box n))
    (hdisj : L.Pairwise (fun P Q => Disjoint P.toSet Q.toSet)) :
    volume (boxListSet L) = ENNReal.ofReal (boxListVol L) := by
  induction L with
  | nil =>
    simp [boxListSet, boxListVol]
  | cons B rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hset : boxListSet (B :: rest) = B.toSet ∪ boxListSet rest := by
      ext x; simp [boxListSet]
    have hd : Disjoint B.toSet (boxListSet rest) := by
      rw [Set.disjoint_left]
      intro x hxB hxR
      simp only [boxListSet, Set.mem_iUnion] at hxR
      rcases hxR with ⟨Q, hQ, hxQ⟩
      exact Set.disjoint_left.mp (hdisj.1 Q hQ) hxB hxQ
    have hmeas : MeasurableSet (boxListSet rest) := by
      have hgen : ∀ M : List (Box n), MeasurableSet (boxListSet M) := by
        intro M
        induction M with
        | nil => simp [boxListSet]
        | cons C cs ihC =>
          have : boxListSet (C :: cs) = C.toSet ∪ boxListSet cs := by ext x; simp [boxListSet]
          rw [this]
          exact C.measurableSet_toSet.union ihC
      exact hgen rest
    rw [hset, measure_union hd hmeas, B.volume_toSet, ih hdisj.2]
    have hrest_nn : 0 ≤ boxListVol rest :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨C, _, rfl⟩
        exact C.vol_pos.le
    rw [← ENNReal.ofReal_add B.vol_pos.le hrest_nn]
    simp [boxListVol]

/-- Slice a list of boxes to the left of hyperplane `x j = c`. -/
private noncomputable def sliceListLeft {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    List (Box n) :=
  L.filterMap fun B => if h : B.lo j < c then some (B.sliceLeft j c h) else none

/-- Slice a list of boxes to the right of hyperplane `x j = c`. -/
private noncomputable def sliceListRight {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    List (Box n) :=
  L.filterMap fun B => if h : c < B.hi j then some (B.sliceRight j c h) else none

private lemma sliceListLeft_length_le {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    (sliceListLeft L j c).length ≤ L.length := by
  induction L with
  | nil => simp [sliceListLeft]
  | cons B rest ih =>
    unfold sliceListLeft at ih ⊢
    by_cases h : B.lo j < c <;> simp [h] <;> omega

private lemma sliceListRight_length_le {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    (sliceListRight L j c).length ≤ L.length := by
  induction L with
  | nil => simp [sliceListRight]
  | cons B rest ih =>
    unfold sliceListRight at ih ⊢
    by_cases h : c < B.hi j <;> simp [h] <;> omega

private lemma sliceListLeft_pairwise {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ)
    (hdisj : L.Pairwise (fun P Q => Disjoint P.toSet Q.toSet)) :
    (sliceListLeft L j c).Pairwise (fun P Q => Disjoint P.toSet Q.toSet) := by
  induction L with
  | nil => simp [sliceListLeft]
  | cons B rest ih =>
    rw [List.pairwise_cons] at hdisj
    unfold sliceListLeft at ih ⊢
    by_cases h : B.lo j < c
    · simp only [List.filterMap_cons, h, dite_true]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hdisj.2⟩
      intro Q hQ
      rcases List.mem_filterMap.mp hQ with ⟨R, hR, hRQ⟩
      split_ifs at hRQ with hRlt
      injection hRQ with hRQ
      subst hRQ
      exact (hdisj.1 R hR).mono
        ((B.sliceLeft_toSet_subset j c h).trans Set.inter_subset_left)
        ((R.sliceLeft_toSet_subset j c hRlt).trans Set.inter_subset_left)
    · simp only [List.filterMap_cons, h, dite_false]
      exact ih hdisj.2

private lemma sliceListRight_pairwise {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ)
    (hdisj : L.Pairwise (fun P Q => Disjoint P.toSet Q.toSet)) :
    (sliceListRight L j c).Pairwise (fun P Q => Disjoint P.toSet Q.toSet) := by
  induction L with
  | nil => simp [sliceListRight]
  | cons B rest ih =>
    rw [List.pairwise_cons] at hdisj
    unfold sliceListRight at ih ⊢
    by_cases h : c < B.hi j
    · simp only [List.filterMap_cons, h, dite_true]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hdisj.2⟩
      intro Q hQ
      rcases List.mem_filterMap.mp hQ with ⟨R, hR, hRQ⟩
      split_ifs at hRQ with hRlt
      injection hRQ with hRQ
      subst hRQ
      exact (hdisj.1 R hR).mono
        ((B.sliceRight_toSet_subset j c h).trans Set.inter_subset_left)
        ((R.sliceRight_toSet_subset j c hRlt).trans Set.inter_subset_left)
    · simp only [List.filterMap_cons, h, dite_false]
      exact ih hdisj.2

private lemma sliceListLeft_set_subset {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    boxListSet (sliceListLeft L j c) ⊆ boxListSet L ∩ {x | x j < c} := by
  intro x hx
  simp only [boxListSet, Set.mem_iUnion] at hx
  rcases hx with ⟨P, hP, hxP⟩
  rcases List.mem_filterMap.mp hP with ⟨B, hB, hBP⟩
  split_ifs at hBP with hBlt
  injection hBP with hBP
  subst hBP
  have hsub := B.sliceLeft_toSet_subset j c hBlt hxP
  exact ⟨Set.mem_iUnion₂.mpr ⟨B, hB, hsub.1⟩, hsub.2⟩

private lemma sliceListRight_set_subset {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    boxListSet (sliceListRight L j c) ⊆ boxListSet L ∩ {x | c < x j} := by
  intro x hx
  simp only [boxListSet, Set.mem_iUnion] at hx
  rcases hx with ⟨P, hP, hxP⟩
  rcases List.mem_filterMap.mp hP with ⟨B, hB, hBP⟩
  split_ifs at hBP with hBlt
  injection hBP with hBP
  subst hBP
  have hsub := B.sliceRight_toSet_subset j c hBlt hxP
  exact ⟨Set.mem_iUnion₂.mpr ⟨B, hB, hsub.1⟩, hsub.2⟩

private lemma sliceListLeft_vol {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    boxListVol (sliceListLeft L j c) = (L.map fun B => B.leftVol j c).sum := by
  induction L with
  | nil => simp [sliceListLeft, boxListVol]
  | cons B rest ih =>
    unfold sliceListLeft boxListVol at ih ⊢
    by_cases h : B.lo j < c
    · simp only [List.filterMap_cons, h, dite_true, List.map_cons, List.sum_cons,
        B.leftVol_eq_sliceLeft j c h, ih]
    · simp only [List.filterMap_cons, h, dite_false, List.map_cons, List.sum_cons]
      have h0 : B.leftVol j c = 0 := by
        unfold Box.leftVol
        have hle : c ≤ B.lo j := not_lt.mp h
        rw [min_eq_right (hle.trans (B.lt j).le), max_eq_left (by linarith), mul_zero]
      rw [h0, zero_add, ih]

private lemma sliceListRight_vol {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    boxListVol (sliceListRight L j c) = (L.map fun B => B.rightVol j c).sum := by
  induction L with
  | nil => simp [sliceListRight, boxListVol]
  | cons B rest ih =>
    unfold sliceListRight boxListVol at ih ⊢
    by_cases h : c < B.hi j
    · simp only [List.filterMap_cons, h, dite_true, List.map_cons, List.sum_cons,
        B.rightVol_eq_sliceRight j c h, ih]
    · simp only [List.filterMap_cons, h, dite_false, List.map_cons, List.sum_cons]
      have h0 : B.rightVol j c = 0 := by
        unfold Box.rightVol
        have hle : B.hi j ≤ c := not_lt.mp h
        rw [max_eq_right ((B.lt j).le.trans hle), max_eq_left (by linarith), mul_zero]
      rw [h0, zero_add, ih]

private lemma sliceList_vol_add {n : ℕ} (L : List (Box n)) (j : Fin n) (c : ℝ) :
    boxListVol (sliceListLeft L j c) + boxListVol (sliceListRight L j c) = boxListVol L := by
  rw [sliceListLeft_vol, sliceListRight_vol]
  induction L with
  | nil => simp [boxListVol]
  | cons B rest ih =>
    simp only [List.map_cons, List.sum_cons, boxListVol] at ih ⊢
    linarith [B.leftVol_add_rightVol j c]

/-- Two disjoint open boxes are separated by some coordinate hyperplane `x j = c`. -/
private lemma exists_separating_hyperplane {n : ℕ} {P Q : Box n}
    (hdisj : Disjoint P.toSet Q.toSet) :
    ∃ j : Fin n, ∃ c : ℝ,
      (P.hi j ≤ c ∧ c ≤ Q.lo j) ∨ (Q.hi j ≤ c ∧ c ≤ P.lo j) := by
  by_contra h
  push Not at h
  have hmid : ∀ i : Fin n, max (P.lo i) (Q.lo i) < min (P.hi i) (Q.hi i) := by
    intro i
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨P.lt i, ?_⟩, ⟨?_, Q.lt i⟩⟩
    · exact (h i (Q.hi i)).2 le_rfl
    · exact (h i (P.hi i)).1 le_rfl
  let x : Fin n → ℝ := fun i => (max (P.lo i) (Q.lo i) + min (P.hi i) (Q.hi i)) / 2
  have hxP : x ∈ P.toSet := fun i _ => by
    have hm := hmid i
    have h1 : P.lo i ≤ max (P.lo i) (Q.lo i) := le_max_left _ _
    have h2 : min (P.hi i) (Q.hi i) ≤ P.hi i := min_le_left _ _
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hxQ : x ∈ Q.toSet := fun i _ => by
    have hm := hmid i
    have h1 : Q.lo i ≤ max (P.lo i) (Q.lo i) := le_max_right _ _
    have h2 : min (P.hi i) (Q.hi i) ≤ Q.hi i := min_le_right _ _
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  exact Set.disjoint_left.mp hdisj hxP hxQ

/-- **Hadwiger–Ohmann theorem**: Brunn–Minkowski inequality for finite unions of pairwise
disjoint open boxes in `Fin n → ℝ`. -/
theorem brunn_minkowski_boxList {n : ℕ} (hn : 0 < n) :
    ∀ {L₁ L₂ : List (Box n)},
      L₁ ≠ [] → L₂ ≠ [] →
      L₁.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) →
      L₂.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) →
      ENNReal.ofReal ((boxListVol L₁ ^ ((1 : ℝ) / n) + boxListVol L₂ ^ ((1 : ℝ) / n)) ^ n) ≤
        volume (boxListSet L₁ + boxListSet L₂) := by
  intro L₁ L₂
  generalize hk : L₁.length + L₂.length = k
  induction k using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind k ih =>
    intro hL₁ hL₂ hdisj₁ hdisj₂
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    -- Base case: both lists have length 1
    by_cases hlen : L₁.length ≤ 1 ∧ L₂.length ≤ 1
    · cases L₁ with
      | nil => exact absurd rfl hL₁
      | cons A r₁ =>
        cases r₁ with
        | cons _ _ => simp at hlen
        | nil =>
          cases L₂ with
          | nil => exact absurd rfl hL₂
          | cons B r₂ =>
            cases r₂ with
            | cons _ _ => simp at hlen
            | nil =>
              have hA : boxListVol [A] = A.vol := by simp [boxListVol]
              have hB : boxListVol [B] = B.vol := by simp [boxListVol]
              have hset : boxListSet [A] + boxListSet [B] = A.toSet + B.toSet := by
                simp [boxListSet]
              rw [hA, hB, hset]
              have hbm := brunn_minkowski_box hn A B
              have hpow : (A.vol ^ ((1 : ℝ) / n) + B.vol ^ ((1 : ℝ) / n)) ^ n ≤ (A.add B).vol := by
                have h1 : (A.vol ^ ((1 : ℝ) / n) + B.vol ^ ((1 : ℝ) / n)) ^ n ≤
                    ((A.add B).vol ^ ((1 : ℝ) / n)) ^ n :=
                  pow_le_pow_left₀ (by have := A.vol_pos; have := B.vol_pos; positivity) hbm n
                have h2 : ((A.add B).vol ^ ((1 : ℝ) / n)) ^ n = (A.add B).vol := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (A.add B).vol_pos.le]
                  simp [hn_pos.ne']
                linarith
              calc ENNReal.ofReal ((A.vol ^ ((1 : ℝ) / n) + B.vol ^ ((1 : ℝ) / n)) ^ n)
                  ≤ ENNReal.ofReal (A.add B).vol := ENNReal.ofReal_le_ofReal hpow
                _ = volume (A.add B).toSet := (A.add B).volume_toSet.symm
                _ ≤ volume (A.toSet + B.toSet) := measure_mono (A.add_toSet_subset B)
    · -- Inductive step: at least one list has length ≥ 2
      have hstep : ∀ {M₁ M₂ : List (Box n)},
          M₁.length + M₂.length = k → 2 ≤ M₁.length → M₂ ≠ [] →
          M₁.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) →
          M₂.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) →
          ENNReal.ofReal ((boxListVol M₁ ^ ((1 : ℝ) / n) + boxListVol M₂ ^ ((1 : ℝ) / n)) ^ n) ≤
            volume (boxListSet M₁ + boxListSet M₂) := by
        intro M₁ M₂ hlen_eq hM₁_ge2 hM₂_ne hd₁ hd₂
        have hM₁_ne : M₁ ≠ [] := by intro h; rw [h] at hM₁_ge2; simp at hM₁_ge2
        -- Extract two distinct boxes `P, Q ∈ M₁`
        cases M₁ with
        | nil => exact absurd rfl hM₁_ne
        | cons P rest =>
          cases rest with
          | nil => simp at hM₁_ge2
          | cons Q tail =>
            set M := P :: Q :: tail
            have hPQ_disj : Disjoint P.toSet Q.toSet :=
              (List.pairwise_cons.mp hd₁).1 Q (List.mem_cons_self ..)
            obtain ⟨j, c, hsep⟩ := exists_separating_hyperplane hPQ_disj
            -- Slice `M` at `x j = c`
            set M_L := sliceListLeft M j c
            set M_R := sliceListRight M j c
            have hML_len : M_L.length < M.length := by
              have hsub_len : ∀ R ∈ M, (¬ R.lo j < c) → M_L.length < M.length := by
                clear hsep hPQ_disj
                intro R hR hnot
                have hgen : ∀ (L : List (Box n)), R ∈ L → (¬ R.lo j < c) →
                    (sliceListLeft L j c).length < L.length := by
                  intro L
                  induction L with
                  | nil => intro h; cases h
                  | cons X xs ihX =>
                    intro hmem hnot
                    simp only [List.mem_cons] at hmem
                    rcases hmem with rfl | hmem
                    · have hstep : (sliceListLeft (R :: xs) j c).length =
                          (sliceListLeft xs j c).length := by
                        simp [sliceListLeft, hnot]
                      have := sliceListLeft_length_le xs j c
                      simp only [List.length_cons]; omega
                    · by_cases hX : X.lo j < c
                      · have hstep : (sliceListLeft (X :: xs) j c).length =
                            (sliceListLeft xs j c).length + 1 := by
                          simp [sliceListLeft, hX]
                        have := ihX hmem hnot
                        simp only [List.length_cons]; omega
                      · have hstep : (sliceListLeft (X :: xs) j c).length =
                            (sliceListLeft xs j c).length := by
                          simp [sliceListLeft, hX]
                        have := sliceListLeft_length_le xs j c
                        simp only [List.length_cons]; omega
                exact hgen M hR hnot
              rcases hsep with ⟨_, hcQ⟩ | ⟨_, hcP⟩
              · exact hsub_len Q (List.mem_cons_of_mem P (List.mem_cons_self ..)) (not_lt.mpr hcQ)
              · exact hsub_len P (List.mem_cons_self ..) (not_lt.mpr hcP)
            have hMR_len : M_R.length < M.length := by
              have hsub_len : ∀ R ∈ M, (¬ c < R.hi j) → M_R.length < M.length := by
                clear hsep hPQ_disj
                intro R hR hnot
                have hgen : ∀ (L : List (Box n)), R ∈ L → (¬ c < R.hi j) →
                    (sliceListRight L j c).length < L.length := by
                  intro L
                  induction L with
                  | nil => intro h; cases h
                  | cons X xs ihX =>
                    intro hmem hnot
                    simp only [List.mem_cons] at hmem
                    rcases hmem with rfl | hmem
                    · have hstep : (sliceListRight (R :: xs) j c).length =
                          (sliceListRight xs j c).length := by
                        simp [sliceListRight, hnot]
                      have := sliceListRight_length_le xs j c
                      simp only [List.length_cons]; omega
                    · by_cases hX : c < X.hi j
                      · have hstep : (sliceListRight (X :: xs) j c).length =
                            (sliceListRight xs j c).length + 1 := by
                          simp [sliceListRight, hX]
                        have := ihX hmem hnot
                        simp only [List.length_cons]; omega
                      · have hstep : (sliceListRight (X :: xs) j c).length =
                            (sliceListRight xs j c).length := by
                          simp [sliceListRight, hX]
                        have := sliceListRight_length_le xs j c
                        simp only [List.length_cons]; omega
                exact hgen M hR hnot
              rcases hsep with ⟨hPc, _⟩ | ⟨hQc, _⟩
              · exact hsub_len P (List.mem_cons_self ..) (not_lt.mpr hPc)
              · exact hsub_len Q (List.mem_cons_of_mem P (List.mem_cons_self ..)) (not_lt.mpr hQc)
            have hML_ne : M_L ≠ [] := by
              intro hemp
              rcases hsep with ⟨hPc, _⟩ | ⟨hQc, _⟩
              · have hlt : P.lo j < c := lt_of_lt_of_le (P.lt j) hPc
                have hmem : P.sliceLeft j c hlt ∈ M_L := by
                  simp only [M_L, sliceListLeft, List.mem_filterMap]
                  exact ⟨P, List.mem_cons_self .., by simp [hlt]⟩
                rw [hemp] at hmem; cases hmem
              · have hlt : Q.lo j < c := lt_of_lt_of_le (Q.lt j) hQc
                have hmem : Q.sliceLeft j c hlt ∈ M_L := by
                  simp only [M_L, sliceListLeft, List.mem_filterMap]
                  exact ⟨Q, List.mem_cons_of_mem P (List.mem_cons_self ..), by simp [hlt]⟩
                rw [hemp] at hmem; cases hmem
            have hMR_ne : M_R ≠ [] := by
              intro hemp
              rcases hsep with ⟨_, hcQ⟩ | ⟨_, hcP⟩
              · have hlt : c < Q.hi j := lt_of_le_of_lt hcQ (Q.lt j)
                have hmem : Q.sliceRight j c hlt ∈ M_R := by
                  simp only [M_R, sliceListRight, List.mem_filterMap]
                  exact ⟨Q, List.mem_cons_of_mem P (List.mem_cons_self ..), by simp [hlt]⟩
                rw [hemp] at hmem; cases hmem
              · have hlt : c < P.hi j := lt_of_le_of_lt hcP (P.lt j)
                have hmem : P.sliceRight j c hlt ∈ M_R := by
                  simp only [M_R, sliceListRight, List.mem_filterMap]
                  exact ⟨P, List.mem_cons_self .., by simp [hlt]⟩
                rw [hemp] at hmem; cases hmem
            -- Choose `d : ℝ` by IVT so `boxListVol (sliceListLeft M₂ j d) = λ * boxListVol M₂`
            set V₁ := boxListVol M
            set V₂ := boxListVol M₂
            have hV₁_pos : 0 < V₁ := boxListVol_pos (by simp [M])
            have hV₂_pos : 0 < V₂ := boxListVol_pos hM₂_ne
            have hML_pos : 0 < boxListVol M_L := boxListVol_pos hML_ne
            have hMR_pos : 0 < boxListVol M_R := boxListVol_pos hMR_ne
            have hV₁_split : boxListVol M_L + boxListVol M_R = V₁ := sliceList_vol_add M j c
            set lam : ℝ := boxListVol M_L / V₁
            have hlam_pos : 0 < lam := div_pos hML_pos hV₁_pos
            have hlam_lt1 : lam < 1 := (div_lt_one hV₁_pos).mpr (by linarith)
            let φ : ℝ → ℝ := fun t => (M₂.map fun B => B.leftVol j t).sum
            have hφ_cont : Continuous φ := by
              have hgen : ∀ L : List (Box n), Continuous (fun t => (L.map fun B => B.leftVol j t).sum) := by
                intro L
                induction L with
                | nil => exact continuous_const
                | cons B bs ihb =>
                  simp only [List.map_cons, List.sum_cons]
                  refine Continuous.add ?_ ihb
                  unfold Box.leftVol
                  fun_prop
              exact hgen M₂
            -- Find `t_lo ≤ t_hi` with `φ t_lo = 0` and `φ t_hi = V₂`
            have hlo_ex : ∃ t_lo : ℝ, ∀ B ∈ M₂, t_lo ≤ B.lo j := by
              have hgen : ∀ L : List (Box n), ∃ t_lo : ℝ, ∀ B ∈ L, t_lo ≤ B.lo j := by
                intro L
                induction L with
                | nil => exact ⟨0, fun _ h => by cases h⟩
                | cons B bs ihb =>
                  obtain ⟨t₀, ht₀⟩ := ihb
                  refine ⟨min (B.lo j) t₀, fun C hC => ?_⟩
                  rcases List.mem_cons.mp hC with rfl | hC
                  · exact min_le_left _ _
                  · exact (min_le_right _ _).trans (ht₀ C hC)
              exact hgen M₂
            have hhi_ex : ∃ t_hi : ℝ, ∀ B ∈ M₂, B.hi j ≤ t_hi := by
              have hgen : ∀ L : List (Box n), ∃ t_hi : ℝ, ∀ B ∈ L, B.hi j ≤ t_hi := by
                intro L
                induction L with
                | nil => exact ⟨0, fun _ h => by cases h⟩
                | cons B bs ihb =>
                  obtain ⟨t₀, ht₀⟩ := ihb
                  refine ⟨max (B.hi j) t₀, fun C hC => ?_⟩
                  rcases List.mem_cons.mp hC with rfl | hC
                  · exact le_max_left _ _
                  · exact (ht₀ C hC).trans (le_max_right _ _)
              exact hgen M₂
            obtain ⟨t_lo, ht_lo⟩ := hlo_ex
            obtain ⟨t_hi, ht_hi⟩ := hhi_ex
            have ht_le : t_lo ≤ t_hi := by
              cases M₂ with
              | nil => exact absurd rfl hM₂_ne
              | cons B _ =>
                exact (ht_lo B (List.mem_cons_self ..)).trans
                  ((B.lt j).le.trans (ht_hi B (List.mem_cons_self ..)))
            have hφ_lo : φ t_lo = 0 := by
              have hzero : ∀ B ∈ M₂, B.leftVol j t_lo = 0 := fun B hB => by
                unfold Box.leftVol
                have hle := ht_lo B hB
                rw [min_eq_right (hle.trans (B.lt j).le), max_eq_left (by linarith), mul_zero]
              dsimp [φ]
              apply List.sum_eq_zero
              intro x hx
              rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
              exact hzero B hB
            have hφ_hi : φ t_hi = V₂ := by
              have hfull : ∀ B ∈ M₂, B.leftVol j t_hi = B.vol := fun B hB => by
                have h0 : B.rightVol j t_hi = 0 := by
                  unfold Box.rightVol
                  have hle := ht_hi B hB
                  rw [max_eq_right ((B.lt j).le.trans hle), max_eq_left (by linarith), mul_zero]
                linarith [B.leftVol_add_rightVol j t_hi]
              dsimp [φ, V₂, boxListVol]
              congr 1
              exact List.map_congr_left hfull
            have hivt := intermediate_value_Icc ht_le hφ_cont.continuousOn
              (show lam * V₂ ∈ Set.Icc (φ t_lo) (φ t_hi) by
                rw [hφ_lo, hφ_hi]
                exact ⟨by positivity, by nlinarith⟩)
            obtain ⟨d, _, hd_eq⟩ := hivt
            set N_L := sliceListLeft M₂ j d
            set N_R := sliceListRight M₂ j d
            have hNL_vol : boxListVol N_L = lam * V₂ := by
              rw [sliceListLeft_vol]; exact hd_eq
            have hNR_vol : boxListVol N_R = (1 - lam) * V₂ := by
              have := sliceList_vol_add M₂ j d
              dsimp only [N_L, N_R, V₂] at this hNL_vol ⊢
              linarith
            have hNL_ne : N_L ≠ [] := by
              intro h; rw [h] at hNL_vol; simp [boxListVol] at hNL_vol
              rcases hNL_vol with h1 | h2 <;> linarith
            have hNR_ne : N_R ≠ [] := by
              intro h; rw [h] at hNR_vol; simp [boxListVol] at hNR_vol
              rcases hNR_vol with h1 | h2 <;> linarith
            have hML_vol : boxListVol M_L = lam * V₁ := by
              dsimp [lam]; field_simp [hV₁_pos.ne']
            have hMR_vol : boxListVol M_R = (1 - lam) * V₁ := by
              linarith
            -- Apply IH to `(M_L, N_L)` and `(M_R, N_R)`
            have hL_lt : M_L.length + N_L.length < k := by
              have : N_L.length ≤ M₂.length := sliceListLeft_length_le M₂ j d
              omega
            have hR_lt : M_R.length + N_R.length < k := by
              have : N_R.length ≤ M₂.length := sliceListRight_length_le M₂ j d
              omega
            have ihL := ih (M_L.length + N_L.length) hL_lt rfl hML_ne hNL_ne
              (sliceListLeft_pairwise M j c hd₁) (sliceListLeft_pairwise M₂ j d hd₂)
            have ihR := ih (M_R.length + N_R.length) hR_lt rfl hMR_ne hNR_ne
              (sliceListRight_pairwise M j c hd₁) (sliceListRight_pairwise M₂ j d hd₂)
            -- Simplify the LHS of `ihL` and `ihR`
            have hL_alg : (boxListVol M_L ^ ((1 : ℝ) / n) + boxListVol N_L ^ ((1 : ℝ) / n)) ^ n =
                lam * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n := by
              rw [hML_vol, hNL_vol, Real.mul_rpow hlam_pos.le hV₁_pos.le,
                Real.mul_rpow hlam_pos.le hV₂_pos.le, ← mul_add, mul_pow,
                ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]
              simp [hn_pos.ne']
            have hR_alg : (boxListVol M_R ^ ((1 : ℝ) / n) + boxListVol N_R ^ ((1 : ℝ) / n)) ^ n =
                (1 - lam) * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n := by
              have h1lam : 0 ≤ 1 - lam := by linarith
              rw [hMR_vol, hNR_vol, Real.mul_rpow h1lam hV₁_pos.le,
                Real.mul_rpow h1lam hV₂_pos.le, ← mul_add, mul_pow,
                ← Real.rpow_natCast, ← Real.rpow_mul h1lam]
              simp [hn_pos.ne']
            rw [hL_alg] at ihL
            rw [hR_alg] at ihR
            -- The two sumsets `boxListSet M_L + boxListSet N_L` and `boxListSet M_R + boxListSet N_R`
            -- are separated by `x j = c + d`, hence disjoint, and contained in `boxListSet M + boxListSet M₂`!
            have hsubL : boxListSet M_L + boxListSet N_L ⊆
                (boxListSet M + boxListSet M₂) ∩ {x | x j < c + d} := by
              rintro _ ⟨x, hx, y, hy, rfl⟩
              have hx' := sliceListLeft_set_subset M j c hx
              have hy' := sliceListLeft_set_subset M₂ j d hy
              exact ⟨Set.add_mem_add hx'.1 hy'.1, by
                show x j + y j < c + d
                have h1 : x j < c := hx'.2
                have h2 : y j < d := hy'.2
                linarith⟩
            have hsubR : boxListSet M_R + boxListSet N_R ⊆
                (boxListSet M + boxListSet M₂) ∩ {x | c + d < x j} := by
              rintro _ ⟨x, hx, y, hy, rfl⟩
              have hx' := sliceListRight_set_subset M j c hx
              have hy' := sliceListRight_set_subset M₂ j d hy
              exact ⟨Set.add_mem_add hx'.1 hy'.1, by
                show c + d < x j + y j
                have h1 : c < x j := hx'.2
                have h2 : d < y j := hy'.2
                linarith⟩
            have hmeas_half : MeasurableSet {x : Fin n → ℝ | x j < c + d} :=
              measurableSet_lt (measurable_pi_apply j) measurable_const
            have hmeas_union :
                volume ((boxListSet M + boxListSet M₂) ∩ {x | x j < c + d}) +
                volume ((boxListSet M + boxListSet M₂) ∩ {x | c + d < x j}) ≤
                volume (boxListSet M + boxListSet M₂) := by
              have hsub_compl : (boxListSet M + boxListSet M₂) ∩ {x | c + d < x j} ⊆
                  (boxListSet M + boxListSet M₂) \ {x | x j < c + d} := by
                intro x hx
                refine ⟨hx.1, ?_⟩
                intro hlt
                have hgt : c + d < x j := hx.2
                have hlt' : x j < c + d := hlt
                linarith
              calc volume ((boxListSet M + boxListSet M₂) ∩ {x | x j < c + d}) +
                    volume ((boxListSet M + boxListSet M₂) ∩ {x | c + d < x j})
                  ≤ volume ((boxListSet M + boxListSet M₂) ∩ {x | x j < c + d}) +
                    volume ((boxListSet M + boxListSet M₂) \ {x | x j < c + d}) := by
                      gcongr
                _ = volume (boxListSet M + boxListSet M₂) :=
                      measure_inter_add_sdiff _ hmeas_half
            have hsum_enn :
                ENNReal.ofReal ((V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n) =
                ENNReal.ofReal (lam * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n) +
                ENNReal.ofReal ((1 - lam) * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n) := by
              have hnn1 : 0 ≤ lam * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n := by positivity
              have hnn2 : 0 ≤ (1 - lam) * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n :=
                mul_nonneg (by linarith) (by positivity)
              rw [← ENNReal.ofReal_add hnn1 hnn2]
              congr 1
              ring
            calc ENNReal.ofReal ((V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n)
                = ENNReal.ofReal (lam * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n) +
                  ENNReal.ofReal ((1 - lam) * (V₁ ^ ((1 : ℝ) / n) + V₂ ^ ((1 : ℝ) / n)) ^ n) := hsum_enn
              _ ≤ volume (boxListSet M_L + boxListSet N_L) +
                  volume (boxListSet M_R + boxListSet N_R) := add_le_add ihL ihR
              _ ≤ volume ((boxListSet M + boxListSet M₂) ∩ {x | x j < c + d}) +
                  volume ((boxListSet M + boxListSet M₂) ∩ {x | c + d < x j}) :=
                    add_le_add (measure_mono hsubL) (measure_mono hsubR)
              _ ≤ volume (boxListSet M + boxListSet M₂) := hmeas_union
      by_cases h1 : 2 ≤ L₁.length
      · exact hstep hk h1 hL₂ hdisj₁ hdisj₂
      · have h2 : 2 ≤ L₂.length := by omega
        have hres := hstep (by omega) h2 hL₁ hdisj₂ hdisj₁
        rw [add_comm (boxListVol L₂ ^ ((1 : ℝ) / n)), add_comm (boxListSet L₂)] at hres
        exact hres

/-! ### Step 3: Compact sets via dyadic cube approximation -/

/-- The open dyadic cube of side `h > 0` at integer grid coordinate `z : Fin n → ℤ`. -/
private def dyadicBox {n : ℕ} (h : ℝ) (hh : 0 < h) (z : Fin n → ℤ) : Box n where
  lo i := (z i : ℝ) * h
  hi i := ((z i : ℝ) + 1) * h
  lt i := by nlinarith

/-- The closed dyadic cube of side `h > 0` at integer grid coordinate `z : Fin n → ℤ`. -/
private def dyadicClosed {n : ℕ} (h : ℝ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc ((z i : ℝ) * h) (((z i : ℝ) + 1) * h)

private lemma dyadicBox_disjoint {n : ℕ} {h : ℝ} (hh : 0 < h) {z₁ z₂ : Fin n → ℤ}
    (hne : z₁ ≠ z₂) : Disjoint (dyadicBox h hh z₁).toSet (dyadicBox h hh z₂).toSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  simp only [Set.mem_Ioo, dyadicBox] at h1 h2
  have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := by nlinarith
  have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := by nlinarith
  have hi1 : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma volume_dyadicClosed_eq {n : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin n → ℤ) :
    volume (dyadicClosed h z) = volume (dyadicBox h hh z).toSet := by
  unfold dyadicClosed Box.toSet dyadicBox
  rw [volume_pi_pi, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.volume_Icc, Real.volume_Ioo]

/-- Cover a nonempty compact set `K` by a finite list of pairwise disjoint open dyadic cubes
of side `h > 0` whose total volume is `≥ volume K`, with every point of the cover within
`l∞`-distance `h` of `K`. -/
private lemma exists_dyadic_cover {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {h : ℝ} (hh : 0 < h) :
    ∃ L : List (Box n),
      L ≠ [] ∧
      L.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) ∧
      volume K ≤ ENNReal.ofReal (boxListVol L) ∧
      ∀ x ∈ boxListSet L, ∃ y ∈ K, ∀ i : Fin n, |x i - y i| ≤ h := by
  classical
  -- Find a finite integer box `[-M, M]^n` containing all grid indices of points in `K`.
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin n → ℝ)
  set M : ℤ := ⌈max R 0 / h⌉ + 2
  let grid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
  let coverIdx : Finset (Fin n → ℤ) := grid.filter fun z => (K ∩ dyadicClosed h z).Nonempty
  have hcover_sub : K ⊆ ⋃ z ∈ coverIdx, dyadicClosed h z := by
    intro y hy
    let z : Fin n → ℤ := fun i => ⌊y i / h⌋
    have hz_mem : y ∈ dyadicClosed h z := by
      intro i _
      simp only [Set.mem_Icc, z]
      have h1 : (⌊y i / h⌋ : ℝ) ≤ y i / h := Int.floor_le _
      have h2 : y i / h < (⌊y i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨(le_div_iff₀ hh).mp h1, ((div_lt_iff₀ hh).mp h2).le⟩
    have hz_grid : z ∈ grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hnorm : ‖y‖ ≤ R := by
        have := hR hy
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hyi : |y i| ≤ R := by
        calc |y i| = ‖y i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖y‖ := norm_le_pi_norm y i
          _ ≤ R := hnorm
      have hyi_le : |y i| ≤ max R 0 := hyi.trans (le_max_left _ _)
      have hdiv_le : |y i / h| ≤ max R 0 / h := by
        rw [abs_div, abs_of_pos hh]
        exact div_le_div_of_nonneg_right hyi_le hh.le
      have hceil : max R 0 / h ≤ (⌈max R 0 / h⌉ : ℝ) := Int.le_ceil _
      have h1 : (z i : ℝ) ≤ y i / h := Int.floor_le _
      have h2 : y i / h - 1 < (z i : ℝ) := by linarith [Int.lt_floor_add_one (y i / h)]
      have hupper : (z i : ℝ) ≤ (M : ℝ) := by
        dsimp [M]; push_cast; linarith [(abs_le.mp hdiv_le).2]
      have hlower : (-(M : ℝ)) ≤ (z i : ℝ) := by
        dsimp [M]; push_cast; linarith [(abs_le.mp hdiv_le).1]
      exact ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩
    refine Set.mem_iUnion₂.mpr ⟨z, ?_, hz_mem⟩
    exact Finset.mem_filter.mpr ⟨hz_grid, ⟨y, hy, hz_mem⟩⟩
  have hcover_ne : coverIdx.Nonempty := by
    obtain ⟨y, hy⟩ := hK_ne
    have hmem := hcover_sub hy
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨z, hz, _⟩ := hmem
    exact ⟨z, hz⟩
  let L : List (Box n) := coverIdx.toList.map (dyadicBox h hh)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro hemp
    have : coverIdx.toList = [] := List.map_eq_nil_iff.mp hemp
    have : coverIdx = ∅ := Finset.toList_eq_nil.mp this
    exact hcover_ne.ne_empty this
  · dsimp [L]
    rw [List.pairwise_map]
    exact (coverIdx.nodup_toList).imp fun hne => dyadicBox_disjoint hh hne
  · have hdisj : L.Pairwise (fun P Q => Disjoint P.toSet Q.toSet) := by
      dsimp [L]; rw [List.pairwise_map]
      exact (coverIdx.nodup_toList).imp fun hne => dyadicBox_disjoint hh hne
    rw [← volume_boxListSet L hdisj]
    have hvol_eq : volume (boxListSet L) = ∑ z ∈ coverIdx, volume (dyadicClosed h z) := by
      have h1 : boxListSet L = ⋃ z ∈ coverIdx, (dyadicBox h hh z).toSet := by
        ext x
        simp only [boxListSet, L, Set.mem_iUnion, List.mem_map, Finset.mem_toList]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩; exact ⟨z, hz, hx⟩
        · rintro ⟨z, hz, hx⟩; exact ⟨dyadicBox h hh z, ⟨z, hz, rfl⟩, hx⟩
      rw [h1, measure_biUnion_finset]
      · refine Finset.sum_congr rfl fun z _ => (volume_dyadicClosed_eq hh z).symm
      · intro z₁ _ z₂ _ hne; exact dyadicBox_disjoint hh hne
      · intro z _; exact (dyadicBox h hh z).measurableSet_toSet
    rw [hvol_eq]
    calc volume K ≤ volume (⋃ z ∈ coverIdx, dyadicClosed h z) := measure_mono hcover_sub
      _ ≤ ∑ z ∈ coverIdx, volume (dyadicClosed h z) := measure_biUnion_finset_le _ _
  · intro x hx
    simp only [boxListSet, L, Set.mem_iUnion, List.mem_map, Finset.mem_toList] at hx
    obtain ⟨_, ⟨z, hz, rfl⟩, hxB⟩ := hx
    have hne : (K ∩ dyadicClosed h z).Nonempty := (Finset.mem_filter.mp hz).2
    obtain ⟨y, hyK, hyC⟩ := hne
    refine ⟨y, hyK, fun i => ?_⟩
    have hx_i := hxB i (Set.mem_univ i)
    have hy_i := hyC i (Set.mem_univ i)
    simp only [Set.mem_Ioo, Set.mem_Icc, dyadicBox] at hx_i hy_i
    rw [abs_le]
    constructor <;> linarith

/-- **Brunn–Minkowski theorem for compact sets in `Fin n → ℝ` (`ℝ≥0∞` form)**:
for nonempty compact sets `K, L ⊆ Fin n → ℝ` and `n > 0`,
`volume K ^ (1 / n) + volume L ^ (1 / n) ≤ volume (K + L) ^ (1 / n)`. -/
theorem brunn_minkowski_compact_ennreal {n : ℕ} (hn : 0 < n) {K L : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hK_ne : K.Nonempty) (hL : IsCompact L) (hL_ne : L.Nonempty) :
    (volume K) ^ ((1 : ℝ) / n) + (volume L) ^ ((1 : ℝ) / n) ≤
      (volume (K + L)) ^ ((1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  -- Thickened sets `S m := {p | ∃ q ∈ K + L, ∀ i, |p i - q i| ≤ 2 * (2⁻¹ ^ m)}`
  let r : ℕ → ℝ := fun m => 2 * ((2 : ℝ)⁻¹ ^ m)
  let S : ℕ → Set (Fin n → ℝ) := fun m =>
    {p | ∃ q ∈ K + L, ∀ i : Fin n, |p i - q i| ≤ r m}
  have hKL_comp : IsCompact (K + L) := hK.add hL
  have hS_closed : ∀ m, IsClosed (S m) := by
    intro m
    have heq : S m = (K + L) + Metric.closedBall (0 : Fin n → ℝ) (r m) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_add, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨q, hq, hbd⟩
        refine ⟨q, hq, p - q, ?_, add_sub_cancel q p⟩
        rw [pi_norm_le_iff_of_nonneg (by dsimp [r]; positivity)]
        intro i; simpa [Real.norm_eq_abs] using hbd i
      · rintro ⟨q, hq, u, hu, rfl⟩
        refine ⟨q, hq, fun i => ?_⟩
        simp only [Pi.add_apply, add_sub_cancel_left]
        calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖u‖ := norm_le_pi_norm u i
          _ ≤ r m := hu
    rw [heq]
    exact (hKL_comp.add (isCompact_closedBall 0 (r m))).isClosed
  have hS_anti : Antitone S := by
    intro m₁ m₂ hm p ⟨q, hq, hbd⟩
    refine ⟨q, hq, fun i => (hbd i).trans ?_⟩
    dsimp [r]
    have : ((2 : ℝ)⁻¹ ^ m₂) ≤ ((2 : ℝ)⁻¹ ^ m₁) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith
  have hS_inter : ⋂ m : ℕ, S m = K + L := by
    ext p
    simp only [Set.mem_iInter]
    constructor
    · intro hp
      by_contra hp_not
      have hdist_pos : 0 < Metric.infDist p (K + L) := by
        rw [← hKL_comp.isClosed.notMem_iff_infDist_pos (hK_ne.add hL_ne)]
        exact hp_not
      have htend : Tendsto r atTop (nhds 0) := by
        dsimp [r]
        have h0 : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹ ^ m)) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using h0.const_mul 2
      have hev := (tendsto_order.mp htend).2 (Metric.infDist p (K + L)) hdist_pos
      obtain ⟨m, hm⟩ := hev.exists
      obtain ⟨q, hq, hbd⟩ := hp m
      have hle : Metric.infDist p (K + L) ≤ dist p q := Metric.infDist_le_dist_of_mem hq
      have hdist_le : dist p q ≤ r m := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by dsimp [r]; positivity)]
        intro i; simpa [Real.norm_eq_abs] using hbd i
      linarith
    · intro hp m
      exact ⟨p, hp, fun i => by simp [r]⟩
  have hS0_fin : volume (S 0) ≠ ⊤ := by
    have hcomp0 : IsCompact (S 0) := by
      have heq : S 0 = (K + L) + Metric.closedBall (0 : Fin n → ℝ) (r 0) := by
        ext p
        simp only [S, Set.mem_ofPred_eq, Set.mem_add, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨q, hq, hbd⟩
          refine ⟨q, hq, p - q, ?_, add_sub_cancel q p⟩
          rw [pi_norm_le_iff_of_nonneg (by dsimp [r]; positivity)]
          intro i; simpa [Real.norm_eq_abs] using hbd i
        · rintro ⟨q, hq, u, hu, rfl⟩
          refine ⟨q, hq, fun i => ?_⟩
          simp only [Pi.add_apply, add_sub_cancel_left]
          calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖u‖ := norm_le_pi_norm u i
            _ ≤ r 0 := hu
      rw [heq]
      exact hKL_comp.add (isCompact_closedBall 0 (r 0))
    exact hcomp0.measure_lt_top.ne
  have hvol_tend : Tendsto (fun m => volume (S m)) atTop (nhds (volume (K + L))) := by
    rw [← hS_inter]
    exact tendsto_measure_iInter_atTop (fun m => (hS_closed m).measurableSet.nullMeasurableSet)
      hS_anti ⟨0, hS0_fin⟩
  -- For every `m`, `(volume K)^(1/n) + (volume L)^(1/n) ≤ (volume (S m))^(1/n)`
  have hbound : ∀ m : ℕ,
      (volume K) ^ ((1 : ℝ) / n) + (volume L) ^ ((1 : ℝ) / n) ≤
        (volume (S m)) ^ ((1 : ℝ) / n) := by
    intro m
    have hh : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
    obtain ⟨L₁, hL₁_ne, hL₁_disj, hL₁_vol, hL₁_near⟩ := exists_dyadic_cover hK hK_ne hh
    obtain ⟨L₂, hL₂_ne, hL₂_disj, hL₂_vol, hL₂_near⟩ := exists_dyadic_cover hL hL_ne hh
    have hbm := brunn_minkowski_boxList hn hL₁_ne hL₂_ne hL₁_disj hL₂_disj
    have hsub : boxListSet L₁ + boxListSet L₂ ⊆ S m := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨kx, hkx, hdx⟩ := hL₁_near x hx
      obtain ⟨ly, hly, hdy⟩ := hL₂_near y hy
      refine ⟨kx + ly, Set.add_mem_add hkx hly, fun i => ?_⟩
      have htri : |(x i + y i) - (kx i + ly i)| ≤ |x i - kx i| + |y i - ly i| := by
        have : (x i + y i) - (kx i + ly i) = (x i - kx i) + (y i - ly i) := by ring
        rw [this]
        exact abs_add_le _ _
      dsimp [r]
      linarith [hdx i, hdy i]
    have hS_ge : ENNReal.ofReal ((boxListVol L₁ ^ ((1 : ℝ) / n) +
        boxListVol L₂ ^ ((1 : ℝ) / n)) ^ n) ≤ volume (S m) :=
      hbm.trans (measure_mono hsub)
    have hV1_nn : 0 ≤ boxListVol L₁ := (boxListVol_pos hL₁_ne).le
    have hV2_nn : 0 ≤ boxListVol L₂ := (boxListVol_pos hL₂_ne).le
    have hrpow_S : ENNReal.ofReal (boxListVol L₁ ^ ((1 : ℝ) / n) + boxListVol L₂ ^ ((1 : ℝ) / n)) ≤
        (volume (S m)) ^ ((1 : ℝ) / n) := by
      have hmono := ENNReal.rpow_le_rpow hS_ge hinv_pos.le
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hinv_pos.le] at hmono
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hmono
      simpa [hn_pos.ne'] using hmono
    have h1 : (volume K) ^ ((1 : ℝ) / n) ≤ ENNReal.ofReal (boxListVol L₁ ^ ((1 : ℝ) / n)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hV1_nn hinv_pos.le]
      exact ENNReal.rpow_le_rpow hL₁_vol hinv_pos.le
    have h2 : (volume L) ^ ((1 : ℝ) / n) ≤ ENNReal.ofReal (boxListVol L₂ ^ ((1 : ℝ) / n)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hV2_nn hinv_pos.le]
      exact ENNReal.rpow_le_rpow hL₂_vol hinv_pos.le
    calc (volume K) ^ ((1 : ℝ) / n) + (volume L) ^ ((1 : ℝ) / n)
        ≤ ENNReal.ofReal (boxListVol L₁ ^ ((1 : ℝ) / n)) +
          ENNReal.ofReal (boxListVol L₂ ^ ((1 : ℝ) / n)) := add_le_add h1 h2
      _ = ENNReal.ofReal (boxListVol L₁ ^ ((1 : ℝ) / n) + boxListVol L₂ ^ ((1 : ℝ) / n)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ (volume (S m)) ^ ((1 : ℝ) / n) := hrpow_S
  -- Take the limit as `m → ∞`
  have hrpow_tend : Tendsto (fun m => (volume (S m)) ^ ((1 : ℝ) / n)) atTop
      (nhds ((volume (K + L)) ^ ((1 : ℝ) / n))) :=
    ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / n)).tendsto _).comp hvol_tend
  exact ge_of_tendsto' hrpow_tend hbound

/-- **Brunn–Minkowski theorem for compact sets in `Fin n → ℝ` (real `.toReal` form)**. -/
theorem brunn_minkowski_compact {n : ℕ} (hn : 0 < n) {K L : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hK_ne : K.Nonempty) (hL : IsCompact L) (hL_ne : L.Nonempty) :
    (volume K).toReal ^ ((1 : ℝ) / n) + (volume L).toReal ^ ((1 : ℝ) / n) ≤
      (volume (K + L)).toReal ^ ((1 : ℝ) / n) := by
  have h := brunn_minkowski_compact_ennreal hn hK hK_ne hL hL_ne
  have hK_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hL_fin : volume L ≠ ⊤ := hL.measure_lt_top.ne
  have hKL_fin : volume (K + L) ≠ ⊤ := (hK.add hL).measure_lt_top.ne
  have hpos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  have h1 : ((volume K) ^ ((1 : ℝ) / n) + (volume L) ^ ((1 : ℝ) / n)).toReal ≤
      ((volume (K + L)) ^ ((1 : ℝ) / n)).toReal :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hpos.le hKL_fin) h
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hpos.le hK_fin)
    (ENNReal.rpow_ne_top_of_nonneg hpos.le hL_fin)] at h1
  simpa [ENNReal.toReal_rpow] using h1

/-! ### Step 4: General measurable sets via inner regularity -/

/-- **Brunn–Minkowski theorem for measurable sets in `Fin n → ℝ` (`ℝ≥0∞` form)**:
for nonempty measurable sets `A, B ⊆ Fin n → ℝ` and `n > 0`,
`volume A ^ (1 / n) + volume B ^ (1 / n) ≤ volume (A + B) ^ (1 / n)`. -/
theorem brunn_minkowski_measurable_ennreal {n : ℕ} (hn : 0 < n) {A B : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hA_ne : A.Nonempty) (hB : MeasurableSet B) (hB_ne : B.Nonempty) :
    (volume A) ^ ((1 : ℝ) / n) + (volume B) ^ ((1 : ℝ) / n) ≤
      (volume (A + B)) ^ ((1 : ℝ) / n) := by
  have hpos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  -- Use inner regularity of Lebesgue measure: `volume A = ⨆ K ⊆ A (IsCompact K), volume K`.
  have hsupA : volume A = ⨆ (K : Set (Fin n → ℝ)) (_ : K ⊆ A) (_ : IsCompact K), volume K :=
    hA.measure_eq_iSup_isCompact volume
  have hsupB : volume B = ⨆ (L : Set (Fin n → ℝ)) (_ : L ⊆ B) (_ : IsCompact L), volume L :=
    hB.measure_eq_iSup_isCompact volume
  -- For any `r₁ < volume A` and `r₂ < volume B`, find compact `K ⊆ A`, `L ⊆ B` with
  -- `r₁ < volume K` and `r₂ < volume L`.
  by_cases hA0 : volume A = 0
  · rw [hA0, ENNReal.zero_rpow_of_pos hpos, zero_add]
    obtain ⟨a, ha⟩ := hA_ne
    have hsub : (fun x => -a + x) ⁻¹' B ⊆ A + B := by
      intro x hx
      have : x = a + (-a + x) := by abel
      rw [this]; exact Set.add_mem_add ha hx
    have htr : volume ((fun x => -a + x) ⁻¹' B) = volume B := measure_preimage_add volume (-a) B
    exact ENNReal.rpow_le_rpow (htr ▸ measure_mono hsub) hpos.le
  by_cases hB0 : volume B = 0
  · rw [hB0, ENNReal.zero_rpow_of_pos hpos, add_zero]
    obtain ⟨b, hb⟩ := hB_ne
    have hsub : (fun x => -b + x) ⁻¹' A ⊆ A + B := by
      intro x hx
      have : x = (-b + x) + b := by abel
      rw [this]; exact Set.add_mem_add hx hb
    have htr : volume ((fun x => -b + x) ⁻¹' A) = volume A := measure_preimage_add volume (-b) A
    exact ENNReal.rpow_le_rpow (htr ▸ measure_mono hsub) hpos.le
  -- Now both `volume A > 0` and `volume B > 0`.
  have hstep : ∀ (r₁ r₂ : ℝ≥0∞), r₁ < volume A → r₂ < volume B →
      r₁ ^ ((1 : ℝ) / n) + r₂ ^ ((1 : ℝ) / n) ≤ (volume (A + B)) ^ ((1 : ℝ) / n) := by
    intro r₁ r₂ hr₁ hr₂
    rw [hsupA] at hr₁
    rw [hsupB] at hr₂
    simp only [lt_iSup_iff] at hr₁ hr₂
    obtain ⟨K, hKA, hK_comp, hKr₁⟩ := hr₁
    obtain ⟨L, hLB, hL_comp, hLr₂⟩ := hr₂
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨b₀, hb₀⟩ := hB_ne
    let K' := insert a₀ K
    let L' := insert b₀ L
    have hK'_comp : IsCompact K' := hK_comp.insert a₀
    have hL'_comp : IsCompact L' := hL_comp.insert b₀
    have hK'_ne : K'.Nonempty := ⟨a₀, Set.mem_insert a₀ K⟩
    have hL'_ne : L'.Nonempty := ⟨b₀, Set.mem_insert b₀ L⟩
    have hK'_sub : K' ⊆ A := Set.insert_subset ha₀ hKA
    have hL'_sub : L' ⊆ B := Set.insert_subset hb₀ hLB
    have hbm := brunn_minkowski_compact_ennreal hn hK'_comp hK'_ne hL'_comp hL'_ne
    have h1 : r₁ ^ ((1 : ℝ) / n) ≤ (volume K') ^ ((1 : ℝ) / n) :=
      ENNReal.rpow_le_rpow (hKr₁.le.trans (measure_mono (Set.subset_insert a₀ K))) hpos.le
    have h2 : r₂ ^ ((1 : ℝ) / n) ≤ (volume L') ^ ((1 : ℝ) / n) :=
      ENNReal.rpow_le_rpow (hLr₂.le.trans (measure_mono (Set.subset_insert b₀ L))) hpos.le
    have h3 : (volume (K' + L')) ^ ((1 : ℝ) / n) ≤ (volume (A + B)) ^ ((1 : ℝ) / n) :=
      ENNReal.rpow_le_rpow (measure_mono (Set.add_subset_add hK'_sub hL'_sub)) hpos.le
    exact (add_le_add h1 h2).trans (hbm.trans h3)
  -- Handle infinite measure cases directly via translation invariance.
  by_cases hAtop : volume A = ⊤
  · obtain ⟨b, hb⟩ := hB_ne
    have hsub : (fun x => -b + x) ⁻¹' A ⊆ A + B := by
      intro x hx; have : x = (-b + x) + b := by abel
      rw [this]; exact Set.add_mem_add hx hb
    have hAB_top : volume (A + B) = ⊤ :=
      top_unique (by rw [← hAtop, ← measure_preimage_add volume (-b) A]; exact measure_mono hsub)
    rw [hAB_top, ENNReal.top_rpow_of_pos hpos]
    exact le_top
  by_cases hBtop : volume B = ⊤
  · obtain ⟨a, ha⟩ := hA_ne
    have hsub : (fun x => -a + x) ⁻¹' B ⊆ A + B := by
      intro x hx; have : x = a + (-a + x) := by abel
      rw [this]; exact Set.add_mem_add ha hx
    have hAB_top : volume (A + B) = ⊤ :=
      top_unique (by rw [← hBtop, ← measure_preimage_add volume (-a) B]; exact measure_mono hsub)
    rw [hAB_top, ENNReal.top_rpow_of_pos hpos]
    exact le_top
  -- Both `volume A` and `volume B` are finite and positive; scale by `c^n < 1`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc => ?_
  have hcn_lt1 : c ^ n < 1 := by
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_one hc hn_pos
  have hr₁ : c ^ n * volume A < volume A := by
    calc c ^ n * volume A < 1 * volume A := ENNReal.mul_lt_mul_left hA0 hAtop hcn_lt1
      _ = volume A := one_mul _
  have hr₂ : c ^ n * volume B < volume B := by
    calc c ^ n * volume B < 1 * volume B := ENNReal.mul_lt_mul_left hB0 hBtop hcn_lt1
      _ = volume B := one_mul _
  have hcn_rpow : (c ^ n) ^ ((1 : ℝ) / n) = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp [hn_pos.ne']
  have hle := hstep _ _ hr₁ hr₂
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ENNReal.mul_rpow_of_nonneg _ _ hpos.le,
    hcn_rpow, ← mul_add] at hle
  exact hle

/-- **Brunn–Minkowski theorem for finite-measure measurable sets in `Fin n → ℝ` (`.toReal` form)**. -/
theorem brunn_minkowski_measurable {n : ℕ} (hn : 0 < n) {A B : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hA_ne : A.Nonempty) (hB : MeasurableSet B) (hB_ne : B.Nonempty)
    (hAB_fin : volume (A + B) ≠ ⊤) :
    (volume A).toReal ^ ((1 : ℝ) / n) + (volume B).toReal ^ ((1 : ℝ) / n) ≤
      (volume (A + B)).toReal ^ ((1 : ℝ) / n) := by
  have h := brunn_minkowski_measurable_ennreal hn hA hA_ne hB hB_ne
  have hpos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  have hA_fin : volume A ≠ ⊤ := by
    obtain ⟨b, hb⟩ := hB_ne
    have hsub : (fun x => -b + x) ⁻¹' A ⊆ A + B := by
      intro x hx; have : x = (-b + x) + b := by abel
      rw [this]; exact Set.add_mem_add hx hb
    have hle : volume A ≤ volume (A + B) := by
      rw [← measure_preimage_add volume (-b) A]; exact measure_mono hsub
    exact ne_top_of_le_ne_top hAB_fin hle
  have hB_fin : volume B ≠ ⊤ := by
    obtain ⟨a, ha⟩ := hA_ne
    have hsub : (fun x => -a + x) ⁻¹' B ⊆ A + B := by
      intro x hx; have : x = a + (-a + x) := by abel
      rw [this]; exact Set.add_mem_add ha hx
    have hle : volume B ≤ volume (A + B) := by
      rw [← measure_preimage_add volume (-a) B]; exact measure_mono hsub
    exact ne_top_of_le_ne_top hAB_fin hle
  have h1 : ((volume A) ^ ((1 : ℝ) / n) + (volume B) ^ ((1 : ℝ) / n)).toReal ≤
      ((volume (A + B)) ^ ((1 : ℝ) / n)).toReal :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hpos.le hAB_fin) h
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hpos.le hA_fin)
    (ENNReal.rpow_ne_top_of_nonneg hpos.le hB_fin)] at h1
  simpa [ENNReal.toReal_rpow] using h1

/-! ### Step 5: Transfer to `EuclideanSpace ℝ (Fin n)` -/

/-- **Brunn–Minkowski theorem in `EuclideanSpace ℝ (Fin n)` (`ℝ≥0∞` form)** for measurable sets. -/
theorem brunn_minkowski_euclidean_ennreal {n : ℕ} (hn : 0 < n)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA_ne : A.Nonempty) (hB : MeasurableSet B) (hB_ne : B.Nonempty) :
    (volume A) ^ ((1 : ℝ) / n) + (volume B) ^ ((1 : ℝ) / n) ≤
      (volume (A + B)) ^ ((1 : ℝ) / n) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have heA : volume (e '' A) = volume A := by
    rw [← e.preimage_symm, hmp_symm.measure_preimage hA.nullMeasurableSet]
  have heB : volume (e '' B) = volume B := by
    rw [← e.preimage_symm, hmp_symm.measure_preimage hB.nullMeasurableSet]
  have he_add : ∀ x y : EuclideanSpace ℝ (Fin n), e (x + y) = e x + e y := fun _ _ => rfl
  have heAB_eq : e '' (A + B) = e '' A + e '' B := by
    ext x
    simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (he_add a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, he_add a b⟩
  have heAB : volume (e '' A + e '' B) = volume (A + B) := by
    rw [← heAB_eq, ← e.preimage_symm]
    exact hmp_symm.measure_preimage_equiv (A + B)
  have hA' : MeasurableSet (e '' A) := by
    rw [← e.preimage_symm]; exact hA.preimage e.symm.measurable
  have hB' : MeasurableSet (e '' B) := by
    rw [← e.preimage_symm]; exact hB.preimage e.symm.measurable
  rw [← heA, ← heB, ← heAB]
  exact brunn_minkowski_measurable_ennreal hn hA' (hA_ne.image e) hB' (hB_ne.image e)

/-- **Brunn–Minkowski theorem in `EuclideanSpace ℝ (Fin n)` (`.toReal` form)** for compact sets. -/
theorem brunn_minkowski_euclidean_compact {n : ℕ} (hn : 0 < n)
    {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hK_ne : K.Nonempty) (hL : IsCompact L) (hL_ne : L.Nonempty) :
    (volume K).toReal ^ ((1 : ℝ) / n) + (volume L).toReal ^ ((1 : ℝ) / n) ≤
      (volume (K + L)).toReal ^ ((1 : ℝ) / n) := by
  have h := brunn_minkowski_euclidean_ennreal hn hK.measurableSet hK_ne hL.measurableSet hL_ne
  have hpos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  have hK_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hL_fin : volume L ≠ ⊤ := hL.measure_lt_top.ne
  have hKL_fin : volume (K + L) ≠ ⊤ := (hK.add hL).measure_lt_top.ne
  have h1 : ((volume K) ^ ((1 : ℝ) / n) + (volume L) ^ ((1 : ℝ) / n)).toReal ≤
      ((volume (K + L)) ^ ((1 : ℝ) / n)).toReal :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hpos.le hKL_fin) h
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hpos.le hK_fin)
    (ENNReal.rpow_ne_top_of_nonneg hpos.le hL_fin)] at h1
  simpa [ENNReal.toReal_rpow] using h1

end BrunnMinkowski

end
