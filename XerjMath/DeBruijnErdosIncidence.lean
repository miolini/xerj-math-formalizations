module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Bruijn–Erdős Theorem (Incidence Geometry)

This file formalizes the De Bruijn–Erdős theorem (`Q3527056`) for finite linear spaces,
using Conway's counting proof, together with the full characterization of the equality case.

## Main Definitions

* `DeBruijnErdosIncidence.FiniteLinearSpace`: a finite set `points` of at least `2` points
  and a family `lines` of proper subsets of `points`, each of size at least `2`, such that
  every pair of distinct points lies in a unique line.
* `DeBruijnErdosIncidence.FiniteLinearSpace.IsNearPencil`: a finite linear space containing
  a line of size `|P| - 1` (equivalently, one line of size `n - 1` and `n - 1` lines of size `2`
  through the remaining point).
* `DeBruijnErdosIncidence.FiniteLinearSpace.IsProjectivePlane`: a finite linear space in which
  every two distinct lines intersect in a unique point and there exist four points with no
  three collinear.

## Main Results

* `DeBruijnErdosIncidence.de_bruijn_erdos`: in any finite linear space, `|P| ≤ |L|`.
* `DeBruijnErdosIncidence.de_bruijn_erdos_finset`: unpacked `Finset` statement of `|P| ≤ |L|`.
* `DeBruijnErdosIncidence.de_bruijn_erdos_eq_iff`: `|L| = |P|` if and only if the linear space
  is either a near-pencil or a finite projective plane.
* `DeBruijnErdosIncidence.isProjectivePlane_order`: every finite projective plane has an order
  `q ≥ 2` such that every line has `q + 1` points, every point lies on `q + 1` lines, and
  `|P| = |L| = q^2 + q + 1`.
-/

public section

namespace DeBruijnErdosIncidence

/-- A finite linear space: a finite set `points` (with `|points| ≥ 2`) and a family `lines` of
proper subsets of `points`, each of cardinality at least `2`, such that every pair of distinct
points lies in a unique line. -/
structure FiniteLinearSpace (α : Type*) [DecidableEq α] where
  points : Finset α
  lines : Finset (Finset α)
  two_le_card_points : 2 ≤ points.card
  subset_points : ∀ ℓ ∈ lines, ℓ ⊆ points
  proper_line : ∀ ℓ ∈ lines, ℓ ≠ points
  two_le_card_line : ∀ ℓ ∈ lines, 2 ≤ ℓ.card
  unique_line : ∀ p ∈ points, ∀ q ∈ points, p ≠ q → ∃! ℓ ∈ lines, p ∈ ℓ ∧ q ∈ ℓ

namespace FiniteLinearSpace

variable {α : Type*} [DecidableEq α] (S : FiniteLinearSpace α)

/-- The set of lines passing through a point `p`. -/
def linesThrough (p : α) : Finset (Finset α) :=
  S.lines.filter (fun ℓ => p ∈ ℓ)

/-- The number of lines passing through a point `p`. -/
def degree (p : α) : ℕ :=
  (S.linesThrough p).card

/-- A finite linear space is a **near-pencil** if it has a line containing all points except one. -/
def IsNearPencil : Prop :=
  ∃ ℓ₀ ∈ S.lines, ℓ₀.card = S.points.card - 1

/-- A finite linear space is a **finite projective plane** if every two distinct lines intersect
in a unique point and there exist four points with no three collinear. -/
def IsProjectivePlane : Prop :=
  (∀ ℓ₁ ∈ S.lines, ∀ ℓ₂ ∈ S.lines, ℓ₁ ≠ ℓ₂ → ∃! p ∈ S.points, p ∈ ℓ₁ ∧ p ∈ ℓ₂) ∧
  (∃ a ∈ S.points, ∃ b ∈ S.points, ∃ c ∈ S.points, ∃ d ∈ S.points,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ∀ ℓ ∈ S.lines,
      ¬(a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ) ∧
      ¬(a ∈ ℓ ∧ b ∈ ℓ ∧ d ∈ ℓ) ∧
      ¬(a ∈ ℓ ∧ c ∈ ℓ ∧ d ∈ ℓ) ∧
      ¬(b ∈ ℓ ∧ c ∈ ℓ ∧ d ∈ ℓ))

private lemma line_ssubset_points {ℓ : Finset α} (hℓ : ℓ ∈ S.lines) : ℓ ⊂ S.points :=
  Finset.ssubset_iff_subset_ne.mpr ⟨S.subset_points ℓ hℓ, S.proper_line ℓ hℓ⟩

private lemma card_line_lt_card_points {ℓ : Finset α} (hℓ : ℓ ∈ S.lines) :
    ℓ.card < S.points.card :=
  Finset.card_lt_card (S.line_ssubset_points hℓ)

private lemma exists_point_not_mem {ℓ : Finset α} (hℓ : ℓ ∈ S.lines) :
    ∃ p ∈ S.points, p ∉ ℓ :=
  Finset.exists_of_ssubset (S.line_ssubset_points hℓ)

private lemma lines_nonempty : S.lines.Nonempty := by
  have h2 : 1 < S.points.card := lt_of_lt_of_le (by norm_num) S.two_le_card_points
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
  obtain ⟨ℓ, ⟨hℓ, _, _⟩, _⟩ := S.unique_line p hp q hq hpq
  exact ⟨ℓ, hℓ⟩

private lemma three_le_card_points : 3 ≤ S.points.card := by
  obtain ⟨ℓ, hℓ⟩ := S.lines_nonempty
  have h1 := S.two_le_card_line ℓ hℓ
  have h2 := S.card_line_lt_card_points hℓ
  omega

private lemma eq_of_two_mem {ℓ₁ ℓ₂ : Finset α} (hℓ₁ : ℓ₁ ∈ S.lines) (hℓ₂ : ℓ₂ ∈ S.lines)
    {p q : α} (hpq : p ≠ q) (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  have hp : p ∈ S.points := S.subset_points ℓ₁ hℓ₁ hp₁
  have hq : q ∈ S.points := S.subset_points ℓ₁ hℓ₁ hq₁
  obtain ⟨ℓ, _, huniq⟩ := S.unique_line p hp q hq hpq
  have e1 : ℓ₁ = ℓ := huniq ℓ₁ ⟨hℓ₁, hp₁, hq₁⟩
  have e2 : ℓ₂ = ℓ := huniq ℓ₂ ⟨hℓ₂, hp₂, hq₂⟩
  exact e1.trans e2.symm

private lemma exists_line_not_mem {p : α} (_hp : p ∈ S.points) :
    ∃ ℓ ∈ S.lines, p ∉ ℓ := by
  obtain ⟨ℓ, hℓ⟩ := S.lines_nonempty
  by_cases hpℓ : p ∈ ℓ
  · obtain ⟨q, hq, hqℓ⟩ := S.exists_point_not_mem hℓ
    have h1 : 1 < ℓ.card := lt_of_lt_of_le (by norm_num) (S.two_le_card_line ℓ hℓ)
    obtain ⟨x, hxℓ, y, hyℓ, hxy⟩ := Finset.one_lt_card.mp h1
    have ⟨z, hzℓ, hzp⟩ : ∃ z ∈ ℓ, z ≠ p := by
      by_cases hxp : x = p
      · exact ⟨y, hyℓ, by rw [← hxp]; exact hxy.symm⟩
      · exact ⟨x, hxℓ, hxp⟩
    have hz : z ∈ S.points := S.subset_points ℓ hℓ hzℓ
    have hqz : q ≠ z := fun h => hqℓ (h ▸ hzℓ)
    obtain ⟨ℓ', ⟨hℓ', hqℓ', hzℓ'⟩, _⟩ := S.unique_line q hq z hz hqz
    refine ⟨ℓ', hℓ', fun hpℓ' => ?_⟩
    have heq : ℓ' = ℓ := S.eq_of_two_mem hℓ' hℓ hzp.symm hpℓ' hzℓ' hpℓ hzℓ
    exact hqℓ (heq ▸ hqℓ')
  · exact ⟨ℓ, hℓ, hpℓ⟩

private lemma degree_lt_card_lines {p : α} (hp : p ∈ S.points) :
    S.degree p < S.lines.card := by
  obtain ⟨ℓ, hℓ, hpℓ⟩ := S.exists_line_not_mem hp
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  have : ℓ ∈ S.linesThrough p := heq.symm ▸ hℓ
  exact hpℓ (Finset.mem_filter.mp this).2

/-- For any point `p` not on a line `ℓ`, the number of lines through `p` is at least `|ℓ|`,
since each point `q ∈ ℓ` determines a distinct line through `p`. -/
lemma card_line_le_degree {p : α} {ℓ : Finset α}
    (hp : p ∈ S.points) (hℓ : ℓ ∈ S.lines) (hpℓ : p ∉ ℓ) :
    ℓ.card ≤ S.degree p := by
  classical
  have hfun : ∀ q ∈ ℓ, ∃ ℓ' ∈ S.linesThrough p, q ∈ ℓ' := by
    intro q hqℓ
    have hq : q ∈ S.points := S.subset_points ℓ hℓ hqℓ
    have hpq : p ≠ q := fun h => hpℓ (h ▸ hqℓ)
    obtain ⟨ℓ', ⟨hℓ', hpℓ', hqℓ'⟩, _⟩ := S.unique_line p hp q hq hpq
    exact ⟨ℓ', Finset.mem_filter.mpr ⟨hℓ', hpℓ'⟩, hqℓ'⟩
  let f : α → Finset α := fun q =>
    if hq : q ∈ ℓ then (hfun q hq).choose else ∅
  have hf_mem : ∀ q ∈ ℓ, f q ∈ S.linesThrough p := by
    intro q hq
    simp only [f, hq, ↓reduceDIte]
    exact (hfun q hq).choose_spec.1
  have hf_q : ∀ q ∈ ℓ, q ∈ f q := by
    intro q hq
    simp only [f, hq, ↓reduceDIte]
    exact (hfun q hq).choose_spec.2
  have hf_inj : Set.InjOn f ℓ := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    by_contra hne
    have h1 := hf_mem q₁ hq₁
    have hℓ₁ : f q₁ ∈ S.lines := (Finset.mem_filter.mp h1).1
    have hp₁ : p ∈ f q₁ := (Finset.mem_filter.mp h1).2
    have hq₁' : q₁ ∈ f q₁ := hf_q q₁ hq₁
    have hq₂' : q₂ ∈ f q₁ := hfeq ▸ hf_q q₂ hq₂
    have heq : f q₁ = ℓ := S.eq_of_two_mem hℓ₁ hℓ hne hq₁' hq₂' hq₁ hq₂
    exact hpℓ (heq ▸ hp₁)
  calc ℓ.card = (ℓ.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (S.linesThrough p).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)

private lemma two_le_degree {p : α} (hp : p ∈ S.points) : 2 ≤ S.degree p := by
  obtain ⟨ℓ, hℓ, hpℓ⟩ := S.exists_line_not_mem hp
  exact le_trans (S.two_le_card_line ℓ hℓ) (S.card_line_le_degree hp hℓ hpℓ)

/-- Equality `|ℓ| = r(p)` for `p ∉ ℓ` holds iff every line through `p` intersects `ℓ`. -/
private lemma card_line_eq_degree_iff_all_meet {p : α} {ℓ : Finset α}
    (hp : p ∈ S.points) (hℓ : ℓ ∈ S.lines) (hpℓ : p ∉ ℓ) :
    ℓ.card = S.degree p ↔ ∀ ℓ' ∈ S.linesThrough p, (ℓ' ∩ ℓ).Nonempty := by
  classical
  have hfun : ∀ q ∈ ℓ, ∃ ℓ' ∈ S.linesThrough p, q ∈ ℓ' := by
    intro q hqℓ
    have hq : q ∈ S.points := S.subset_points ℓ hℓ hqℓ
    have hpq : p ≠ q := fun h => hpℓ (h ▸ hqℓ)
    obtain ⟨ℓ', ⟨hℓ', hpℓ', hqℓ'⟩, _⟩ := S.unique_line p hp q hq hpq
    exact ⟨ℓ', Finset.mem_filter.mpr ⟨hℓ', hpℓ'⟩, hqℓ'⟩
  let f : α → Finset α := fun q =>
    if hq : q ∈ ℓ then (hfun q hq).choose else ∅
  have hf_mem : ∀ q ∈ ℓ, f q ∈ S.linesThrough p := by
    intro q hq; simp only [f, hq, ↓reduceDIte]; exact (hfun q hq).choose_spec.1
  have hf_q : ∀ q ∈ ℓ, q ∈ f q := by
    intro q hq; simp only [f, hq, ↓reduceDIte]; exact (hfun q hq).choose_spec.2
  have hf_inj : Set.InjOn f ℓ := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    by_contra hne
    have h1 := hf_mem q₁ hq₁
    have heq : f q₁ = ℓ := S.eq_of_two_mem (Finset.mem_filter.mp h1).1 hℓ hne
      (hf_q q₁ hq₁) (hfeq ▸ hf_q q₂ hq₂) hq₁ hq₂
    exact hpℓ (heq ▸ (Finset.mem_filter.mp h1).2)
  have hsub : ℓ.image f ⊆ S.linesThrough p := Finset.image_subset_iff.mpr hf_mem
  have hcard : (ℓ.image f).card = ℓ.card := Finset.card_image_of_injOn hf_inj
  constructor
  · intro heq ℓ' hℓ'
    have himg : ℓ.image f = S.linesThrough p :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, heq]; rfl)
    rw [← himg] at hℓ'
    obtain ⟨q, hqℓ, hfq⟩ := Finset.mem_image.mp hℓ'
    exact ⟨q, Finset.mem_inter.mpr ⟨hfq ▸ hf_q q hqℓ, hqℓ⟩⟩
  · intro hmeet
    have himg : ℓ.image f = S.linesThrough p := by
      apply Finset.Subset.antisymm hsub
      intro ℓ' hℓ'
      obtain ⟨q, hq⟩ := hmeet ℓ' hℓ'
      obtain ⟨hqℓ', hqℓ⟩ := Finset.mem_inter.mp hq
      have hfq_mem := hf_mem q hqℓ
      have hpq : p ≠ q := fun h => hpℓ (h ▸ hqℓ)
      have heq : f q = ℓ' := S.eq_of_two_mem (Finset.mem_filter.mp hfq_mem).1
        (Finset.mem_filter.mp hℓ').1 hpq (Finset.mem_filter.mp hfq_mem).2 (hf_q q hqℓ)
        (Finset.mem_filter.mp hℓ').2 hqℓ'
      exact Finset.mem_image.mpr ⟨q, hqℓ, heq⟩
    rw [← hcard, himg]; rfl

/-- Double counting incident pairs: `∑_{ℓ ∈ L} |ℓ| = ∑_{p ∈ P} r(p)`. -/
private lemma sum_card_lines_eq_sum_degree :
    ∑ ℓ ∈ S.lines, ℓ.card = ∑ p ∈ S.points, S.degree p := by
  have h1 : ∑ ℓ ∈ S.lines, ℓ.card =
      ∑ ℓ ∈ S.lines, ∑ p ∈ S.points, if p ∈ ℓ then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (S.subset_points ℓ hℓ), Nat.cast_id]
  have h2 : ∑ p ∈ S.points, S.degree p =
      ∑ p ∈ S.points, ∑ ℓ ∈ S.lines, if p ∈ ℓ then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    simp [degree, linesThrough]
  rw [h1, h2, Finset.sum_comm]

/-- Conway's non-incident pair sum on the line side equals `∑_{ℓ ∈ L} |ℓ|`. -/
private lemma sum_noninc_line_side :
    ∑ ℓ ∈ S.lines, ∑ _p ∈ S.points.filter (fun p => p ∉ ℓ),
      ((ℓ.card : ℚ) / ((S.points.card : ℚ) - (ℓ.card : ℚ))) =
    ∑ ℓ ∈ S.lines, (ℓ.card : ℚ) := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_not : (S.points.filter (fun p => p ∉ ℓ)).card = S.points.card - ℓ.card := by
    have hsub := S.subset_points ℓ hℓ
    have hpart := Finset.card_filter_add_card_filter_not (s := S.points) (p := fun p => p ∈ ℓ)
    have hmem : (S.points.filter (fun p => p ∈ ℓ)).card = ℓ.card := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    omega
  rw [hcard_not]
  have hlt : ℓ.card < S.points.card := S.card_line_lt_card_points hℓ
  have hne : (S.points.card : ℚ) - (ℓ.card : ℚ) ≠ 0 := by
    have : (ℓ.card : ℚ) < (S.points.card : ℚ) := Nat.cast_lt.mpr hlt
    linarith
  rw [Nat.cast_sub (le_of_lt hlt)]
  exact mul_div_cancel₀ _ hne

/-- Conway's non-incident pair sum on the point side equals `∑_{p ∈ P} r(p)`. -/
private lemma sum_noninc_point_side :
    ∑ p ∈ S.points, ∑ _ℓ ∈ S.lines.filter (fun ℓ => p ∉ ℓ),
      ((S.degree p : ℚ) / ((S.lines.card : ℚ) - (S.degree p : ℚ))) =
    ∑ p ∈ S.points, (S.degree p : ℚ) := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_not : (S.lines.filter (fun ℓ => p ∉ ℓ)).card = S.lines.card - S.degree p := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S.lines) (p := fun ℓ => p ∈ ℓ)
    change S.degree p + (S.lines.filter (fun ℓ => p ∉ ℓ)).card = S.lines.card at hpart
    omega
  rw [hcard_not]
  have hlt : S.degree p < S.lines.card := S.degree_lt_card_lines hp
  have hne : (S.lines.card : ℚ) - (S.degree p : ℚ) ≠ 0 := by
    have : (S.degree p : ℚ) < (S.lines.card : ℚ) := Nat.cast_lt.mpr hlt
    linarith
  rw [Nat.cast_sub (le_of_lt hlt)]
  exact mul_div_cancel₀ _ hne

/-- The set of non-incident pairs `(p, ℓ)` with `p ∈ P`, `ℓ ∈ L`, `p ∉ ℓ`. -/
private def nonIncPairs : Finset (α × Finset α) :=
  (S.points ×ˢ S.lines).filter (fun x => x.1 ∉ x.2)

private lemma nonIncPairs_nonempty : S.nonIncPairs.Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := S.lines_nonempty
  obtain ⟨p, hp, hpℓ⟩ := S.exists_point_not_mem hℓ
  exact ⟨(p, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩, hpℓ⟩⟩

private lemma sum_nonIncPairs_line :
    ∑ x ∈ S.nonIncPairs, ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) =
    ∑ ℓ ∈ S.lines, (ℓ.card : ℚ) := by
  rw [← S.sum_noninc_line_side]
  rw [nonIncPairs, Finset.sum_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.sum_filter]

private lemma sum_nonIncPairs_point :
    ∑ x ∈ S.nonIncPairs, ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) =
    ∑ p ∈ S.points, (S.degree p : ℚ) := by
  rw [← S.sum_noninc_point_side]
  rw [nonIncPairs, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_filter]

/-- **De Bruijn–Erdős Theorem**: In any finite linear space, the number of lines is at least
the number of points (`|P| ≤ |L|`). -/
theorem de_bruijn_erdos : S.points.card ≤ S.lines.card := by
  by_contra hlt
  push Not at hlt
  have hsum_eq :
      ∑ x ∈ S.nonIncPairs, ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) =
      ∑ x ∈ S.nonIncPairs, ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) := by
    rw [S.sum_nonIncPairs_line, S.sum_nonIncPairs_point]
    exact_mod_cast S.sum_card_lines_eq_sum_degree
  have hterm_lt : ∀ x ∈ S.nonIncPairs,
      ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) <
      ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) := by
    intro ⟨p, ℓ⟩ hx
    simp only [nonIncPairs, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hp, hℓ⟩, hpℓ⟩ := hx
    have hk_le_r : (ℓ.card : ℚ) ≤ (S.degree p : ℚ) :=
      Nat.cast_le.mpr (S.card_line_le_degree hp hℓ hpℓ)
    have hk_pos : (0 : ℚ) < (ℓ.card : ℚ) := by
      have := S.two_le_card_line ℓ hℓ; positivity
    have hdenom_p : (0 : ℚ) < (S.lines.card : ℚ) - (S.degree p : ℚ) := by
      have : (S.degree p : ℚ) < (S.lines.card : ℚ) := Nat.cast_lt.mpr (S.degree_lt_card_lines hp)
      linarith
    have hdenom_l : (0 : ℚ) < (S.points.card : ℚ) - (ℓ.card : ℚ) := by
      have : (ℓ.card : ℚ) < (S.points.card : ℚ) :=
        Nat.cast_lt.mpr (S.card_line_lt_card_points hℓ)
      linarith
    have hm_lt_n : (S.lines.card : ℚ) < (S.points.card : ℚ) := Nat.cast_lt.mpr hlt
    rw [div_lt_div_iff₀ hdenom_l hdenom_p]
    nlinarith
  have hsum_lt :
      ∑ x ∈ S.nonIncPairs, ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) <
      ∑ x ∈ S.nonIncPairs, ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) :=
    Finset.sum_lt_sum_of_nonempty S.nonIncPairs_nonempty hterm_lt
  linarith

/-- Equality `|L| = |P|` implies `|ℓ| = r(p)` for every non-incident pair `(p, ℓ)`. -/
private lemma card_line_eq_degree_of_eq (heq : S.lines.card = S.points.card)
    {p : α} {ℓ : Finset α} (hp : p ∈ S.points) (hℓ : ℓ ∈ S.lines) (hpℓ : p ∉ ℓ) :
    ℓ.card = S.degree p := by
  have hsum_eq :
      ∑ x ∈ S.nonIncPairs, ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) =
      ∑ x ∈ S.nonIncPairs, ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) := by
    rw [S.sum_nonIncPairs_line, S.sum_nonIncPairs_point]
    exact_mod_cast S.sum_card_lines_eq_sum_degree
  have hle : ∀ x ∈ S.nonIncPairs,
      ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) ≤
      ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) := by
    intro ⟨p', ℓ'⟩ hx
    simp only [nonIncPairs, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hp', hℓ'⟩, hp'ℓ'⟩ := hx
    have hk_le_r : (ℓ'.card : ℚ) ≤ (S.degree p' : ℚ) :=
      Nat.cast_le.mpr (S.card_line_le_degree hp' hℓ' hp'ℓ')
    have hdenom_p : (0 : ℚ) < (S.lines.card : ℚ) - (S.degree p' : ℚ) := by
      have : (S.degree p' : ℚ) < (S.lines.card : ℚ) :=
        Nat.cast_lt.mpr (S.degree_lt_card_lines hp')
      linarith
    have hdenom_l : (0 : ℚ) < (S.points.card : ℚ) - (ℓ'.card : ℚ) := by
      have : (ℓ'.card : ℚ) < (S.points.card : ℚ) :=
        Nat.cast_lt.mpr (S.card_line_lt_card_points hℓ')
      linarith
    rw [div_le_div_iff₀ hdenom_l hdenom_p, heq]
    nlinarith
  have hx0 : (p, ℓ) ∈ S.nonIncPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩, hpℓ⟩
  have hterm_eq :
      ((ℓ.card : ℚ) / ((S.points.card : ℚ) - (ℓ.card : ℚ))) =
      ((S.degree p : ℚ) / ((S.lines.card : ℚ) - (S.degree p : ℚ))) :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq (p, ℓ) hx0
  have hdenom_p : (0 : ℚ) < (S.lines.card : ℚ) - (S.degree p : ℚ) := by
    have : (S.degree p : ℚ) < (S.lines.card : ℚ) := Nat.cast_lt.mpr (S.degree_lt_card_lines hp)
    linarith
  have hdenom_l : (0 : ℚ) < (S.points.card : ℚ) - (ℓ.card : ℚ) := by
    have : (ℓ.card : ℚ) < (S.points.card : ℚ) :=
      Nat.cast_lt.mpr (S.card_line_lt_card_points hℓ)
    linarith
  rw [div_eq_div_iff (ne_of_gt hdenom_l) (ne_of_gt hdenom_p), heq] at hterm_eq
  have hn_pos : (0 : ℚ) < (S.points.card : ℚ) := by
    have := S.two_le_card_points; positivity
  have hcast : (ℓ.card : ℚ) = (S.degree p : ℚ) := by nlinarith
  exact_mod_cast hcast

/-- Conversely, if `|ℓ| = r(p)` for every non-incident pair `(p, ℓ)`, then `|L| = |P|`. -/
private lemma eq_of_card_line_eq_degree
    (h : ∀ p ∈ S.points, ∀ ℓ ∈ S.lines, p ∉ ℓ → ℓ.card = S.degree p) :
    S.lines.card = S.points.card := by
  apply le_antisymm _ S.de_bruijn_erdos
  by_contra hgt
  push Not at hgt
  have hsum_eq :
      ∑ x ∈ S.nonIncPairs, ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) =
      ∑ x ∈ S.nonIncPairs, ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) := by
    rw [S.sum_nonIncPairs_line, S.sum_nonIncPairs_point]
    exact_mod_cast S.sum_card_lines_eq_sum_degree
  have hterm_gt : ∀ x ∈ S.nonIncPairs,
      ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) <
      ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) := by
    intro ⟨p, ℓ⟩ hx
    simp only [nonIncPairs, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hp, hℓ⟩, hpℓ⟩ := hx
    have heq_kr : (ℓ.card : ℚ) = (S.degree p : ℚ) := Nat.cast_inj.mpr (h p hp ℓ hℓ hpℓ)
    have hk_pos : (0 : ℚ) < (ℓ.card : ℚ) := by
      have := S.two_le_card_line ℓ hℓ; positivity
    have hdenom_p : (0 : ℚ) < (S.lines.card : ℚ) - (S.degree p : ℚ) := by
      have : (S.degree p : ℚ) < (S.lines.card : ℚ) := Nat.cast_lt.mpr (S.degree_lt_card_lines hp)
      linarith
    have hdenom_l : (0 : ℚ) < (S.points.card : ℚ) - (ℓ.card : ℚ) := by
      have : (ℓ.card : ℚ) < (S.points.card : ℚ) :=
        Nat.cast_lt.mpr (S.card_line_lt_card_points hℓ)
      linarith
    have hn_lt_m : (S.points.card : ℚ) < (S.lines.card : ℚ) := Nat.cast_lt.mpr hgt
    rw [div_lt_div_iff₀ hdenom_p hdenom_l]
    nlinarith
  have hsum_gt :
      ∑ x ∈ S.nonIncPairs, ((S.degree x.1 : ℚ) / ((S.lines.card : ℚ) - (S.degree x.1 : ℚ))) <
      ∑ x ∈ S.nonIncPairs, ((x.2.card : ℚ) / ((S.points.card : ℚ) - (x.2.card : ℚ))) :=
    Finset.sum_lt_sum_of_nonempty S.nonIncPairs_nonempty hterm_gt
  linarith

/-- `|L| = |P|` if and only if every two distinct lines intersect (in a unique point). -/
lemma eq_iff_all_lines_intersect :
    S.lines.card = S.points.card ↔
    ∀ ℓ₁ ∈ S.lines, ∀ ℓ₂ ∈ S.lines, ℓ₁ ≠ ℓ₂ → ∃! p ∈ S.points, p ∈ ℓ₁ ∧ p ∈ ℓ₂ := by
  constructor
  · intro heq ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    have hsub : ¬(ℓ₁ ⊆ ℓ₂) := by
      intro h
      have h1 : 1 < ℓ₁.card := lt_of_lt_of_le (by norm_num) (S.two_le_card_line ℓ₁ hℓ₁)
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      exact hne (S.eq_of_two_mem hℓ₁ hℓ₂ hxy hx hy (h hx) (h hy))
    obtain ⟨p, hp₁, hp₂⟩ := Finset.not_subset.mp hsub
    have hp : p ∈ S.points := S.subset_points ℓ₁ hℓ₁ hp₁
    have hkr := S.card_line_eq_degree_of_eq heq hp hℓ₂ hp₂
    have hmeet := (S.card_line_eq_degree_iff_all_meet hp hℓ₂ hp₂).mp hkr
    obtain ⟨q, hq⟩ := hmeet ℓ₁ (Finset.mem_filter.mpr ⟨hℓ₁, hp₁⟩)
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_inter.mp hq
    refine ⟨q, ⟨S.subset_points ℓ₁ hℓ₁ hq₁, hq₁, hq₂⟩, fun r ⟨_, hr₁, hr₂⟩ => ?_⟩
    by_contra hrq
    exact hne (S.eq_of_two_mem hℓ₁ hℓ₂ hrq hr₁ hq₁ hr₂ hq₂)
  · intro hall
    apply S.eq_of_card_line_eq_degree
    intro p hp ℓ hℓ hpℓ
    rw [S.card_line_eq_degree_iff_all_meet hp hℓ hpℓ]
    intro ℓ' hℓ'
    obtain ⟨hℓ'_mem, hpℓ'⟩ := Finset.mem_filter.mp hℓ'
    have hne : ℓ' ≠ ℓ := fun h => hpℓ (h ▸ hpℓ')
    obtain ⟨q, ⟨_, hq₁, hq₂⟩, _⟩ := hall ℓ' hℓ'_mem ℓ hℓ hne
    exact ⟨q, Finset.mem_inter.mpr ⟨hq₁, hq₂⟩⟩

/-- In a near-pencil, every two distinct lines intersect in a unique point. -/
private lemma nearPencil_all_lines_intersect (h : S.IsNearPencil) :
    ∀ ℓ₁ ∈ S.lines, ∀ ℓ₂ ∈ S.lines, ℓ₁ ≠ ℓ₂ → ∃! p ∈ S.points, p ∈ ℓ₁ ∧ p ∈ ℓ₂ := by
  obtain ⟨ℓ₀, hℓ₀, hcard₀⟩ := h
  obtain ⟨p₀, hp₀, hp₀ℓ₀⟩ := S.exists_point_not_mem hℓ₀
  have hℓ₀_eq : ℓ₀ = S.points.erase p₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxp => hp₀ℓ₀ (hxp ▸ hx), S.subset_points ℓ₀ hℓ₀ hx⟩
    · rw [Finset.card_erase_of_mem hp₀, hcard₀]
  have hother : ∀ ℓ ∈ S.lines, ℓ ≠ ℓ₀ → p₀ ∈ ℓ ∧ ∃ q ∈ ℓ₀, ℓ = {p₀, q} := by
    intro ℓ hℓ hne
    have hcard_inter : (ℓ ∩ ℓ₀).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨hxℓ, hx₀⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyℓ, hy₀⟩ := Finset.mem_inter.mp hy
      exact hne (S.eq_of_two_mem hℓ hℓ₀ hxy hxℓ hyℓ hx₀ hy₀)
    have hsub_ins : ℓ ⊆ insert p₀ ℓ₀ := by
      intro x hx
      have hxP := S.subset_points ℓ hℓ hx
      by_cases hxp : x = p₀
      · exact Finset.mem_insert_self p₀ ℓ₀ |> fun h => hxp ▸ h
      · exact Finset.mem_insert_of_mem (hℓ₀_eq ▸ Finset.mem_erase.mpr ⟨hxp, hxP⟩)
    have hp₀_mem : p₀ ∈ ℓ := by
      by_contra hnot
      have hsub : ℓ ⊆ ℓ₀ := by
        intro x hx
        rcases Finset.mem_insert.mp (hsub_ins hx) with rfl | hx₀
        · exact absurd hx hnot
        · exact hx₀
      have : ℓ.card ≤ 1 := by
        rw [← Finset.inter_eq_left.mpr hsub]; exact hcard_inter
      have := S.two_le_card_line ℓ hℓ
      omega
    have h1 : 1 < ℓ.card := lt_of_lt_of_le (by norm_num) (S.two_le_card_line ℓ hℓ)
    obtain ⟨x, hxℓ, y, hyℓ, hxy⟩ := Finset.one_lt_card.mp h1
    obtain ⟨q, hqℓ, hqp⟩ : ∃ q ∈ ℓ, q ≠ p₀ := by
      by_cases hxp : x = p₀
      · exact ⟨y, hyℓ, by rw [← hxp]; exact hxy.symm⟩
      · exact ⟨x, hxℓ, hxp⟩
    have hq₀ : q ∈ ℓ₀ := by
      rcases Finset.mem_insert.mp (hsub_ins hqℓ) with rfl | hq₀
      · exact absurd rfl hqp
      · exact hq₀
    refine ⟨hp₀_mem, q, hq₀, ?_⟩
    apply Finset.Subset.antisymm
    · intro z hzℓ
      rcases Finset.mem_insert.mp (hsub_ins hzℓ) with rfl | hz₀
      · exact Finset.mem_insert_self _ _
      · have hzq : z = q := by
          by_contra hzne
          exact hne (S.eq_of_two_mem hℓ hℓ₀ hzne hzℓ hqℓ hz₀ hq₀)
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzq)
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hp₀_mem
      · rw [Finset.mem_singleton.mp hz]; exact hqℓ
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  by_cases h1 : ℓ₁ = ℓ₀
  · subst h1
    obtain ⟨_, q, hq₀, rfl⟩ := hother ℓ₂ hℓ₂ hne.symm
    refine ⟨q, ⟨S.subset_points ℓ₁ hℓ₁ hq₀, hq₀, by simp⟩, fun r ⟨_, hr₁, hr₂⟩ => ?_⟩
    rcases Finset.mem_insert.mp hr₂ with rfl | hrq
    · exact absurd hr₁ hp₀ℓ₀
    · exact Finset.mem_singleton.mp hrq
  · by_cases h2 : ℓ₂ = ℓ₀
    · subst h2
      obtain ⟨_, q, hq₀, rfl⟩ := hother ℓ₁ hℓ₁ hne
      refine ⟨q, ⟨S.subset_points ℓ₂ hℓ₂ hq₀, by simp, hq₀⟩, fun r ⟨_, hr₁, hr₂⟩ => ?_⟩
      rcases Finset.mem_insert.mp hr₁ with rfl | hrq
      · exact absurd hr₂ hp₀ℓ₀
      · exact Finset.mem_singleton.mp hrq
    · obtain ⟨hp₁, _, _, _⟩ := hother ℓ₁ hℓ₁ h1
      obtain ⟨hp₂, _, _, _⟩ := hother ℓ₂ hℓ₂ h2
      refine ⟨p₀, ⟨hp₀, hp₁, hp₂⟩, fun r ⟨_, hr₁, hr₂⟩ => ?_⟩
      by_contra hrp
      exact hne (S.eq_of_two_mem hℓ₁ hℓ₂ hrp hr₁ hp₁ hr₂ hp₂)

/-- Explicit structural characterization of a near-pencil: there is a point `p₀ ∈ P` such that
the lines are `P \ {p₀}` together with all pairs `{p₀, q}` for `q ∈ P \ {p₀}`. -/
lemma isNearPencil_iff :
    S.IsNearPencil ↔
    ∃ p₀ ∈ S.points,
      S.lines = insert (S.points.erase p₀)
        ((S.points.erase p₀).image (fun q => ({p₀, q} : Finset α))) := by
  constructor
  · rintro ⟨ℓ₀, hℓ₀, hcard₀⟩
    obtain ⟨p₀, hp₀, hp₀ℓ₀⟩ := S.exists_point_not_mem hℓ₀
    have hℓ₀_eq : ℓ₀ = S.points.erase p₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxp => hp₀ℓ₀ (hxp ▸ hx), S.subset_points ℓ₀ hℓ₀ hx⟩
      · rw [Finset.card_erase_of_mem hp₀, hcard₀]
    refine ⟨p₀, hp₀, ?_⟩
    apply Finset.Subset.antisymm
    · intro ℓ hℓ
      by_cases h : ℓ = ℓ₀
      · rw [h, hℓ₀_eq]; exact Finset.mem_insert_self _ _
      · have hcard_inter : (ℓ ∩ ℓ₀).card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
          exact h (S.eq_of_two_mem hℓ hℓ₀ hxy (Finset.mem_inter.mp hx).1
            (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)
        have hsub_ins : ℓ ⊆ insert p₀ ℓ₀ := by
          intro x hx
          by_cases hxp : x = p₀
          · exact hxp ▸ Finset.mem_insert_self p₀ ℓ₀
          · exact Finset.mem_insert_of_mem
              (hℓ₀_eq ▸ Finset.mem_erase.mpr ⟨hxp, S.subset_points ℓ hℓ hx⟩)
        have hp₀_mem : p₀ ∈ ℓ := by
          by_contra hnot
          have hsub : ℓ ⊆ ℓ₀ := fun x hx =>
            (Finset.mem_insert.mp (hsub_ins hx)).resolve_left (fun hxp => hnot (hxp ▸ hx))
          have : ℓ.card ≤ 1 := by rw [← Finset.inter_eq_left.mpr hsub]; exact hcard_inter
          have := S.two_le_card_line ℓ hℓ
          omega
        have h1 : 1 < ℓ.card := lt_of_lt_of_le (by norm_num) (S.two_le_card_line ℓ hℓ)
        obtain ⟨x, hxℓ, y, hyℓ, hxy⟩ := Finset.one_lt_card.mp h1
        obtain ⟨q, hqℓ, hqp⟩ : ∃ q ∈ ℓ, q ≠ p₀ := by
          by_cases hxp : x = p₀
          · exact ⟨y, hyℓ, by rw [← hxp]; exact hxy.symm⟩
          · exact ⟨x, hxℓ, hxp⟩
        have hq₀ : q ∈ ℓ₀ :=
          (Finset.mem_insert.mp (hsub_ins hqℓ)).resolve_left hqp
        have hℓ_eq : ℓ = {p₀, q} := by
          apply Finset.Subset.antisymm
          · intro z hzℓ
            rcases Finset.mem_insert.mp (hsub_ins hzℓ) with rfl | hz₀
            · exact Finset.mem_insert_self _ _
            · have hzq : z = q := by
                by_contra hzne
                exact h (S.eq_of_two_mem hℓ hℓ₀ hzne hzℓ hqℓ hz₀ hq₀)
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzq)
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hp₀_mem
            · exact (Finset.mem_singleton.mp hz) ▸ hqℓ
        rw [hℓ_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hℓ₀_eq ▸ hq₀, rfl⟩)
    · intro ℓ hℓ
      rcases Finset.mem_insert.mp hℓ with rfl | himg
      · exact hℓ₀_eq ▸ hℓ₀
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp himg
        have hqp : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
        have hqP : q ∈ S.points := (Finset.mem_erase.mp hq).2
        obtain ⟨ℓ', ⟨hℓ', hp₀ℓ', hqℓ'⟩, _⟩ := S.unique_line p₀ hp₀ q hqP hqp
        have hne : ℓ' ≠ ℓ₀ := fun heq => hp₀ℓ₀ (heq ▸ hp₀ℓ')
        have hsub_ins : ℓ' ⊆ insert p₀ ℓ₀ := by
          intro x hx
          by_cases hxp : x = p₀
          · exact hxp ▸ Finset.mem_insert_self p₀ ℓ₀
          · exact Finset.mem_insert_of_mem
              (hℓ₀_eq ▸ Finset.mem_erase.mpr ⟨hxp, S.subset_points ℓ' hℓ' hx⟩)
        have hℓ'_eq : ℓ' = {p₀, q} := by
          apply Finset.Subset.antisymm
          · intro z hzℓ'
            rcases Finset.mem_insert.mp (hsub_ins hzℓ') with rfl | hz₀
            · exact Finset.mem_insert_self _ _
            · have hzq : z = q := by
                by_contra hzne
                exact hne (S.eq_of_two_mem hℓ' hℓ₀ hzne hzℓ' hqℓ' hz₀ (hℓ₀_eq ▸ hq))
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzq)
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hp₀ℓ'
            · exact (Finset.mem_singleton.mp hz) ▸ hqℓ'
        exact hℓ'_eq ▸ hℓ'
  · rintro ⟨p₀, hp₀, hlines⟩
    refine ⟨S.points.erase p₀, ?_, Finset.card_erase_of_mem hp₀⟩
    rw [hlines]
    exact Finset.mem_insert_self _ _

/-- If `|L| = |P|` and the space is not a near-pencil, then all lines have the same cardinality
(and it is at least `3`). -/
private lemma uniform_card_of_eq_not_nearPencil (heq : S.lines.card = S.points.card)
    (hnp : ¬ S.IsNearPencil) :
    ∃ s : ℕ, 3 ≤ s ∧ (∀ ℓ ∈ S.lines, ℓ.card = s) ∧ (∀ p ∈ S.points, S.degree p = s) := by
  have hall := S.eq_iff_all_lines_intersect.mp heq
  have hle_n2 : ∀ ℓ ∈ S.lines, ℓ.card ≤ S.points.card - 2 := by
    intro ℓ hℓ
    have hlt := S.card_line_lt_card_points hℓ
    have hne : ℓ.card ≠ S.points.card - 1 := fun h => hnp ⟨ℓ, hℓ, h⟩
    omega
  have hall_eq : ∀ ℓ₁ ∈ S.lines, ∀ ℓ₂ ∈ S.lines, ℓ₁.card = ℓ₂.card := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
    by_cases h12 : ℓ₁ = ℓ₂
    · rw [h12]
    · -- Show there exists a point outside `ℓ₁ ∪ ℓ₂`
      have hex : ∃ p ∈ S.points, p ∉ ℓ₁ ∧ p ∉ ℓ₂ := by
        by_contra hcov
        push Not at hcov
        have hunion : ℓ₁ ∪ ℓ₂ = S.points := by
          apply Finset.Subset.antisymm
          · exact Finset.union_subset (S.subset_points ℓ₁ hℓ₁) (S.subset_points ℓ₂ hℓ₂)
          · intro p hp
            by_cases hp₁ : p ∈ ℓ₁
            · exact Finset.mem_union_left _ hp₁
            · exact Finset.mem_union_right _ (hcov p hp hp₁)
        obtain ⟨x, ⟨hxP, hx₁, hx₂⟩, hxuniq⟩ := hall ℓ₁ hℓ₁ ℓ₂ hℓ₂ h12
        have hinter : ℓ₁ ∩ ℓ₂ = {x} := by
          apply Finset.Subset.antisymm
          · intro y hy
            obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
            exact Finset.mem_singleton.mpr (hxuniq y ⟨S.subset_points ℓ₁ hℓ₁ hy₁, hy₁, hy₂⟩)
          · intro y hy
            rw [Finset.mem_singleton.mp hy]
            exact Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
        have hsum := Finset.card_union_add_card_inter ℓ₁ ℓ₂
        rw [hunion, hinter, Finset.card_singleton] at hsum
        have h1_le := hle_n2 ℓ₁ hℓ₁
        have h2_le := hle_n2 ℓ₂ hℓ₂
        have h3_1 : 3 ≤ ℓ₁.card := by omega
        have h3_2 : 3 ≤ ℓ₂.card := by omega
        have h1_er : 1 < (ℓ₁.erase x).card := by
          rw [Finset.card_erase_of_mem hx₁]; omega
        have h2_er : 1 < (ℓ₂.erase x).card := by
          rw [Finset.card_erase_of_mem hx₂]; omega
        obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp h1_er
        obtain ⟨b₁, hb₁, _, _, _⟩ := Finset.one_lt_card.mp h2_er
        obtain ⟨ha₁x, ha₁ℓ⟩ := Finset.mem_erase.mp ha₁
        obtain ⟨ha₂x, ha₂ℓ⟩ := Finset.mem_erase.mp ha₂
        obtain ⟨hb₁x, hb₁ℓ⟩ := Finset.mem_erase.mp hb₁
        have ha₁P : a₁ ∈ S.points := S.subset_points ℓ₁ hℓ₁ ha₁ℓ
        have ha₂P : a₂ ∈ S.points := S.subset_points ℓ₁ hℓ₁ ha₂ℓ
        have hb₁P : b₁ ∈ S.points := S.subset_points ℓ₂ hℓ₂ hb₁ℓ
        have ha₁_not₂ : a₁ ∉ ℓ₂ := fun h =>
          ha₁x (hxuniq a₁ ⟨ha₁P, ha₁ℓ, h⟩)
        have ha₂_not₂ : a₂ ∉ ℓ₂ := fun h =>
          ha₂x (hxuniq a₂ ⟨ha₂P, ha₂ℓ, h⟩)
        have hb₁_not₁ : b₁ ∉ ℓ₁ := fun h =>
          hb₁x (hxuniq b₁ ⟨hb₁P, h, hb₁ℓ⟩)
        have hab : a₁ ≠ b₁ := fun h => ha₁_not₂ (h ▸ hb₁ℓ)
        obtain ⟨ℓ₃, ⟨hℓ₃, ha₁₃, hb₁₃⟩, _⟩ := S.unique_line a₁ ha₁P b₁ hb₁P hab
        have h31 : ℓ₃ ≠ ℓ₁ := fun h => hb₁_not₁ (h ▸ hb₁₃)
        have h32 : ℓ₃ ≠ ℓ₂ := fun h => ha₁_not₂ (h ▸ ha₁₃)
        have hℓ₃_eq : ℓ₃ = {a₁, b₁} := by
          apply Finset.Subset.antisymm
          · intro z hz₃
            have hzP : z ∈ S.points := S.subset_points ℓ₃ hℓ₃ hz₃
            rw [← hunion] at hzP
            rcases Finset.mem_union.mp hzP with hz₁ | hz₂
            · have hza : z = a₁ := by
                by_contra hne
                exact h31 (S.eq_of_two_mem hℓ₃ hℓ₁ hne hz₃ ha₁₃ hz₁ ha₁ℓ)
              exact hza ▸ Finset.mem_insert_self a₁ {b₁}
            · have hzb : z = b₁ := by
                by_contra hne
                exact h32 (S.eq_of_two_mem hℓ₃ hℓ₂ hne hz₃ hb₁₃ hz₂ hb₁ℓ)
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzb)
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact ha₁₃
            · exact (Finset.mem_singleton.mp hz) ▸ hb₁₃
        have ha₂_not₃ : a₂ ∉ ℓ₃ := by
          have ha₂b₁ : a₂ ≠ b₁ := fun h => ha₂_not₂ (h ▸ hb₁ℓ)
          rw [hℓ₃_eq]; simp [ha12.symm, ha₂b₁]
        have hdeg_a₂ : ℓ₃.card = S.degree a₂ :=
          S.card_line_eq_degree_of_eq heq ha₂P hℓ₃ ha₂_not₃
        have hdeg_a₂' : ℓ₂.card = S.degree a₂ :=
          S.card_line_eq_degree_of_eq heq ha₂P hℓ₂ ha₂_not₂
        have hcard₃ : ℓ₃.card = 2 := by rw [hℓ₃_eq, Finset.card_pair hab]
        omega
      obtain ⟨p, hp, hp₁, hp₂⟩ := hex
      have h1 := S.card_line_eq_degree_of_eq heq hp hℓ₁ hp₁
      have h2 := S.card_line_eq_degree_of_eq heq hp hℓ₂ hp₂
      omega
  obtain ⟨ℓ₀, hℓ₀⟩ := S.lines_nonempty
  refine ⟨ℓ₀.card, ?_, fun ℓ hℓ => hall_eq ℓ hℓ ℓ₀ hℓ₀, fun p hp => ?_⟩
  · -- Show `ℓ₀.card ≥ 3`: if `ℓ₀.card = 2`, then every line has size `2` and `r(p) = 2`,
    -- giving `n - 1 = 2 * (2 - 1) = 2`, so `n = 3` and `ℓ₀.card = n - 1`, contradicting `hnp`.
    by_contra hlt3
    have h2 : ℓ₀.card = 2 := by
      have := S.two_le_card_line ℓ₀ hℓ₀; omega
    -- Count points via lines through any point `p₀`
    obtain ⟨p₀, hp₀, _⟩ := S.exists_point_not_mem hℓ₀
    have hdeg : S.degree p₀ = 2 := by
      have := S.card_line_eq_degree_of_eq heq hp₀ hℓ₀ (by assumption)
      omega
    have hcount : S.points.card - 1 = ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1) := by
      have hbi : (S.points.erase p₀) = (S.linesThrough p₀).biUnion (fun ℓ => ℓ.erase p₀) := by
        apply Finset.Subset.antisymm
        · intro q hq
          obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
          obtain ⟨ℓ, ⟨hℓ, hp₀ℓ, hqℓ⟩, _⟩ := S.unique_line p₀ hp₀ q hqP hqp.symm
          exact Finset.mem_biUnion.mpr
            ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hp₀ℓ⟩, Finset.mem_erase.mpr ⟨hqp, hqℓ⟩⟩
        · intro q hq
          obtain ⟨ℓ, hℓ, hqℓ⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨hqp, hqℓ'⟩ := Finset.mem_erase.mp hqℓ
          exact Finset.mem_erase.mpr ⟨hqp, S.subset_points ℓ (Finset.mem_filter.mp hℓ).1 hqℓ'⟩
      have hdisj : Set.PairwiseDisjoint (↑(S.linesThrough p₀) : Set (Finset α))
          (fun ℓ => ℓ.erase p₀) := by
        intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        obtain ⟨hqp, hq₁'⟩ := Finset.mem_erase.mp hq₁
        obtain ⟨_, hq₂'⟩ := Finset.mem_erase.mp hq₂
        exact hne (S.eq_of_two_mem (Finset.mem_filter.mp hℓ₁).1 (Finset.mem_filter.mp hℓ₂).1
          hqp hq₁' (Finset.mem_filter.mp hℓ₁).2 hq₂' (Finset.mem_filter.mp hℓ₂).2)
      rw [← Finset.card_erase_of_mem hp₀, hbi, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      exact Finset.card_erase_of_mem (Finset.mem_filter.mp hℓ).2
    have hsum : ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1) = 2 := by
      calc ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1)
          = ∑ _ℓ ∈ S.linesThrough p₀, 1 := by
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            rw [hall_eq ℓ (Finset.mem_filter.mp hℓ).1 ℓ₀ hℓ₀, h2]
        _ = S.degree p₀ := by simp [degree]
        _ = 2 := hdeg
    exact hnp ⟨ℓ₀, hℓ₀, by omega⟩
  · obtain ⟨ℓ, hℓ, hpℓ⟩ := S.exists_line_not_mem hp
    rw [← S.card_line_eq_degree_of_eq heq hp hℓ hpℓ, hall_eq ℓ hℓ ℓ₀ hℓ₀]

/-- **De Bruijn–Erdős Equality Characterization**: `|L| = |P|` if and only if the finite linear
space is either a near-pencil or a finite projective plane. -/
theorem de_bruijn_erdos_eq_iff :
    S.lines.card = S.points.card ↔ S.IsNearPencil ∨ S.IsProjectivePlane := by
  constructor
  · intro heq
    by_cases hnp : S.IsNearPencil
    · exact Or.inl hnp
    · right
      have hall := S.eq_iff_all_lines_intersect.mp heq
      refine ⟨hall, ?_⟩
      obtain ⟨s, hs3, hlines_card, _⟩ := S.uniform_card_of_eq_not_nearPencil heq hnp
      obtain ⟨ℓ₁, hℓ₁⟩ := S.lines_nonempty
      obtain ⟨p, hp, hp₁⟩ := S.exists_point_not_mem hℓ₁
      obtain ⟨ℓ₂, hℓ₂, hp₂⟩ := S.exists_line_not_mem hp
      -- Actually pick two distinct lines `ℓ₁, ℓ₂` directly:
      have hℓ₁_card : 3 ≤ ℓ₁.card := by rw [hlines_card ℓ₁ hℓ₁]; exact hs3
      obtain ⟨x, hx₁⟩ : ℓ₁.Nonempty := Finset.card_pos.mp (by omega)
      have hxp : x ≠ p := fun h => hp₁ (h ▸ hx₁)
      obtain ⟨ℓ', ⟨hℓ', hx', hp'⟩, _⟩ := S.unique_line x (S.subset_points ℓ₁ hℓ₁ hx₁) p hp hxp
      have hne : ℓ₁ ≠ ℓ' := fun h => hp₁ (h ▸ hp')
      have hℓ'_card : 3 ≤ ℓ'.card := by rw [hlines_card ℓ' hℓ']; exact hs3
      have h1_er : 1 < (ℓ₁.erase x).card := by rw [Finset.card_erase_of_mem hx₁]; omega
      have h2_er : 1 < (ℓ'.erase x).card := by rw [Finset.card_erase_of_mem hx']; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1_er
      obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp h2_er
      obtain ⟨hax, ha₁⟩ := Finset.mem_erase.mp ha
      obtain ⟨hbx, hb₁⟩ := Finset.mem_erase.mp hb
      obtain ⟨hcx, hc₂⟩ := Finset.mem_erase.mp hc
      obtain ⟨hdx, hd₂⟩ := Finset.mem_erase.mp hd
      have haP : a ∈ S.points := S.subset_points ℓ₁ hℓ₁ ha₁
      have hbP : b ∈ S.points := S.subset_points ℓ₁ hℓ₁ hb₁
      have hcP : c ∈ S.points := S.subset_points ℓ' hℓ' hc₂
      have hdP : d ∈ S.points := S.subset_points ℓ' hℓ' hd₂
      have ha_not₂ : a ∉ ℓ' := fun h => hax (by
        by_contra hne_ax; exact hne (S.eq_of_two_mem hℓ₁ hℓ' hne_ax ha₁ hx₁ h hx'))
      have hb_not₂ : b ∉ ℓ' := fun h => hbx (by
        by_contra hne_bx; exact hne (S.eq_of_two_mem hℓ₁ hℓ' hne_bx hb₁ hx₁ h hx'))
      have hc_not₁ : c ∉ ℓ₁ := fun h => hcx (by
        by_contra hne_cx; exact hne (S.eq_of_two_mem hℓ₁ hℓ' hne_cx h hx₁ hc₂ hx'))
      have hd_not₁ : d ∉ ℓ₁ := fun h => hdx (by
        by_contra hne_dx; exact hne (S.eq_of_two_mem hℓ₁ hℓ' hne_dx h hx₁ hd₂ hx'))
      refine ⟨a, haP, b, hbP, c, hcP, d, hdP,
        hab, fun h => ha_not₂ (h ▸ hc₂), fun h => ha_not₂ (h ▸ hd₂),
        fun h => hb_not₂ (h ▸ hc₂), fun h => hb_not₂ (h ▸ hd₂), hcd, ?_⟩
      intro ℓ hℓ
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨haℓ, hbℓ, hcℓ⟩
        exact hc_not₁ (S.eq_of_two_mem hℓ hℓ₁ hab haℓ hbℓ ha₁ hb₁ ▸ hcℓ)
      · rintro ⟨haℓ, hbℓ, hdℓ⟩
        exact hd_not₁ (S.eq_of_two_mem hℓ hℓ₁ hab haℓ hbℓ ha₁ hb₁ ▸ hdℓ)
      · rintro ⟨haℓ, hcℓ, hdℓ⟩
        exact ha_not₂ (S.eq_of_two_mem hℓ hℓ' hcd hcℓ hdℓ hc₂ hd₂ ▸ haℓ)
      · rintro ⟨hbℓ, hcℓ, hdℓ⟩
        exact hb_not₂ (S.eq_of_two_mem hℓ hℓ' hcd hcℓ hdℓ hc₂ hd₂ ▸ hbℓ)
  · rintro (hnp | hpp)
    · exact S.eq_iff_all_lines_intersect.mpr (S.nearPencil_all_lines_intersect hnp)
    · exact S.eq_iff_all_lines_intersect.mpr hpp.1

/-- Near-pencils and finite projective planes are mutually exclusive. -/
lemma not_isProjectivePlane_of_isNearPencil (h : S.IsNearPencil) : ¬ S.IsProjectivePlane := by
  obtain ⟨ℓ₀, hℓ₀, hcard₀⟩ := h
  obtain ⟨p₀, hp₀, hp₀ℓ₀⟩ := S.exists_point_not_mem hℓ₀
  have hℓ₀_eq : ℓ₀ = S.points.erase p₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxp => hp₀ℓ₀ (hxp ▸ hx), S.subset_points ℓ₀ hℓ₀ hx⟩
    · rw [Finset.card_erase_of_mem hp₀, hcard₀]
  rintro ⟨_, a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hno3⟩
  have hmem : ∀ x ∈ S.points, x ≠ p₀ → x ∈ ℓ₀ := fun x hx hne =>
    hℓ₀_eq ▸ Finset.mem_erase.mpr ⟨hne, hx⟩
  obtain ⟨h1, h2, h3, h4⟩ := hno3 ℓ₀ hℓ₀
  by_cases ha0 : a = p₀
  · exact h4 ⟨hmem b hb (ha0 ▸ hab.symm), hmem c hc (ha0 ▸ hac.symm),
      hmem d hd (ha0 ▸ had.symm)⟩
  · by_cases hb0 : b = p₀
    · exact h3 ⟨hmem a ha ha0, hmem c hc (hb0 ▸ hbc.symm), hmem d hd (hb0 ▸ hbd.symm)⟩
    · by_cases hc0 : c = p₀
      · exact h2 ⟨hmem a ha ha0, hmem b hb hb0, hmem d hd (hc0 ▸ hcd.symm)⟩
      · exact h1 ⟨hmem a ha ha0, hmem b hb hb0, hmem c hc hc0⟩

/-- Every finite projective plane has an order `q ≥ 2` such that every line has `q + 1` points,
every point lies on `q + 1` lines, and `|P| = |L| = q^2 + q + 1`. -/
theorem isProjectivePlane_order (hpp : S.IsProjectivePlane) :
    ∃ q : ℕ, 2 ≤ q ∧
      (∀ ℓ ∈ S.lines, ℓ.card = q + 1) ∧
      (∀ p ∈ S.points, S.degree p = q + 1) ∧
      S.points.card = q ^ 2 + q + 1 ∧
      S.lines.card = q ^ 2 + q + 1 := by
  have heq : S.lines.card = S.points.card := S.de_bruijn_erdos_eq_iff.mpr (Or.inr hpp)
  have hnp : ¬ S.IsNearPencil := fun h => S.not_isProjectivePlane_of_isNearPencil h hpp
  obtain ⟨s, hs3, hlines_card, hdeg⟩ := S.uniform_card_of_eq_not_nearPencil heq hnp
  refine ⟨s - 1, by omega, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ; rw [hlines_card ℓ hℓ]; omega
  · intro p hp; rw [hdeg p hp]; omega
  · -- Count `P \ {p₀}` by partitioning into `ℓ \ {p₀}` for `ℓ ∈ linesThrough p₀`.
    obtain ⟨ℓ₀, hℓ₀⟩ := S.lines_nonempty
    obtain ⟨p₀, hp₀, _⟩ := S.exists_point_not_mem hℓ₀
    have hcount : S.points.card - 1 = ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1) := by
      have hbi : (S.points.erase p₀) = (S.linesThrough p₀).biUnion (fun ℓ => ℓ.erase p₀) := by
        apply Finset.Subset.antisymm
        · intro q hq
          obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
          obtain ⟨ℓ, ⟨hℓ, hp₀ℓ, hqℓ⟩, _⟩ := S.unique_line p₀ hp₀ q hqP hqp.symm
          exact Finset.mem_biUnion.mpr
            ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hp₀ℓ⟩, Finset.mem_erase.mpr ⟨hqp, hqℓ⟩⟩
        · intro q hq
          obtain ⟨ℓ, hℓ, hqℓ⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨hqp, hqℓ'⟩ := Finset.mem_erase.mp hqℓ
          exact Finset.mem_erase.mpr ⟨hqp, S.subset_points ℓ (Finset.mem_filter.mp hℓ).1 hqℓ'⟩
      have hdisj : Set.PairwiseDisjoint (↑(S.linesThrough p₀) : Set (Finset α))
          (fun ℓ => ℓ.erase p₀) := by
        intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        obtain ⟨hqp, hq₁'⟩ := Finset.mem_erase.mp hq₁
        obtain ⟨_, hq₂'⟩ := Finset.mem_erase.mp hq₂
        exact hne (S.eq_of_two_mem (Finset.mem_filter.mp hℓ₁).1 (Finset.mem_filter.mp hℓ₂).1
          hqp hq₁' (Finset.mem_filter.mp hℓ₁).2 hq₂' (Finset.mem_filter.mp hℓ₂).2)
      rw [← Finset.card_erase_of_mem hp₀, hbi, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      exact Finset.card_erase_of_mem (Finset.mem_filter.mp hℓ).2
    have hsum : ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1) = s * (s - 1) := by
      calc ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1)
          = ∑ _ℓ ∈ S.linesThrough p₀, (s - 1) := by
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            rw [hlines_card ℓ (Finset.mem_filter.mp hℓ).1]
        _ = S.degree p₀ * (s - 1) := by simp [degree]
        _ = s * (s - 1) := by rw [hdeg p₀ hp₀]
    have hP : S.points.card = s * (s - 1) + 1 := by
      have := S.two_le_card_points; omega
    rw [hP]
    set q := s - 1
    have hs : s = q + 1 := by omega
    rw [hs]; ring
  · rw [heq]
    obtain ⟨ℓ₀, hℓ₀⟩ := S.lines_nonempty
    obtain ⟨p₀, hp₀, _⟩ := S.exists_point_not_mem hℓ₀
    have hcount : S.points.card - 1 = ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1) := by
      have hbi : (S.points.erase p₀) = (S.linesThrough p₀).biUnion (fun ℓ => ℓ.erase p₀) := by
        apply Finset.Subset.antisymm
        · intro q hq
          obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
          obtain ⟨ℓ, ⟨hℓ, hp₀ℓ, hqℓ⟩, _⟩ := S.unique_line p₀ hp₀ q hqP hqp.symm
          exact Finset.mem_biUnion.mpr
            ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hp₀ℓ⟩, Finset.mem_erase.mpr ⟨hqp, hqℓ⟩⟩
        · intro q hq
          obtain ⟨ℓ, hℓ, hqℓ⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨hqp, hqℓ'⟩ := Finset.mem_erase.mp hqℓ
          exact Finset.mem_erase.mpr ⟨hqp, S.subset_points ℓ (Finset.mem_filter.mp hℓ).1 hqℓ'⟩
      have hdisj : Set.PairwiseDisjoint (↑(S.linesThrough p₀) : Set (Finset α))
          (fun ℓ => ℓ.erase p₀) := by
        intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        obtain ⟨hqp, hq₁'⟩ := Finset.mem_erase.mp hq₁
        obtain ⟨_, hq₂'⟩ := Finset.mem_erase.mp hq₂
        exact hne (S.eq_of_two_mem (Finset.mem_filter.mp hℓ₁).1 (Finset.mem_filter.mp hℓ₂).1
          hqp hq₁' (Finset.mem_filter.mp hℓ₁).2 hq₂' (Finset.mem_filter.mp hℓ₂).2)
      rw [← Finset.card_erase_of_mem hp₀, hbi, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      exact Finset.card_erase_of_mem (Finset.mem_filter.mp hℓ).2
    have hsum : ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1) = s * (s - 1) := by
      calc ∑ ℓ ∈ S.linesThrough p₀, (ℓ.card - 1)
          = ∑ _ℓ ∈ S.linesThrough p₀, (s - 1) := by
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            rw [hlines_card ℓ (Finset.mem_filter.mp hℓ).1]
        _ = S.degree p₀ * (s - 1) := by simp [degree]
        _ = s * (s - 1) := by rw [hdeg p₀ hp₀]
    have hP : S.points.card = s * (s - 1) + 1 := by
      have := S.two_le_card_points; omega
    rw [hP]
    set q := s - 1
    have hs : s = q + 1 := by omega
    rw [hs]; ring

end FiniteLinearSpace

/-- **De Bruijn–Erdős Theorem (unpacked `Finset` form)**: given a finite set `P` of at least `2`
points and a family `L` of proper subsets of `P` (each of size `≥ 2`) such that every pair of
distinct points in `P` lies in a unique line of `L`, we have `|P| ≤ |L|`. -/
theorem de_bruijn_erdos_finset {α : Type*} [DecidableEq α]
    (P : Finset α) (L : Finset (Finset α))
    (hP : 2 ≤ P.card)
    (hsub : ∀ ℓ ∈ L, ℓ ⊆ P)
    (hproper : ∀ ℓ ∈ L, ℓ ≠ P)
    (hcard : ∀ ℓ ∈ L, 2 ≤ ℓ.card)
    (huniq : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃! ℓ ∈ L, p ∈ ℓ ∧ q ∈ ℓ) :
    P.card ≤ L.card :=
  FiniteLinearSpace.de_bruijn_erdos ⟨P, L, hP, hsub, hproper, hcard, huniq⟩

end DeBruijnErdosIncidence
