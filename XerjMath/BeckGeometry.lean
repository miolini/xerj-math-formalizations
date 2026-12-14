module

public import XerjMath.SzemerediTrotter
import all XerjMath.SzemerediTrotter
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beck's Theorem (Geometry)

This file formalizes **Beck's theorem** (`Q3527011`) in planar incidence geometry:
there exists a universal constant `c > 0` such that for any finite set `P` of `n` points in `ℝ²`,
either some line contains at least `c * n` points of `P`, or `P` determines at least `c * n^2`
distinct lines.

## Main declarations

- `BeckGeometry.Collinear2D`: three-point collinearity in `ℝ²`.
- `BeckGeometry.lineSet`: the subset of `P` collinear with two distinct points `p, q`.
- `BeckGeometry.distinctLines`: a canonical `Finset Line2D` representing all distinct lines
  determined by pairs of points in `P`.
- `BeckGeometry.sum_choose_two_distinctLines`: double-counting identity
  `∑ ℓ ∈ distinctLines P, (P.filter ℓ.Mem).card.choose 2 = P.card.choose 2`.
- `BeckGeometry.beck_of_incidence_bound`: dyadic bucketing deduction of Beck's dichotomy
  from the Szemeredi-Trotter incidence bound.
- `BeckGeometry.beck_theorem`: Beck's theorem via `SzemerediTrotter.szemeredi_trotter`.
-/

public section

namespace BeckGeometry

open SzemerediTrotter Classical

/-- Collinearity of `r` with the line through `p` and `q` in `ℝ²`. -/
def Collinear2D (p q r : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, r.1 = p.1 + t * (q.1 - p.1) ∧ r.2 = p.2 + t * (q.2 - p.2)

/-- The set of points in `P` lying on the line through `p` and `q`. -/
noncomputable def lineSet (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact P.filter (Collinear2D p q)

private lemma mem_lineSet_left {P : Finset (ℝ × ℝ)} {p q : ℝ × ℝ} (hp : p ∈ P) :
    p ∈ lineSet P p q := by
  classical
  simp only [lineSet, Finset.mem_filter, Collinear2D]
  exact ⟨hp, 0, by ring, by ring⟩

private lemma mem_lineSet_right {P : Finset (ℝ × ℝ)} {p q : ℝ × ℝ} (hq : q ∈ P) :
    q ∈ lineSet P p q := by
  classical
  simp only [lineSet, Finset.mem_filter, Collinear2D]
  exact ⟨hq, 1, by ring, by ring⟩

private lemma lineThrough_mem_iff {p q : ℝ × ℝ} (hpq : p ≠ q) :
    let ℓ : Line2D := ⟨p, (q.1 - p.1, q.2 - p.2), fun h => hpq (by
      ext <;> [exact (sub_eq_zero.mp (congr_arg Prod.fst h)).symm;
        exact (sub_eq_zero.mp (congr_arg Prod.snd h)).symm])⟩
    ∀ r : ℝ × ℝ, ℓ.Mem r ↔ Collinear2D p q r := by
  intro ℓ r
  simp [Line2D.Mem, Collinear2D, ℓ]

private lemma line2D_eq_of_two_mem {p q : ℝ × ℝ} (hpq : p ≠ q) {ℓ₁ ℓ₂ : Line2D}
    (hp1 : ℓ₁.Mem p) (hq1 : ℓ₁.Mem q) (hp2 : ℓ₂.Mem p) (hq2 : ℓ₂.Mem q) :
    ∀ r : ℝ × ℝ, ℓ₁.Mem r ↔ ℓ₂.Mem r := by
  rw [Line2D.Mem] at hp1 hq1 hp2 hq2
  obtain ⟨tp1, hpx1, hpy1⟩ := hp1
  obtain ⟨tq1, hqx1, hqy1⟩ := hq1
  obtain ⟨tp2, hpx2, hpy2⟩ := hp2
  obtain ⟨tq2, hqx2, hqy2⟩ := hq2
  have ht1 : tp1 ≠ tq1 := by
    intro h
    subst h
    apply hpq
    ext <;> linarith
  have ht2 : tp2 ≠ tq2 := by
    intro h
    subst h
    apply hpq
    ext <;> linarith
  have h12 : ∀ ℓa ℓb : Line2D,
      ∀ ta1 ta2 tb1 tb2 : ℝ, ta1 ≠ ta2 → tb1 ≠ tb2 →
      p.1 = ℓa.base.1 + ta1 * ℓa.dir.1 → p.2 = ℓa.base.2 + ta1 * ℓa.dir.2 →
      q.1 = ℓa.base.1 + ta2 * ℓa.dir.1 → q.2 = ℓa.base.2 + ta2 * ℓa.dir.2 →
      p.1 = ℓb.base.1 + tb1 * ℓb.dir.1 → p.2 = ℓb.base.2 + tb1 * ℓb.dir.2 →
      q.1 = ℓb.base.1 + tb2 * ℓb.dir.1 → q.2 = ℓb.base.2 + tb2 * ℓb.dir.2 →
      ∀ r : ℝ × ℝ, ℓa.Mem r → ℓb.Mem r := by
    intro ℓa ℓb ta1 ta2 tb1 tb2 hta htb ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 r ⟨t, hr1, hr2⟩
    let s := tb1 + (t - ta1) / (ta2 - ta1) * (tb2 - tb1)
    refine ⟨s, ?_, ?_⟩
    · have hdx : (ta2 - ta1) * ℓa.dir.1 = (tb2 - tb1) * ℓb.dir.1 := by linarith
      have hne : ta2 - ta1 ≠ 0 := sub_ne_zero.mpr hta.symm
      calc
        r.1 = p.1 + (t - ta1) * ℓa.dir.1 := by linarith
        _ = ℓb.base.1 + tb1 * ℓb.dir.1 +
              (t - ta1) / (ta2 - ta1) * ((ta2 - ta1) * ℓa.dir.1) := by
            rw [hb1]; field_simp
        _ = ℓb.base.1 + tb1 * ℓb.dir.1 +
              (t - ta1) / (ta2 - ta1) * ((tb2 - tb1) * ℓb.dir.1) := by rw [hdx]
        _ = ℓb.base.1 + s * ℓb.dir.1 := by dsimp only [s]; ring
    · have hdy : (ta2 - ta1) * ℓa.dir.2 = (tb2 - tb1) * ℓb.dir.2 := by linarith
      have hne : ta2 - ta1 ≠ 0 := sub_ne_zero.mpr hta.symm
      calc
        r.2 = p.2 + (t - ta1) * ℓa.dir.2 := by linarith
        _ = ℓb.base.2 + tb1 * ℓb.dir.2 +
              (t - ta1) / (ta2 - ta1) * ((ta2 - ta1) * ℓa.dir.2) := by
            rw [hb2]; field_simp
        _ = ℓb.base.2 + tb1 * ℓb.dir.2 +
              (t - ta1) / (ta2 - ta1) * ((tb2 - tb1) * ℓb.dir.2) := by rw [hdy]
        _ = ℓb.base.2 + s * ℓb.dir.2 := by dsimp only [s]; ring
  intro r
  exact ⟨h12 ℓ₁ ℓ₂ tp1 tq1 tp2 tq2 ht1 ht2 hpx1 hpy1 hqx1 hqy1 hpx2 hpy2 hqx2 hqy2 r,
    h12 ℓ₂ ℓ₁ tp2 tq2 tp1 tq1 ht2 ht1 hpx2 hpy2 hqx2 hqy2 hpx1 hpy1 hqx1 hqy1 r⟩

/-- The family of distinct point-sets of lines determined by pairs of distinct points in `P`. -/
noncomputable def lineFamilies (P : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) := by
  classical
  exact P.offDiag.image (fun pq => lineSet P pq.1 pq.2)

private lemma exists_line2D_of_mem_lineFamilies {P : Finset (ℝ × ℝ)}
    {S : Finset (ℝ × ℝ)} (hS : S ∈ lineFamilies P) :
    ∃ ℓ : Line2D, ∀ r ∈ P, ℓ.Mem r ↔ r ∈ S := by
  classical
  simp only [lineFamilies, Finset.mem_image, Finset.mem_offDiag] at hS
  rcases hS with ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
  let ℓ : Line2D := ⟨p, (q.1 - p.1, q.2 - p.2), fun h => hpq (by
    ext <;> [exact (sub_eq_zero.mp (congr_arg Prod.fst h)).symm;
      exact (sub_eq_zero.mp (congr_arg Prod.snd h)).symm])⟩
  refine ⟨ℓ, fun r hr => ?_⟩
  simp only [lineSet, Finset.mem_filter, hr, true_and]
  exact lineThrough_mem_iff hpq r

/-- A canonical `Finset Line2D` representing all distinct lines determined by `P`. -/
noncomputable def distinctLines (P : Finset (ℝ × ℝ)) : Finset Line2D := by
  classical
  exact (lineFamilies P).attach.image fun S =>
    (exists_line2D_of_mem_lineFamilies S.2).choose

private lemma distinctLines_distinct {P : Finset (ℝ × ℝ)}
    {ℓ₁ ℓ₂ : Line2D} (h₁ : ℓ₁ ∈ distinctLines P) (h₂ : ℓ₂ ∈ distinctLines P) (hne : ℓ₁ ≠ ℓ₂) :
    ∃ p : ℝ × ℝ, ¬ (ℓ₁.Mem p ↔ ℓ₂.Mem p) := by
  classical
  simp only [distinctLines, Finset.mem_image, Finset.mem_attach, true_and] at h₁ h₂
  rcases h₁ with ⟨S₁, rfl⟩
  rcases h₂ with ⟨S₂, rfl⟩
  have hS : S₁ ≠ S₂ := fun h => hne (by rw [h])
  have hSval : (S₁ : Finset (ℝ × ℝ)) ≠ (S₂ : Finset (ℝ × ℝ)) :=
    fun h => hS (Subtype.ext h)
  have hspec1 := (exists_line2D_of_mem_lineFamilies S₁.2).choose_spec
  have hspec2 := (exists_line2D_of_mem_lineFamilies S₂.2).choose_spec
  have hsub1 : (S₁ : Finset (ℝ × ℝ)) ⊆ P := by
    have hmem := S₁.2
    simp only [lineFamilies, Finset.mem_image, Finset.mem_offDiag] at hmem
    rcases hmem with ⟨pq, _, hEq⟩
    rw [← hEq]
    exact Finset.filter_subset _ _
  have hsub2 : (S₂ : Finset (ℝ × ℝ)) ⊆ P := by
    have hmem := S₂.2
    simp only [lineFamilies, Finset.mem_image, Finset.mem_offDiag] at hmem
    rcases hmem with ⟨pq, _, hEq⟩
    rw [← hEq]
    exact Finset.filter_subset _ _
  by_contra hall
  push Not at hall
  apply hSval
  ext r
  constructor
  · intro hr
    have hrP : r ∈ P := hsub1 hr
    have hm1 := (hspec1 r hrP).mpr hr
    have hm2 := (hall r).mp hm1
    exact (hspec2 r hrP).mp hm2
  · intro hr
    have hrP : r ∈ P := hsub2 hr
    have hm2 := (hspec2 r hrP).mpr hr
    have hm1 := (hall r).mpr hm2
    exact (hspec1 r hrP).mp hm1

private lemma distinctLines_unique_pair {P : Finset (ℝ × ℝ)}
    {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    ∃! ℓ ∈ distinctLines P, ℓ.Mem p ∧ ℓ.Mem q := by
  classical
  have hSmem : lineSet P p q ∈ lineFamilies P := by
    simp only [lineFamilies, Finset.mem_image, Finset.mem_offDiag]
    exact ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩
  let S : lineFamilies P := ⟨lineSet P p q, hSmem⟩
  let ℓ₀ := (exists_line2D_of_mem_lineFamilies S.2).choose
  have hspec := (exists_line2D_of_mem_lineFamilies S.2).choose_spec
  refine ⟨ℓ₀, ⟨?_, (hspec p hp).mpr (mem_lineSet_left hp),
      (hspec q hq).mpr (mem_lineSet_right hq)⟩, ?_⟩
  · simp only [distinctLines, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨S, rfl⟩
  · intro ℓ ⟨hℓ, hℓp, hℓq⟩
    by_contra hne
    obtain ⟨r, hr⟩ := distinctLines_distinct hℓ
      (by simp only [distinctLines, Finset.mem_image, Finset.mem_attach, true_and]; exact ⟨S, rfl⟩)
      hne
    exact hr (line2D_eq_of_two_mem hpq hℓp hℓq ((hspec p hp).mpr (mem_lineSet_left hp))
      ((hspec q hq).mpr (mem_lineSet_right hq)) r)

/-- Double-counting of point pairs over `distinctLines P`:
`∑ ℓ ∈ distinctLines P, (P.filter ℓ.Mem).card.choose 2 = P.card.choose 2`. -/
theorem sum_choose_two_distinctLines (P : Finset (ℝ × ℝ)) :
    ∑ ℓ ∈ distinctLines P, (P.filter (fun p => ℓ.Mem p)).card.choose 2 = P.card.choose 2 := by
  classical
  have hpair : ∀ ℓ : Line2D, (P.filter (fun p => ℓ.Mem p)).card.choose 2 * 2 =
      ((P.filter (fun p => ℓ.Mem p)).offDiag).card := by
    intro ℓ
    rw [Finset.offDiag_card, Nat.choose_two_right,
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self _)),
      Nat.mul_sub_left_distrib, mul_one]
  have htot : P.card.choose 2 * 2 = P.offDiag.card := by
    rw [Finset.offDiag_card, Nat.choose_two_right,
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self _)),
      Nat.mul_sub_left_distrib, mul_one]
  suffices hsum : ∑ ℓ ∈ distinctLines P, ((P.filter (fun p => ℓ.Mem p)).offDiag).card =
      P.offDiag.card by
    have h1 : (∑ ℓ ∈ distinctLines P, (P.filter (fun p => ℓ.Mem p)).card.choose 2) * 2 =
        P.card.choose 2 * 2 := by
      rw [Finset.sum_mul]
      simp_rw [hpair]
      rw [hsum, htot]
    omega
  have hpart : (distinctLines P).biUnion (fun ℓ => (P.filter (fun p => ℓ.Mem p)).offDiag) =
      P.offDiag := by
    ext ⟨p, q⟩
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter]
    constructor
    · rintro ⟨ℓ, _, ⟨hp, _⟩, ⟨hq, _⟩, hpq⟩
      exact ⟨hp, hq, hpq⟩
    · rintro ⟨hp, hq, hpq⟩
      rcases distinctLines_unique_pair hp hq hpq with ⟨ℓ, ⟨hℓ, hℓp, hℓq⟩, _⟩
      exact ⟨ℓ, hℓ, ⟨hp, hℓp⟩, ⟨hq, hℓq⟩, hpq⟩
  have hdisj : (distinctLines P : Set Line2D).PairwiseDisjoint
      (fun ℓ => (P.filter (fun p => ℓ.Mem p)).offDiag) := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ hpq₁ hpq₂
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hpq₁ hpq₂
    rcases hpq₁ with ⟨⟨hp, hℓ₁p⟩, ⟨hq, hℓ₁q⟩, hpq⟩
    rcases hpq₂ with ⟨⟨_, hℓ₂p⟩, ⟨_, hℓ₂q⟩, _⟩
    rcases distinctLines_unique_pair hp hq hpq with ⟨ℓ₀, _, huniq⟩
    exact hne ((huniq ℓ₁ ⟨h₁, hℓ₁p, hℓ₁q⟩).trans (huniq ℓ₂ ⟨h₂, hℓ₂p, hℓ₂q⟩).symm)
  rw [← Finset.card_biUnion hdisj, hpart]

private lemma rich_lines_bound {P L' : Finset (ℝ × ℝ)} {k : ℕ} (hk : 2 ≤ k)
    (L : Finset Line2D)
    (hL_rich : ∀ ℓ ∈ L, k ≤ (P.filter (fun p => ℓ.Mem p)).card)
    (hST : (incidences P L : ℝ) ≤
      4 * ((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) + 4 * P.card + L.card) :
    (L.card : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + 16 * (P.card : ℝ) / k := by
  have _ := L'
  have hI_ge : (k : ℝ) * L.card ≤ incidences P L := by
    have hnat : k * L.card ≤ incidences P L := by
      calc
        k * L.card = ∑ _ℓ ∈ L, k := by simp [mul_comm]
        _ ≤ ∑ ℓ ∈ L, (P.filter (fun p => ℓ.Mem p)).card :=
            Finset.sum_le_sum fun ℓ hℓ => hL_rich ℓ hℓ
        _ = incidences P L := by
            classical
            simp only [incidences]
            have hbi : (P ×ˢ L).filter (fun pl => pl.2.Mem pl.1) =
                L.biUnion (fun ℓ => (P.filter (fun p => ℓ.Mem p)).map
                  ⟨fun p => (p, ℓ), fun a b h => (Prod.ext_iff.mp h).1⟩) := by
              ext ⟨p, ℓ⟩
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_map]
              constructor
              · rintro ⟨⟨hp, hℓ⟩, hmem⟩
                exact ⟨ℓ, hℓ, p, ⟨hp, hmem⟩, rfl⟩
              · rintro ⟨ℓ', hℓ', p', ⟨hp', hmem⟩, hEq⟩
                rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
                exact ⟨⟨hp', hℓ'⟩, hmem⟩
            rw [hbi, Finset.card_biUnion]
            · simp
            · intro ℓ₁ _ ℓ₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro ⟨p, ℓ⟩ h₁ h₂
              simp only [Finset.mem_map] at h₁ h₂
              rcases h₁ with ⟨_, _, hEq1⟩
              rcases h₂ with ⟨_, _, hEq2⟩
              exact hne (congr_arg Prod.snd (hEq1.trans hEq2.symm))
    exact_mod_cast hnat
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < k - 1 := by linarith
  have hk_half : (k : ℝ) / 2 ≤ k - 1 := by linarith
  have hn_nonneg : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have hkm : ((k : ℝ) - 1) * L.card ≤
      4 * ((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) + 4 * P.card := by
    linarith
  have hsplit : ((k : ℝ) - 1) * L.card ≤ 8 * ((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) ∨
      ((k : ℝ) - 1) * L.card ≤ 8 * P.card := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases hsplit with hcase1 | hcase2
  · have hcube : (((k : ℝ) - 1) * L.card) ^ 3 ≤
        (8 * ((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3)) ^ 3 := by
      gcongr
    have hrpow : (((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3)) ^ 3 =
        ((P.card : ℝ) * L.card) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, mul_pow, hrpow] at hcube
    by_cases hm0 : (L.card : ℝ) = 0
    · rw [hm0]
      positivity
    · have hm_pos : (0 : ℝ) < L.card := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
      have hm2_pos : (0 : ℝ) < (L.card : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      have hdiv : ((k : ℝ) - 1) ^ 3 * L.card ≤ 512 * (P.card : ℝ) ^ 2 := by
        have hcube' : ((k : ℝ) - 1) ^ 3 * L.card * (L.card : ℝ) ^ 2 ≤
            512 * (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 := by
          calc
            ((k : ℝ) - 1) ^ 3 * L.card * (L.card : ℝ) ^ 2
              = (k - 1 : ℝ) ^ 3 * (L.card : ℝ) ^ 3 := by ring
            _ ≤ 8 ^ 3 * ((P.card : ℝ) * L.card) ^ 2 := hcube
            _ = 512 * (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 := by ring
        exact le_of_mul_le_mul_right hcube' hm2_pos
      have hk3 : (k : ℝ) ^ 3 / 8 ≤ ((k : ℝ) - 1) ^ 3 := by
        calc
          (k : ℝ) ^ 3 / 8 = ((k : ℝ) / 2) ^ 3 := by ring
          _ ≤ ((k : ℝ) - 1) ^ 3 := by gcongr
      have hm_le : (L.card : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (L.card : ℝ) * (k : ℝ) ^ 3 = 8 * (((k : ℝ) ^ 3 / 8) * L.card) := by ring
          _ ≤ 8 * (((k : ℝ) - 1) ^ 3 * L.card) := by gcongr
          _ ≤ 8 * (512 * (P.card : ℝ) ^ 2) := by gcongr
          _ = 4096 * (P.card : ℝ) ^ 2 := by ring
      linarith [show (0 : ℝ) ≤ 16 * P.card / k by positivity]
  · have hm_le : (L.card : ℝ) ≤ 16 * (P.card : ℝ) / k := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (L.card : ℝ) * k = 2 * ((k : ℝ) / 2 * L.card) := by ring
        _ ≤ 2 * (((k : ℝ) - 1) * L.card) := by gcongr
        _ ≤ 2 * (8 * P.card) := by gcongr
        _ = 16 * P.card := by ring
    linarith [show (0 : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 by positivity]

/-- **Beck's theorem (dyadic bucketing from Szemeredi-Trotter)**:
given `P : Finset (ℝ × ℝ)` satisfying the Szemeredi-Trotter incidence bound on subsets of
`distinctLines P`, either some line contains at least `(1 / (4 * 2 ^ 36 : ℝ)) * P.card` points
of `P`, or `(distinctLines P).card ≥ (1 / (4 * 2 ^ 36 : ℝ)) * (P.card : ℝ) ^ 2`. -/
theorem beck_of_incidence_bound (P : Finset (ℝ × ℝ))
    (hST : ∀ L' ⊆ distinctLines P, (incidences P L' : ℝ) ≤
      4 * ((P.card : ℝ) * L'.card) ^ ((2 : ℝ) / 3) + 4 * P.card + L'.card) :
    (∃ ℓ : Line2D, (1 / (4 * 2 ^ 36 : ℝ)) * P.card ≤ (P.filter (fun p => ℓ.Mem p)).card) ∨
      (1 / (4 * 2 ^ 36 : ℝ)) * (P.card : ℝ) ^ 2 ≤ (distinctLines P).card := by
  classical
  by_cases hsmall : P.card < 4
  · by_cases h0 : P.card = 0
    · right
      rw [h0]
      simp
    · left
      have hpos : 0 < P.card := Nat.pos_of_ne_zero h0
      rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      let ℓ : Line2D := ⟨p, (1, 0), by simp⟩
      refine ⟨ℓ, ?_⟩
      have hmem : ℓ.Mem p := ⟨0, by simp [ℓ]⟩
      have h1 : (1 : ℝ) ≤ (P.filter (fun q => ℓ.Mem q)).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hmem⟩⟩
      have hn4 : (P.card : ℝ) ≤ 4 := by exact_mod_cast hsmall.le
      nlinarith [show (1 : ℝ) / (4 * 2 ^ 36 : ℝ) ≤ 1 / 4 by norm_num]
  · push Not at hsmall
    let n : ℕ := P.card
    let K : ℕ := 2 ^ 18
    let c₀ : ℝ := 1 / 1024
    by_cases hcol : ∃ ℓ ∈ distinctLines P, c₀ * n < (P.filter (fun p => ℓ.Mem p)).card
    · left
      rcases hcol with ⟨ℓ, _, hℓ⟩
      refine ⟨ℓ, ?_⟩
      have hc : (1 / (4 * 2 ^ 36 : ℝ)) * n ≤ c₀ * n := by
        dsimp only [c₀]
        gcongr
        norm_num
      exact le_trans hc hℓ.le
    · right
      push Not at hcol
      let deg := fun ℓ : Line2D => (P.filter (fun p => ℓ.Mem p)).card
      let L_low := (distinctLines P).filter (fun ℓ => deg ℓ < K)
      let L_mid := (distinctLines P).filter (fun ℓ => K ≤ deg ℓ)
      have hsum_split : ∑ ℓ ∈ distinctLines P, (deg ℓ).choose 2 =
          ∑ ℓ ∈ L_low, (deg ℓ).choose 2 + ∑ ℓ ∈ L_mid, (deg ℓ).choose 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (distinctLines P) (fun ℓ => deg ℓ < K)]
        congr 1
        refine Finset.sum_congr (by ext ℓ; simp [L_mid]) fun _ _ => rfl
      have hmid_le : (∑ ℓ ∈ L_mid, ((deg ℓ).choose 2 : ℝ)) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ 2 := by
        let J := (Finset.range (n + 1)).filter (fun j => 18 ≤ j)
        have hpart_mid : L_mid ⊆ J.biUnion (fun j =>
            (distinctLines P).filter (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1))) := by
          intro ℓ hℓ
          simp only [L_mid, Finset.mem_filter] at hℓ
          have hdeg_le : deg ℓ ≤ n := Finset.card_filter_le P _
          have hex_j : ∃ j, 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1) := by
            have hKpos : 0 < deg ℓ := lt_of_lt_of_le (by positivity) hℓ.2
            refine ⟨Nat.log 2 (deg ℓ), Nat.pow_log_le_self 2 hKpos.ne',
              Nat.lt_pow_succ_log_self (by norm_num) (deg ℓ)⟩
          rcases hex_j with ⟨j, hj1, hj2⟩
          rw [Finset.mem_biUnion]
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
            Finset.mem_filter.mpr ⟨hℓ.1, hj1, hj2⟩⟩
          · have hj_le : j < 2 ^ j := Nat.lt_two_pow_self
            omega
          · by_contra hj18
            push Not at hj18
            have hpow : 2 ^ (j + 1) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hj18
            omega
        have hsum_J : (∑ ℓ ∈ L_mid, ((deg ℓ).choose 2 : ℝ)) ≤
            ∑ j ∈ J, ∑ ℓ ∈ (distinctLines P).filter (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)),
              ((deg ℓ).choose 2 : ℝ) := by
          calc
            (∑ ℓ ∈ L_mid, ((deg ℓ).choose 2 : ℝ))
              ≤ ∑ ℓ ∈ J.biUnion (fun j =>
                  (distinctLines P).filter (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1))),
                  ((deg ℓ).choose 2 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hpart_mid fun _ _ _ => Nat.cast_nonneg _
            _ = ∑ j ∈ J, ∑ ℓ ∈ (distinctLines P).filter
                  (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)), ((deg ℓ).choose 2 : ℝ) := by
                refine Finset.sum_biUnion ?_
                intro i _ k _ hik
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro ℓ h1 h2
                simp only [Finset.mem_filter] at h1 h2
                rcases lt_or_gt_of_ne hik with hlt | hlt
                · have hpow : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
                  omega
                · have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
                  omega
        have hbucket : ∀ j ∈ J,
            (∑ ℓ ∈ (distinctLines P).filter (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)),
              ((deg ℓ).choose 2 : ℝ)) ≤
            8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j + 32 * (n : ℝ) * (2 : ℝ) ^ j := by
          intro j hj
          let B := (distinctLines P).filter (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1))
          by_cases hB_empty : B = ∅
          · simp [B, hB_empty]
            positivity
          · have hB_ne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB_empty
            rcases hB_ne with ⟨ℓ₀, hℓ₀⟩
            have hℓ₀_mem := Finset.mem_filter.mp hℓ₀
            have h2j_le_cn : ((2 : ℝ) ^ j) ≤ c₀ * n := by
              have h1 : (2 ^ j : ℝ) ≤ deg ℓ₀ := by exact_mod_cast hℓ₀_mem.2.1
              have h2 : (deg ℓ₀ : ℝ) ≤ c₀ * n := hcol ℓ₀ hℓ₀_mem.1
              linarith
            have hj18 : 18 ≤ j := (Finset.mem_filter.mp hj).2
            have hk2 : 2 ≤ 2 ^ j := by
              calc
                2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hB_sub : B ⊆ distinctLines P := Finset.filter_subset _ _
            have hB_card := rich_lines_bound (L' := P) hk2 B
              (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.1) (hST B hB_sub)
            have hdeg_le : ∀ ℓ ∈ B, ((deg ℓ).choose 2 : ℝ) ≤ 2 * ((2 : ℝ) ^ j) ^ 2 := by
              intro ℓ hℓ
              have hlt := (Finset.mem_filter.mp hℓ).2.2
              have hnat : (deg ℓ).choose 2 ≤ 2 * (2 ^ j) ^ 2 := by
                rw [Nat.choose_two_right]
                have h1 : deg ℓ ≤ 2 * 2 ^ j := by rw [pow_succ'] at hlt; omega
                have h2 : deg ℓ * (deg ℓ - 1) ≤ (2 * 2 ^ j) * (2 * 2 ^ j) :=
                  Nat.mul_le_mul h1 (Nat.sub_le_of_le_add (by omega))
                have h3 : (2 * 2 ^ j) * (2 * 2 ^ j) = 2 * (2 * (2 ^ j) ^ 2) := by ring
                omega
              exact_mod_cast hnat
            calc
              ∑ ℓ ∈ B, ((deg ℓ).choose 2 : ℝ)
                ≤ ∑ _ℓ ∈ B, (2 * ((2 : ℝ) ^ j) ^ 2) := Finset.sum_le_sum hdeg_le
              _ = B.card * (2 * ((2 : ℝ) ^ j) ^ 2) := by simp
              _ ≤ (4096 * (n : ℝ) ^ 2 / ((2 ^ j : ℕ) : ℝ) ^ 3 +
                    16 * (n : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (2 * ((2 : ℝ) ^ j) ^ 2) := by
                  gcongr
              _ = 8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j + 32 * (n : ℝ) * (2 : ℝ) ^ j := by
                  push_cast
                  have hne0 : (2 : ℝ) ^ j ≠ 0 := by positivity
                  field_simp
                  ring
        have hsum_inv : (∑ j ∈ J, (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j)) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
          have hJ_sub : J ⊆ Finset.Ico 18 (n + 1) := by
            intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_range] at hj
            exact Finset.mem_Ico.mpr ⟨hj.2, hj.1⟩
          have hgeo : ∑ j ∈ Finset.Ico 18 (n + 1), ((1 / 2 : ℝ) ^ j) ≤ 2 * (1 / 2 : ℝ) ^ 18 := by
            by_cases hn18 : 18 ≤ n + 1
            · rw [Finset.sum_Ico_eq_sum_range]
              have hfac : ∑ x ∈ Finset.range (n + 1 - 18), (1 / 2 : ℝ) ^ (18 + x) =
                  (1 / 2 : ℝ) ^ 18 * ∑ x ∈ Finset.range (n + 1 - 18), (1 / 2 : ℝ) ^ x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [pow_add]
              rw [hfac]
              have hgs : ∑ x ∈ Finset.range (n + 1 - 18), (1 / 2 : ℝ) ^ x ≤ 2 := by
                rw [geom_sum_eq (by norm_num)]
                have h2 : ((1 / 2 : ℝ) ^ (n + 1 - 18) - 1) / (1 / 2 - 1) =
                    2 - 2 * (1 / 2 : ℝ) ^ (n + 1 - 18) := by ring
                have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1 - 18) := by positivity
                linarith
              nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 18 by positivity]
            · have : Finset.Ico 18 (n + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
              rw [this, Finset.sum_empty]
              positivity
          calc
            ∑ j ∈ J, (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j)
              = 8192 * (n : ℝ) ^ 2 * ∑ j ∈ J, ((1 / 2 : ℝ) ^ j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [one_div, inv_pow, div_eq_mul_inv]
            _ ≤ 8192 * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico 18 (n + 1), ((1 / 2 : ℝ) ^ j) := by
                gcongr
            _ ≤ 8192 * (n : ℝ) ^ 2 * (2 * (1 / 2 : ℝ) ^ 18) := by gcongr
            _ = (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by ring
        have hsum_pow : (∑ j ∈ J.filter (fun j => ∃ ℓ ∈ distinctLines P,
            2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)), (32 * (n : ℝ) * (2 : ℝ) ^ j)) ≤
            (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
          let J' := J.filter (fun j => ∃ ℓ ∈ distinctLines P, 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1))
          by_cases hJ'_empty : J' = ∅
          · simp [J', hJ'_empty]
          · have hJ'_ne : J'.Nonempty := Finset.ne_empty_iff_nonempty.mp hJ'_empty
            let M := J'.max' hJ'_ne
            have hM_mem : M ∈ J' := Finset.max'_mem J' hJ'_ne
            have hM_le_cn : (2 : ℝ) ^ M ≤ c₀ * n := by
              rcases (Finset.mem_filter.mp hM_mem).2 with ⟨ℓ, hℓ, h1, _⟩
              have h1R : (2 : ℝ) ^ M ≤ deg ℓ := by exact_mod_cast h1
              linarith [hcol ℓ hℓ]
            have hJ'_sub : J' ⊆ Finset.range (M + 1) := by
              intro j hj
              rw [Finset.mem_range]
              exact Nat.lt_succ_of_le (Finset.le_max' J' j hj)
            have hgeo2 : ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ M := by
              rw [geom_sum_eq (by norm_num)]
              have h1 : ((2 : ℝ) ^ (M + 1) - 1) / (2 - 1) = 2 * (2 : ℝ) ^ M - 1 := by
                rw [pow_succ']; ring
              linarith
            calc
              ∑ j ∈ J', (32 * (n : ℝ) * (2 : ℝ) ^ j)
                = 32 * (n : ℝ) * ∑ j ∈ J', (2 : ℝ) ^ j := by rw [Finset.mul_sum]
              _ ≤ 32 * (n : ℝ) * ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ j := by
                  gcongr
              _ ≤ 32 * (n : ℝ) * (2 * (2 : ℝ) ^ M) := by gcongr
              _ ≤ 32 * (n : ℝ) * (2 * (c₀ * n)) := by gcongr
              _ = (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by dsimp only [c₀]; ring
        let J' := J.filter (fun j => ∃ ℓ ∈ distinctLines P, 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1))
        have hJ_split : (∑ j ∈ J, ∑ ℓ ∈ (distinctLines P).filter
            (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)), ((deg ℓ).choose 2 : ℝ)) =
            ∑ j ∈ J', ∑ ℓ ∈ (distinctLines P).filter
              (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)), ((deg ℓ).choose 2 : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot => ?_
          have hBempty : (distinctLines P).filter
              (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ℓ hℓ
            apply hjnot
            rw [Finset.mem_filter] at hℓ ⊢
            exact ⟨hj, ℓ, hℓ.1, hℓ.2⟩
          simp [hBempty]
        have hJ'_subJ : J' ⊆ J := Finset.filter_subset _ _
        have hJ'_le : (∑ j ∈ J', (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j)) ≤
            ∑ j ∈ J, (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ'_subJ fun _ _ _ => by positivity
        calc
          (∑ ℓ ∈ L_mid, ((deg ℓ).choose 2 : ℝ))
            ≤ ∑ j ∈ J', ∑ ℓ ∈ (distinctLines P).filter
                (fun ℓ => 2 ^ j ≤ deg ℓ ∧ deg ℓ < 2 ^ (j + 1)), ((deg ℓ).choose 2 : ℝ) := by
              rw [← hJ_split]; exact hsum_J
          _ ≤ ∑ j ∈ J', (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j + 32 * (n : ℝ) * (2 : ℝ) ^ j) := by
              refine Finset.sum_le_sum fun j hj => hbucket j (Finset.mem_filter.mp hj).1
          _ = (∑ j ∈ J', (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j)) +
                (∑ j ∈ J', (32 * (n : ℝ) * (2 : ℝ) ^ j)) := Finset.sum_add_distrib
          _ ≤ (∑ j ∈ J, (8192 * (n : ℝ) ^ 2 / (2 : ℝ) ^ j)) +
                (∑ j ∈ J', (32 * (n : ℝ) * (2 : ℝ) ^ j)) :=
              add_le_add hJ'_le le_rfl
          _ ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 2 + (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
              exact add_le_add hsum_inv hsum_pow
          _ = (1 / 8 : ℝ) * (n : ℝ) ^ 2 := by ring
      have htot_ge : (3 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ (n.choose 2 : ℝ) := by
        have hnat : 3 * n ^ 2 ≤ 8 * n.choose 2 := by
          rw [Nat.choose_two_right]
          have h8 : 8 * (n * (n - 1) / 2) = 4 * (n * (n - 1)) := by
            have hev : 2 ∣ n * (n - 1) := by
              rw [← even_iff_two_dvd]
              exact Nat.even_mul_pred_self n
            rcases hev with ⟨t, ht⟩
            rw [ht]
            omega
          rw [h8]
          have hsub : n * (n - 1) + n = n ^ 2 := by
            cases n with
            | zero => simp
            | succ k => simp [sq]; ring
          nlinarith [show 4 ≤ n from hsmall]
        have hR : (3 : ℝ) * (n : ℝ) ^ 2 ≤ 8 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
        linarith
      have hlow_ge : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ ∑ ℓ ∈ L_low, ((deg ℓ).choose 2 : ℝ) := by
        have hsumR : (n.choose 2 : ℝ) =
            ∑ ℓ ∈ L_low, ((deg ℓ).choose 2 : ℝ) + ∑ ℓ ∈ L_mid, ((deg ℓ).choose 2 : ℝ) := by
          have h := congr_arg (Nat.cast (R := ℝ)) (sum_choose_two_distinctLines P)
          have hsplitR : (∑ ℓ ∈ distinctLines P, ((deg ℓ).choose 2 : ℝ)) =
              ∑ ℓ ∈ L_low, ((deg ℓ).choose 2 : ℝ) + ∑ ℓ ∈ L_mid, ((deg ℓ).choose 2 : ℝ) := by
            exact_mod_cast hsum_split
          push_cast at h hsplitR ⊢
          rw [← h, ← hsplitR]
        linarith only [htot_ge, hmid_le, hsumR]
      have hlow_le : ∑ ℓ ∈ L_low, ((deg ℓ).choose 2 : ℝ) ≤ L_low.card * ((2 : ℝ) ^ 36) := by
        calc
          ∑ ℓ ∈ L_low, ((deg ℓ).choose 2 : ℝ)
            ≤ ∑ _ℓ ∈ L_low, ((2 : ℝ) ^ 36) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              have hlt : deg ℓ < K := (Finset.mem_filter.mp hℓ).2
              have hnat : (deg ℓ).choose 2 ≤ 2 ^ 36 := by
                rw [Nat.choose_two_right]
                have h1 : deg ℓ ≤ 2 ^ 18 := hlt.le
                have h2 : deg ℓ * (deg ℓ - 1) ≤ 2 ^ 18 * 2 ^ 18 :=
                  Nat.mul_le_mul h1 (Nat.sub_le_of_le_add (by omega))
                have h3 : 2 ^ 18 * 2 ^ 18 = 2 ^ 36 := by norm_num
                omega
              exact_mod_cast hnat
          _ = L_low.card * ((2 : ℝ) ^ 36) := by simp
      have hLlow_le_L : (L_low.card : ℝ) ≤ (distinctLines P).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      nlinarith

/-- **Beck's theorem (geometry)**: there exists a universal constant `c > 0` such that for any
finite set `P` of `n` points in `ℝ²` satisfying the crossing-number / Euler hypothesis on
subsets of `distinctLines P`, either at least `c * n` points of `P` are collinear, or `P`
determines at least `c * n ^ 2` distinct lines. -/
theorem beck_theorem (P : Finset (ℝ × ℝ))
    (heuler : ∀ L' ⊆ distinctLines P,
      ∀ [DecidableRel (incidenceGraph P L').Adj], ∀ S : Finset P,
        (((incidenceGraph P L').edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ) ≤
          3 * S.card + ((crossings P L').filter (fun c => ∀ e ∈ c, ∀ u ∈ e, u ∈ S)).card) :
    (∃ ℓ : Line2D, (1 / (4 * 2 ^ 36 : ℝ)) * P.card ≤ (P.filter (fun p => ℓ.Mem p)).card) ∨
      (1 / (4 * 2 ^ 36 : ℝ)) * (P.card : ℝ) ^ 2 ≤ (distinctLines P).card := by
  refine beck_of_incidence_bound P fun L' hL' => ?_
  refine szemeredi_trotter P L' (fun ℓ₁ h₁ ℓ₂ h₂ hne =>
    distinctLines_distinct (hL' h₁) (hL' h₂) hne) (fun S => heuler L' hL' S)

end BeckGeometry

end
