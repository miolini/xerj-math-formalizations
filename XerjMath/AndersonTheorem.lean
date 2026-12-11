/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import XerjMath.BrunnMinkowski

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Anderson's Theorem

This file formalizes **Anderson's theorem** (Xerj Math `Q4753992`, MSC 52A20 / 60E15)
in `Fin n → ℝ`, via `XerjMath.BrunnMinkowski`:
if `K ⊆ Fin n → ℝ` is a symmetric (`-K = K`) convex measurable set and
`f : (Fin n → ℝ) → ℝ` is a symmetric (`f (-x) = f x`), non-negative, quasi-concave
(every superlevel set `{x | c ≤ f x}` is convex) measurable function, then for every
direction `y : Fin n → ℝ`, the function `t ↦ ∫ x in K, f (x + t • y)` is
non-increasing on `[0, ∞)` (in particular, `∫ x in K, f (x + y) ≤ ∫ x in K, f (x + t • y)`
for all `t ∈ [0, 1]`).

## Main results

- `AndersonTheorem.IsSymmetricSet`: origin-symmetry predicate `∀ x, x ∈ K → -x ∈ K`.
- `AndersonTheorem.IsQuasiConcave`: quasi-concavity `∀ c : ℝ, Convex ℝ {x | c ≤ f x}`.
- `AndersonTheorem.anderson_sets`: volume inequality for symmetric convex measurable sets `K, L`:
  `volume (K ∩ (fun z => z + y) '' L) ≤ volume (K ∩ (fun z => z + t • y) '' L)` for `t ∈ [0, 1]`.
- `AndersonTheorem.anderson_lintegral`: `∫⁻` version for non-negative measurable symmetric
  quasi-concave functions.
- `AndersonTheorem.anderson_theorem`: Bochner integral version for `t ∈ [0, 1]`.
- `AndersonTheorem.anderson_theorem_antitone`: `AntitoneOn (fun t => ∫ x in K, f (x + t • y)) (Ici 0)`.
- `AndersonTheorem.anderson_theorem_shift`: shifted-set form
  `∫ x in (fun z => z + y) '' K, f x ≤ ∫ x in (fun z => z + t • y) '' K, f x`.
-/

open Filter MeasureTheory Set
open scoped Pointwise

namespace AndersonTheorem

/-! ### Auxiliary lemmas -/

private lemma measurableSet_translate {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (v : Fin n → ℝ) :
    MeasurableSet ((fun z => z + v) '' S) := by
  have heq : (fun z => z + v) '' S = (fun x => x - v) ⁻¹' S := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨x - v, hx, sub_add_cancel x v⟩
  rw [heq]
  exact hS.preimage (measurable_id.sub_const v)

/-! ### Public definitions and main theorems -/

public section

/-- Origin-symmetry of a set `K`: `x ∈ K → -x ∈ K`. -/
def IsSymmetricSet {E : Type*} [Neg E] (K : Set E) : Prop :=
  ∀ x : E, x ∈ K → -x ∈ K

/-- Quasi-concavity (unimodality) of a real-valued function `f`: every superlevel set
`{x | c ≤ f x}` is convex. -/
def IsQuasiConcave {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∀ c : ℝ, Convex ℝ {x : E | c ≤ f x}

/-- **Anderson's theorem for sets**: if `K, L ⊆ Fin n → ℝ` are symmetric convex measurable sets,
`y : Fin n → ℝ`, and `t ∈ [0, 1]`, then
`volume (K ∩ (fun z => z + y) '' L) ≤ volume (K ∩ (fun z => z + t • y) '' L)`. -/
theorem anderson_sets {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hK_symm : IsSymmetricSet K) (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    (hL_symm : IsSymmetricSet L) (hL_conv : Convex ℝ L) (hL_meas : MeasurableSet L)
    (y : Fin n → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (K ∩ (fun z => z + y) '' L) ≤ volume (K ∩ (fun z => z + t • y) '' L) := by
  by_cases ht_eq : t = 1
  · subst ht_eq
    simp
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
  let A : Set (Fin n → ℝ) := K ∩ (fun z => z + y) '' L
  let B : Set (Fin n → ℝ) := -A
  by_cases hA_ne : ¬ A.Nonempty
  · change volume A ≤ _
    rw [not_nonempty_iff_eq_empty.mp hA_ne, measure_empty]
    simp
  rw [not_not] at hA_ne
  have hB_ne : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    exact ⟨-a, by simp [B, ha]⟩
  have hA_meas : MeasurableSet A := hK_meas.inter (measurableSet_translate hL_meas y)
  have hB_meas : MeasurableSet B := hA_meas.neg
  have hB_vol : volume B = volume A := by
    have hneg : B = (-1 : ℝ) • A := by
      ext x
      simp [B]
    rw [hneg, Measure.addHaar_smul volume (-1) A]
    simp
  let c₁ : ℝ := (1 + t) / 2
  let c₂ : ℝ := (1 - t) / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
  have hc_sum : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; ring
  have hsub : c₁ • A + c₂ • B ⊆ K ∩ (fun z => z + t • y) '' L := by
    rintro x ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    have haK : a ∈ K := ha.1
    have hnb : -b ∈ A := by simpa [B] using hb
    have hbK : b ∈ K := by simpa using hK_symm (-b) hnb.1
    have hK_mem : c₁ • a + c₂ • b ∈ K :=
      hK_conv haK hbK hc₁_pos.le hc₂_pos.le hc_sum
    refine ⟨hK_mem, ?_⟩
    obtain ⟨l₁, hl₁, hla⟩ := ha.2
    obtain ⟨l₂, hl₂, hlb⟩ := hnb.2
    have hl₂' : -l₂ ∈ L := hL_symm l₂ hl₂
    have hL_comb : c₁ • l₁ + c₂ • (-l₂) ∈ L :=
      hL_conv hl₁ hl₂' hc₁_pos.le hc₂_pos.le hc_sum
    refine ⟨c₁ • l₁ + c₂ • (-l₂), hL_comb, ?_⟩
    have ha_eq : a = l₁ + y := hla.symm
    have hb_eq : b = -l₂ - y := by
      have : -b = l₂ + y := hlb.symm
      calc b = -(-b) := (neg_neg b).symm
        _ = -(l₂ + y) := by rw [this]
        _ = -l₂ - y := by abel
    rw [ha_eq, hb_eq]
    have hty : t • y = c₁ • y - c₂ • y := by
      rw [← sub_smul]
      congr 1
      dsimp [c₁, c₂]
      ring
    calc c₁ • l₁ + c₂ • (-l₂) + t • y
        = c₁ • l₁ + c₂ • (-l₂) + (c₁ • y - c₂ • y) := by rw [hty]
      _ = c₁ • (l₁ + y) + c₂ • (-l₂ - y) := by
          simp only [smul_add, smul_sub]
          abel
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub_ne : (K ∩ (fun z => z + t • y) '' L).Nonempty := by
      obtain ⟨a, ha⟩ := hA_ne
      obtain ⟨b, hb⟩ := hB_ne
      exact ⟨c₁ • a + c₂ • b, hsub (Set.add_mem_add (Set.smul_mem_smul_set ha)
        (Set.smul_mem_smul_set hb))⟩
    have heq1 : A = univ := Subsingleton.eq_univ_of_nonempty hA_ne
    have heq2 : K ∩ (fun z => z + t • y) '' L = univ := Subsingleton.eq_univ_of_nonempty hsub_ne
    rw [show K ∩ (fun z => z + y) '' L = A from rfl, heq1, heq2]
  · have hsmulA : MeasurableSet (c₁ • A) := by
      have : c₁ • A = (fun x => c₁⁻¹ • x) ⁻¹' A := by
        ext x
        simp [Set.mem_smul_set_iff_inv_smul_mem₀ hc₁_pos.ne']
      rw [this]
      exact hA_meas.preimage (measurable_id.const_smul c₁⁻¹)
    have hsmulB : MeasurableSet (c₂ • B) := by
      have : c₂ • B = (fun x => c₂⁻¹ • x) ⁻¹' B := by
        ext x
        simp [Set.mem_smul_set_iff_inv_smul_mem₀ hc₂_pos.ne']
      rw [this]
      exact hB_meas.preimage (measurable_id.const_smul c₂⁻¹)
    have hbm := BrunnMinkowski.brunn_minkowski_measurable_ennreal hn
      hsmulA (hA_ne.smul_set) hsmulB (hB_ne.smul_set)
    have hpow : (0 : ℝ) < (1 : ℝ) / n := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    have hscale₁ : volume (c₁ • A) ^ ((1 : ℝ) / n) = ENNReal.ofReal c₁ * volume A ^ ((1 : ℝ) / n) := by
      rw [Measure.addHaar_smul_of_nonneg volume hc₁_pos.le A, hfinrank,
        ENNReal.mul_rpow_of_nonneg _ _ hpow.le, ENNReal.ofReal_pow hc₁_pos.le,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn_pos.ne', ENNReal.rpow_one]
    have hscale₂ : volume (c₂ • B) ^ ((1 : ℝ) / n) = ENNReal.ofReal c₂ * volume A ^ ((1 : ℝ) / n) := by
      rw [Measure.addHaar_smul_of_nonneg volume hc₂_pos.le B, hfinrank, hB_vol,
        ENNReal.mul_rpow_of_nonneg _ _ hpow.le, ENNReal.ofReal_pow hc₂_pos.le,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn_pos.ne', ENNReal.rpow_one]
    have hsum_c : ENNReal.ofReal c₁ + ENNReal.ofReal c₂ = 1 := by
      rw [← ENNReal.ofReal_add hc₁_pos.le hc₂_pos.le, hc_sum, ENNReal.ofReal_one]
    have hle_rpow : volume A ^ ((1 : ℝ) / n) ≤
        volume (K ∩ (fun z => z + t • y) '' L) ^ ((1 : ℝ) / n) := by
      calc volume A ^ ((1 : ℝ) / n)
          = (ENNReal.ofReal c₁ + ENNReal.ofReal c₂) * volume A ^ ((1 : ℝ) / n) := by
            rw [hsum_c, one_mul]
        _ = ENNReal.ofReal c₁ * volume A ^ ((1 : ℝ) / n) +
              ENNReal.ofReal c₂ * volume A ^ ((1 : ℝ) / n) := add_mul _ _ _
        _ = volume (c₁ • A) ^ ((1 : ℝ) / n) + volume (c₂ • B) ^ ((1 : ℝ) / n) := by
            rw [hscale₁, hscale₂]
        _ ≤ volume (c₁ • A + c₂ • B) ^ ((1 : ℝ) / n) := hbm
        _ ≤ volume (K ∩ (fun z => z + t • y) '' L) ^ ((1 : ℝ) / n) :=
            ENNReal.rpow_le_rpow (measure_mono hsub) hpow.le
    have hrpow : ∀ x : ENNReal, (x ^ ((1 : ℝ) / n)) ^ (n : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hn_pos.ne', ENNReal.rpow_one]
    calc volume A = (volume A ^ ((1 : ℝ) / n)) ^ (n : ℝ) := (hrpow _).symm
      _ ≤ (volume (K ∩ (fun z => z + t • y) '' L) ^ ((1 : ℝ) / n)) ^ (n : ℝ) :=
          ENNReal.rpow_le_rpow hle_rpow hn_pos.le
      _ = volume (K ∩ (fun z => z + t • y) '' L) := hrpow _

/-- **Anderson's theorem (`lintegral` form)**: for a symmetric convex measurable set `K`,
a symmetric, non-negative, quasi-concave measurable function `f : (Fin n → ℝ) → ℝ`,
`y : Fin n → ℝ`, and `t ∈ [0, 1]`,
`∫⁻ x in K, ENNReal.ofReal (f (x + y)) ≤ ∫⁻ x in K, ENNReal.ofReal (f (x + t • y))`. -/
theorem anderson_lintegral {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_symm : IsSymmetricSet K) (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    {f : (Fin n → ℝ) → ℝ} (hf_symm : ∀ x, f (-x) = f x) (hf_qc : IsQuasiConcave f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (y : Fin n → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫⁻ x in K, ENNReal.ofReal (f (x + y)) ∂volume ≤
      ∫⁻ x in K, ENNReal.ofReal (f (x + t • y)) ∂volume := by
  have hm1 : AEMeasurable (fun x => f (x + y)) (volume.restrict K) :=
    (hf_meas.comp (measurable_id.add_const y)).aemeasurable
  have hm2 : AEMeasurable (fun x => f (x + t • y)) (volume.restrict K) :=
    (hf_meas.comp (measurable_id.add_const (t • y))).aemeasurable
  rw [lintegral_eq_lintegral_meas_le (volume.restrict K) (Eventually.of_forall fun x => hf_nonneg _) hm1,
    lintegral_eq_lintegral_meas_le (volume.restrict K) (Eventually.of_forall fun x => hf_nonneg _) hm2]
  refine setLIntegral_mono' measurableSet_Ioi fun c _ => ?_
  let L : Set (Fin n → ℝ) := {z | c ≤ f z}
  have hL_symm : IsSymmetricSet L := fun z hz => by dsimp [L] at hz ⊢; rwa [hf_symm]
  have hL_conv : Convex ℝ L := hf_qc c
  have hL_meas : MeasurableSet L := measurableSet_le measurable_const hf_meas
  have hset1 : {x | c ≤ f (x + y)} ∩ K = K ∩ (fun z => z + (-y)) '' L := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image, L]
    constructor
    · rintro ⟨hxL, hxK⟩
      exact ⟨hxK, x + y, hxL, by abel⟩
    · rintro ⟨hxK, z, hzL, rfl⟩
      exact ⟨by simpa [sub_add_cancel] using hzL, hxK⟩
  have hset2 : {x | c ≤ f (x + t • y)} ∩ K = K ∩ (fun z => z + t • (-y)) '' L := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image, L]
    constructor
    · rintro ⟨hxL, hxK⟩
      exact ⟨hxK, x + t • y, hxL, by simp [smul_neg]⟩
    · rintro ⟨hxK, z, hzL, rfl⟩
      refine ⟨?_, hxK⟩
      have : z + t • (-y) + t • y = z := by simp [smul_neg]
      rwa [this]
  rw [Measure.restrict_apply' hK_meas, Measure.restrict_apply' hK_meas, hset1, hset2]
  exact anderson_sets hK_symm hK_conv hK_meas hL_symm hL_conv hL_meas (-y) ht0 ht1

/-- **Anderson's theorem (Bochner integral form)**:
if `K ⊆ Fin n → ℝ` is a symmetric convex measurable set and `f : (Fin n → ℝ) → ℝ` is a
symmetric, non-negative, quasi-concave measurable function such that `x ↦ f (x + y)` and
`x ↦ f (x + t • y)` are integrable on `K`, then for all `t ∈ [0, 1]`,
`∫ x in K, f (x + y) ≤ ∫ x in K, f (x + t • y)`. -/
theorem anderson_theorem {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_symm : IsSymmetricSet K) (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    {f : (Fin n → ℝ) → ℝ} (hf_symm : ∀ x, f (-x) = f x) (hf_qc : IsQuasiConcave f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (y : Fin n → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hint1 : IntegrableOn (fun x => f (x + y)) K)
    (hint2 : IntegrableOn (fun x => f (x + t • y)) K) :
    ∫ x in K, f (x + y) ≤ ∫ x in K, f (x + t • y) := by
  have hlin := anderson_lintegral hK_symm hK_conv hK_meas hf_symm hf_qc hf_nonneg hf_meas y ht0 ht1
  have hfin1 : ∫⁻ x in K, ENNReal.ofReal (f (x + y)) ∂volume ≠ ⊤ :=
    (Integrable.lintegral_lt_top hint1).ne
  have hfin2 : ∫⁻ x in K, ENNReal.ofReal (f (x + t • y)) ∂volume ≠ ⊤ :=
    (Integrable.lintegral_lt_top hint2).ne
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hf_nonneg _)
    hint1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hf_nonneg _)
    hint2.aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal hfin1 hfin2).mpr hlin

/-- **Anderson's theorem (ray monotonicity form)**:
for `K` and `f` as above and any direction `y`, the function
`t ↦ ∫ x in K, f (x + t • y)` is antitone (non-increasing) on `[0, ∞)`. -/
theorem anderson_theorem_antitone {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_symm : IsSymmetricSet K) (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    {f : (Fin n → ℝ) → ℝ} (hf_symm : ∀ x, f (-x) = f x) (hf_qc : IsQuasiConcave f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (y : Fin n → ℝ) (hint : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x => f (x + t • y)) K) :
    AntitoneOn (fun t => ∫ x in K, f (x + t • y)) (Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  by_cases ht₂0 : t₂ = 0
  · have ht₁0 : t₁ = 0 := le_antisymm (hle.trans ht₂0.le) ht₁
    subst ht₁0 ht₂0
    exact le_rfl
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm ht₂0)
  let s : ℝ := t₁ / t₂
  have hs0 : 0 ≤ s := div_nonneg ht₁ ht₂_pos.le
  have hs1 : s ≤ 1 := (div_le_one ht₂_pos).mpr hle
  have h1 : t₁ • y = s • (t₂ • y) := by
    rw [smul_smul, div_mul_cancel₀ t₁ ht₂0]
  dsimp only
  rw [h1]
  exact anderson_theorem hK_symm hK_conv hK_meas hf_symm hf_qc hf_nonneg hf_meas
    (t₂ • y) hs0 hs1 (hint t₂ ht₂) (by simpa [← h1] using hint t₁ ht₁)

/-- **Anderson's theorem (shifted-set form)**:
`∫ x in (fun z => z + y) '' K, f x ≤ ∫ x in (fun z => z + t • y) '' K, f x` for `t ∈ [0, 1]`. -/
theorem anderson_theorem_shift {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_symm : IsSymmetricSet K) (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    {f : (Fin n → ℝ) → ℝ} (hf_symm : ∀ x, f (-x) = f x) (hf_qc : IsQuasiConcave f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (y : Fin n → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hint1 : IntegrableOn (fun x => f (x + y)) K)
    (hint2 : IntegrableOn (fun x => f (x + t • y)) K) :
    ∫ x in (fun z => z + y) '' K, f x ≤ ∫ x in (fun z => z + t • y) '' K, f x := by
  have htr1 : ∫ x in (fun z => z + y) '' K, f x = ∫ x in K, f (x + y) := by
    have hm : Measure.map (fun z => z + y) volume = volume := map_add_right_eq_self volume y
    conv_lhs => rw [← hm, (measurableEmbedding_addRight y).setIntegral_map]
    rw [preimage_image_eq K (add_left_injective y)]
  have htr2 : ∫ x in (fun z => z + t • y) '' K, f x = ∫ x in K, f (x + t • y) := by
    have hm : Measure.map (fun z => z + t • y) volume = volume :=
      map_add_right_eq_self volume (t • y)
    conv_lhs => rw [← hm, (measurableEmbedding_addRight (t • y)).setIntegral_map]
    rw [preimage_image_eq K (add_left_injective (t • y))]
  rw [htr1, htr2]
  exact anderson_theorem hK_symm hK_conv hK_meas hf_symm hf_qc hf_nonneg hf_meas
    y ht0 ht1 hint1 hint2

end

end AndersonTheorem
