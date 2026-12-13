module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Balinski's Theorem

We prove Balinski's theorem (1961): for any `d`-dimensional convex polytope
`P = convexHull ℝ V` in a finite-dimensional real normed space `E` of dimension `d ≥ 1`
with vertex set `V` (extreme points of `P`), the 1-skeleton graph `oneSkeleton V`
(whose edges are the 1-dimensional faces `IsExtreme ℝ P (segment ℝ u v)`) is `d`-vertex-connected:
removing any `S ⊆ V` with `|S| < d` leaves a nonempty connected induced subgraph.
-/

namespace BalinskiTheorem

public section

open Set Finset

/-- The 1-skeleton graph of a convex polytope with vertex set `V`: two distinct vertices
`u, v ∈ V` are adjacent iff `segment ℝ (u : E) (v : E)` is an extreme subset (1-face) of
`convexHull ℝ (V : Set E)`. -/
def oneSkeleton {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Finset E) : SimpleGraph V where
  Adj u v := (u ≠ v) ∧ IsExtreme ℝ (convexHull ℝ (V : Set E)) (segment ℝ (u : E) (v : E))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end

section Helpers

open Classical

/-- An extreme point of `convexHull ℝ V` does not lie in `convexHull ℝ (V.erase u)`. -/
private lemma not_mem_convexHull_erase_of_mem_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Finset E) {u : E} (_huV : u ∈ V)
    (hu : u ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ) :
    u ∉ convexHull ℝ ((V.erase u : Finset E) : Set E) := by
  intro hmem
  rw [Finset.mem_convexHull] at hmem
  obtain ⟨w, hw0, hw1, hcm⟩ := hmem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  have hex_pos : ∃ v ∈ V.erase u, 0 < w v := by
    by_contra hno
    push Not at hno
    have h0 : ∑ v ∈ V.erase u, w v = 0 := Finset.sum_eq_zero fun v hv =>
      le_antisymm (hno v hv) (hw0 v hv)
    linarith
  obtain ⟨v, hv, hv_pos⟩ := hex_pos
  have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hv_lt : w v < 1 := by
    by_contra hge
    have h1 : w v = 1 := le_antisymm
      (hw1 ▸ Finset.single_le_sum (fun x hx => hw0 x hx) hv) (not_lt.mp hge)
    have hrest : ∀ x ∈ (V.erase u).erase v, w x = 0 := fun x hx => by
      have hx' := Finset.mem_of_mem_erase hx
      have hsum : w v + ∑ y ∈ (V.erase u).erase v, w y = 1 := by
        rw [Finset.add_sum_erase _ _ hv]; exact hw1
      have h0 : ∑ y ∈ (V.erase u).erase v, w y = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
        hw0 y (Finset.mem_of_mem_erase hy)).mp h0 x hx
    have hu_eq : v = u := by
      rw [← hcm, ← Finset.add_sum_erase _ _ hv]
      simp only [id_eq]
      rw [Finset.sum_eq_zero fun x hx => by rw [hrest x hx, zero_smul], add_zero, h1, one_smul]
    exact hv_ne hu_eq
  let s : ℝ := 1 - w v
  have hs_pos : 0 < s := sub_pos.mpr hv_lt
  let w' : E → ℝ := fun x => if x = v then 0 else w x / s
  let r : E := ((V.erase u).erase v).centerMass w' id
  have hr_mem : r ∈ convexHull ℝ ((V.erase u : Finset E) : Set E) := by
    apply Finset.centerMass_mem_convexHull
    · intro x hx
      have hx' := Finset.mem_of_mem_erase hx
      by_cases hxv : x = v
      · simp [w', hxv]
      · simp [w', hxv, div_nonneg (hw0 x hx') hs_pos.le]
    · have hsum : ∑ x ∈ (V.erase u).erase v, w x = s := by
        have := hw1
        rw [← Finset.add_sum_erase _ _ hv] at this
        linarith
      have hsum1 : ∑ x ∈ (V.erase u).erase v, w' x = 1 := by
        calc ∑ x ∈ (V.erase u).erase v, w' x
            = ∑ x ∈ (V.erase u).erase v, w x * s⁻¹ := Finset.sum_congr rfl fun x hx => by
              simp [w', (Finset.mem_erase.mp hx).1, div_eq_mul_inv]
          _ = (∑ x ∈ (V.erase u).erase v, w x) * s⁻¹ := (Finset.sum_mul _ _ _).symm
          _ = s * s⁻¹ := by rw [hsum]
          _ = 1 := mul_inv_cancel₀ hs_pos.ne'
      rw [hsum1]; exact zero_lt_one
    · intro x hx; exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase hx)
  have hsub : convexHull ℝ ((V.erase u : Finset E) : Set E) ⊆ convexHull ℝ (V : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset u V))
  have hr_P : r ∈ convexHull ℝ (V : Set E) := hsub hr_mem
  have hv_P : v ∈ convexHull ℝ (V : Set E) :=
    subset_convexHull ℝ (V : Set E) (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hv))
  have hr_eq : s • r = ∑ x ∈ (V.erase u).erase v, w x • x := by
    have hsum1 : ∑ x ∈ (V.erase u).erase v, w' x = 1 := by
      have hsum : ∑ x ∈ (V.erase u).erase v, w x = s := by
        have := hw1; rw [← Finset.add_sum_erase _ _ hv] at this; linarith
      calc ∑ x ∈ (V.erase u).erase v, w' x
          = ∑ x ∈ (V.erase u).erase v, w x * s⁻¹ := Finset.sum_congr rfl fun x hx => by
            simp [w', (Finset.mem_erase.mp hx).1, div_eq_mul_inv]
        _ = (∑ x ∈ (V.erase u).erase v, w x) * s⁻¹ := (Finset.sum_mul _ _ _).symm
        _ = s * s⁻¹ := by rw [hsum]
        _ = 1 := mul_inv_cancel₀ hs_pos.ne'
    dsimp [r]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp [w', id]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hx).1), smul_smul,
      mul_div_cancel₀ _ hs_pos.ne']
  have hu_seg : u ∈ openSegment ℝ v r := by
    have hu_eq : u = w v • v + ∑ x ∈ (V.erase u).erase v, w x • x := by
      calc u = ∑ x ∈ V.erase u, w x • x := by simpa only [id_eq] using hcm.symm
        _ = w v • v + ∑ x ∈ (V.erase u).erase v, w x • x := (Finset.add_sum_erase _ _ hv).symm
    refine ⟨w v, s, hv_pos, hs_pos, by ring, ?_⟩
    rw [hr_eq, ← hu_eq]
  exact hv_ne ((mem_extremePoints.mp hu).2 v hv_P r hr_P hu_seg).1

/-- For an extreme point `u` of `P = convexHull ℝ V` with `2 ≤ V.card`, there exists a vertex
`w ∈ V.erase u` such that `segment ℝ u w` is an extreme subset of `P`. -/
private lemma exists_extreme_edge_of_mem_extremePoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Finset E) (hV_ext : (V : Set E) ⊆ (convexHull ℝ (V : Set E)).extremePoints ℝ)
    {u : E} (hu : u ∈ V) (hcard : 2 ≤ V.card) :
    ∃ w ∈ V.erase u, IsExtreme ℝ (convexHull ℝ (V : Set E)) (segment ℝ u w) := by
  let P : Set E := convexHull ℝ (V : Set E)
  have hQ_ne : (V.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
  let Q : Set E := convexHull ℝ ((V.erase u : Finset E) : Set E)
  have hu_not_Q : u ∉ Q := not_mem_convexHull_erase_of_mem_extremePoints V hu (hV_ext hu)
  obtain ⟨ψ₀, c₀, hψ_lt, hψ_gt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((V.erase u).finite_toSet.isClosed_convexHull ℝ) hu_not_Q
  -- Shift and scale `ψ₀` so that `ψ u = 1` and `ψ x ≤ 0` for all `x ∈ Q`.
  let d : ℝ := ψ₀ u - c₀
  have hd_pos : 0 < d := sub_pos.mpr hψ_gt
  let ψ : E →L[ℝ] ℝ := d⁻¹ • ψ₀
  let shift : ℝ := d⁻¹ * c₀
  have hψu : ψ u - shift = 1 := by
    change d⁻¹ * ψ₀ u - d⁻¹ * c₀ = 1
    dsimp [d]
    field_simp [hd_pos.ne']
  have hψQ : ∀ v ∈ V.erase u, ψ v - shift < 0 := fun v hv => by
    have hvQ : v ∈ Q := subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hlt := hψ_lt v hvQ
    change d⁻¹ * ψ₀ v - d⁻¹ * c₀ < 0
    rw [← mul_sub]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos) (sub_neg.mpr hlt)
  let f : E → ℝ := fun x => ψ x - shift
  have hf_aff : ∀ (a b : ℝ) (x y : E), a + b = 1 → f (a • x + b • y) = a * f x + b * f y := by
    intro a b x y hab
    simp only [f, map_add, map_smul, smul_eq_mul]
    calc a * ψ x + b * ψ y - shift
        = a * ψ x + b * ψ y - (a + b) * shift := by rw [hab, one_mul]
      _ = a * (ψ x - shift) + b * (ψ y - shift) := by ring
  have hf_sum : ∀ (s : Finset E) (w : E → ℝ), ∑ v ∈ s, w v = 1 →
      f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * f v := by
    intro s w hw1
    simp only [f, map_sum, map_smul, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  -- Define `t_v` and `p_v = (1 - t_v) • u + t_v • v` on the slice `K = P ∩ {x | f x = 1/2}`.
  let t : E → ℝ := fun v => (1 / 2 : ℝ) / (1 - f v)
  let p : E → E := fun v => (1 - t v) • u + t v • v
  have ht_pos : ∀ v ∈ V.erase u, 0 < t v := fun v hv =>
    div_pos (by norm_num) (by linarith [hψQ v hv])
  have ht_lt : ∀ v ∈ V.erase u, t v < 1 := fun v hv =>
    (div_lt_one (by linarith [hψQ v hv])).mpr (by linarith [hψQ v hv])
  have hp_f : ∀ v ∈ V.erase u, f (p v) = 1 / 2 := fun v hv => by
    dsimp [p]
    rw [hf_aff _ _ _ _ (by ring)]
    have h1 : 1 - f v ≠ 0 := by linarith [hψQ v hv]
    have hfu : f u = 1 := hψu
    dsimp [t]
    rw [hfu]
    field_simp [h1]
    ring
  have hp_P : ∀ v ∈ V.erase u, p v ∈ P := fun v hv => by
    apply (convex_convexHull ℝ (V : Set E))
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hv))
    · exact sub_nonneg.mpr (ht_lt v hv).le
    · exact (ht_pos v hv).le
    · ring
  let K : Set E := convexHull ℝ (((V.erase u).image p : Finset E) : Set E)
  have hK_comp : IsCompact K := ((V.erase u).image p).finite_toSet.isCompact_convexHull ℝ
  have hK_ne : K.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hQ_ne
    exact ⟨p v₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hv₀))⟩
  obtain ⟨z, hz_ext⟩ := hK_comp.extremePoints_nonempty hK_ne
  have hz_mem : z ∈ ((V.erase u).image p : Finset E) := by
    have := extremePoints_convexHull_subset (𝕜 := ℝ) (A := (((V.erase u).image p : Finset E) : Set E))
      hz_ext
    exact Finset.mem_coe.mp this
  obtain ⟨w, hw_erase, rfl⟩ := Finset.mem_image.mp hz_mem
  refine ⟨w, hw_erase, ?_⟩
  -- Prove `IsExtreme ℝ P (segment ℝ u w)` directly.
  have hseg_sub : segment ℝ u w ⊆ P :=
    (convex_convexHull ℝ (V : Set E)).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hw_erase)))
  refine ⟨hseg_sub, fun x hxP y hyP z hz_seg hz_open => ?_⟩
  -- Helper: any `x' ∈ P` with `x' ∈ segment ℝ u w`? No, check `z ∈ segment ℝ u w`:
  rcases eq_or_ne z u with rfl | hzu
  · have hxy := (mem_extremePoints.mp (hV_ext hu)).2 x hxP y hyP hz_open
    rw [hxy.1]
    exact left_mem_segment ℝ z w
  rcases eq_or_ne z w with rfl | hzw
  · have hxy := (mem_extremePoints.mp (hV_ext (Finset.mem_of_mem_erase hw_erase))).2 x hxP y hyP hz_open
    rw [hxy.1]
    exact right_mem_segment ℝ u z
  -- So `z ∈ openSegment ℝ u w`. Write `x` and `y` in `convexHull ℝ V`.
  have hx_mem := hxP
  have hy_mem := hyP
  rw [Finset.mem_convexHull] at hx_mem hy_mem
  obtain ⟨cx, hcx0, hcx1, hcx_eq⟩ := hx_mem
  obtain ⟨cy, hcy0, hcy1, hcy_eq⟩ := hy_mem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hcx1] at hcx_eq
  rw [Finset.centerMass_eq_of_sum_1 _ _ hcy1] at hcy_eq
  simp only [id_eq] at hcx_eq hcy_eq
  obtain ⟨a, b, ha_pos, hb_pos, hab1, hab_eq⟩ := hz_open
  let cz : E → ℝ := fun v => a * cx v + b * cy v
  have hcz0 : ∀ v ∈ V, 0 ≤ cz v := fun v hv =>
    add_nonneg (mul_nonneg ha_pos.le (hcx0 v hv)) (mul_nonneg hb_pos.le (hcy0 v hv))
  have hcz1 : ∑ v ∈ V, cz v = 1 := by
    simp only [cz, Finset.sum_add_distrib, ← Finset.mul_sum, hcx1, hcy1, mul_one]; exact hab1
  have hcz_eq : ∑ v ∈ V, cz v • v = z := by
    calc ∑ v ∈ V, cz v • v
        = a • ∑ v ∈ V, cx v • v + b • ∑ v ∈ V, cy v • v := by
          simp only [cz, add_smul, smul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      _ = a • x + b • y := by rw [hcx_eq, hcy_eq]
      _ = z := hab_eq
  -- Since `z ∈ segment ℝ u w` and `z ≠ u`, `z ≠ w`, we have `f z < 1`, and `z` is a positive
  -- combination of `u` and `w`. Scaling along ray from `u` hits `p w ∈ K.extremePoints ℝ`.
  obtain ⟨az, bz, haz0, hbz0, habz1, habz_eq⟩ := hz_seg
  have haz_pos : 0 < az := by
    rcases eq_or_lt_of_le haz0 with rfl | h
    · exfalso; apply hzw
      rw [← habz_eq, zero_smul, zero_add]
      have : bz = 1 := by linarith
      rw [this, one_smul]
    · exact h
  have hbz_pos : 0 < bz := by
    rcases eq_or_lt_of_le hbz0 with rfl | h
    · exfalso; apply hzu
      rw [← habz_eq, zero_smul, add_zero]
      have : az = 1 := by linarith
      rw [this, one_smul]
    · exact h
  have hfz_lt : f z < 1 := by
    rw [← habz_eq, hf_aff _ _ _ _ habz1, show f u = 1 from hψu]
    have hfw_neg : f w < 0 := hψQ w hw_erase
    nlinarith
  let μ : ℝ := (1 / 2 : ℝ) / (1 - f z)
  have hμ_pos : 0 < μ := div_pos (by norm_num) (sub_pos.mpr hfz_lt)
  have hpw_eq : p w = (1 - μ) • u + μ • z := by
    have h1fz : 1 - f z = bz * (1 - f w) := by
      rw [← habz_eq, hf_aff _ _ _ _ habz1, show f u = 1 from hψu]
      linarith
    have hμ_bz : μ * bz = t w := by
      dsimp [μ, t]
      rw [h1fz]
      have h1fw : 1 - f w ≠ 0 := by linarith [hψQ w hw_erase]
      field_simp [hbz_pos.ne', h1fw]
    calc p w = (1 - t w) • u + t w • w := rfl
      _ = (1 - μ * bz) • u + (μ * bz) • w := by rw [hμ_bz]
      _ = (1 - μ + μ * az) • u + μ • (bz • w) := by
          rw [show 1 - μ * bz = 1 - μ + μ * az by nlinarith [habz1], smul_smul]
      _ = (1 - μ) • u + μ • (az • u + bz • w) := by
          module
      _ = (1 - μ) • u + μ • z := by rw [habz_eq]
  -- Express `p w` as a convex combination of `{p v | v ∈ V.erase u}` with weights `μ * cz v / t v`.
  let coeff : E → ℝ := fun v => μ * cz v / t v
  have hcoeff0 : ∀ v ∈ V.erase u, 0 ≤ coeff v := fun v hv =>
    div_nonneg (mul_nonneg hμ_pos.le (hcz0 v (Finset.mem_of_mem_erase hv))) (ht_pos v hv).le
  have hcoeff1 : ∑ v ∈ V.erase u, coeff v = 1 := by
    have h1fz : 1 - f z = ∑ v ∈ V.erase u, cz v * (1 - f v) := by
      have hf_z : f z = ∑ v ∈ V, cz v * f v := hcz_eq ▸ hf_sum V cz hcz1
      rw [hf_z, ← Finset.add_sum_erase _ _ hu, show f u = 1 from hψu, mul_one]
      have hcz_u : 1 - cz u = ∑ v ∈ V.erase u, cz v := by
        have := hcz1; rw [← Finset.add_sum_erase _ _ hu] at this; linarith
      calc 1 - (cz u + ∑ v ∈ V.erase u, cz v * f v)
          = (1 - cz u) - ∑ v ∈ V.erase u, cz v * f v := by ring
        _ = ∑ v ∈ V.erase u, cz v - ∑ v ∈ V.erase u, cz v * f v := by rw [hcz_u]
        _ = ∑ v ∈ V.erase u, cz v * (1 - f v) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
    calc ∑ v ∈ V.erase u, coeff v
        = ∑ v ∈ V.erase u, (2 * μ) * (cz v * (1 - f v)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          dsimp [coeff, t]
          have h1fv : 1 - f v ≠ 0 := by linarith [hψQ v hv]
          field_simp [h1fv]
      _ = (2 * μ) * ∑ v ∈ V.erase u, cz v * (1 - f v) := (Finset.mul_sum _ _ _).symm
      _ = (2 * μ) * (1 - f z) := by rw [h1fz]
      _ = 1 := by
          dsimp [μ]
          have h1z : 1 - f z ≠ 0 := (sub_pos.mpr hfz_lt).ne'
          field_simp [h1z]
  have hpw_comb : ∑ v ∈ V.erase u, coeff v • p v = p w := by
    have hsum_t : ∑ v ∈ V.erase u, coeff v * (1 - t v) = 1 - μ + μ * cz u := by
      have h1 : ∑ v ∈ V.erase u, coeff v * t v = μ * ∑ v ∈ V.erase u, cz v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        dsimp [coeff]
        rw [div_mul_cancel₀ _ (ht_pos v hv).ne']
      have hcz_u : ∑ v ∈ V.erase u, cz v = 1 - cz u := by
        have := hcz1; rw [← Finset.add_sum_erase _ _ hu] at this; linarith
      calc ∑ v ∈ V.erase u, coeff v * (1 - t v)
          = ∑ v ∈ V.erase u, coeff v - ∑ v ∈ V.erase u, coeff v * t v := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        _ = 1 - μ * (1 - cz u) := by rw [hcoeff1, h1, hcz_u]
        _ = 1 - μ + μ * cz u := by ring
    calc ∑ v ∈ V.erase u, coeff v • p v
        = ∑ v ∈ V.erase u, (coeff v * (1 - t v)) • u + ∑ v ∈ V.erase u, (coeff v * t v) • v := by
          simp only [p, smul_add, smul_smul, Finset.sum_add_distrib]
      _ = (∑ v ∈ V.erase u, coeff v * (1 - t v)) • u + ∑ v ∈ V.erase u, (μ * cz v) • v := by
          rw [← Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun v hv => ?_
          dsimp [coeff]; rw [div_mul_cancel₀ _ (ht_pos v hv).ne']
      _ = (1 - μ + μ * cz u) • u + μ • ∑ v ∈ V.erase u, cz v • v := by
          rw [hsum_t, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => by rw [smul_smul]
      _ = (1 - μ) • u + μ • (cz u • u + ∑ v ∈ V.erase u, cz v • v) := by
          rw [add_smul, smul_add, smul_smul]; abel
      _ = (1 - μ) • u + μ • z := by
          rw [Finset.add_sum_erase V (fun v => cz v • v) hu, hcz_eq]
      _ = p w := hpw_eq.symm
  -- Since `p w ∈ K.extremePoints ℝ`, any `v ∈ V.erase u` with `cz v > 0` must have `p v = p w`.
  have hpv_eq_pw : ∀ v ∈ V.erase u, 0 < cz v → p v = p w := by
    intro v hv hczv
    have hc_pos : 0 < coeff v :=
      div_pos (mul_pos hμ_pos hczv) (ht_pos v hv)
    rcases eq_or_lt_of_le (show coeff v ≤ 1 from
        hcoeff1 ▸ Finset.single_le_sum (fun x hx => hcoeff0 x hx) hv) with hc1 | hc_lt
    · have hrest : ∀ y ∈ (V.erase u).erase v, coeff y = 0 := fun y hy => by
        have hsum : coeff v + ∑ x ∈ (V.erase u).erase v, coeff x = 1 := by
          rw [Finset.add_sum_erase _ _ hv]; exact hcoeff1
        have h0 : ∑ x ∈ (V.erase u).erase v, coeff x = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
          hcoeff0 x (Finset.mem_of_mem_erase hx)).mp h0 y hy
      rw [← hpw_comb, ← Finset.add_sum_erase _ _ hv,
        Finset.sum_eq_zero fun x hx => by rw [hrest x hx, zero_smul], add_zero, hc1, one_smul]
    · let s' : ℝ := 1 - coeff v
      have hs'_pos : 0 < s' := sub_pos.mpr hc_lt
      let w' : E → ℝ := fun y => if y = v then 0 else coeff y / s'
      let r' : E := ((V.erase u).erase v).centerMass w' p
      have hr'_K : r' ∈ K := by
        apply Finset.centerMass_mem_convexHull
        · intro y hy
          by_cases hyv : y = v
          · simp [w', hyv]
          · simp [w', hyv, div_nonneg (hcoeff0 y (Finset.mem_of_mem_erase hy)) hs'_pos.le]
        · have hsum : ∑ y ∈ (V.erase u).erase v, coeff y = s' := by
            have := hcoeff1; rw [← Finset.add_sum_erase _ _ hv] at this; linarith
          have hsum1 : ∑ y ∈ (V.erase u).erase v, w' y = 1 := by
            calc ∑ y ∈ (V.erase u).erase v, w' y
                = ∑ y ∈ (V.erase u).erase v, coeff y * s'⁻¹ := Finset.sum_congr rfl fun y hy => by
                  simp [w', (Finset.mem_erase.mp hy).1, div_eq_mul_inv]
              _ = (∑ y ∈ (V.erase u).erase v, coeff y) * s'⁻¹ := (Finset.sum_mul _ _ _).symm
              _ = s' * s'⁻¹ := by rw [hsum]
              _ = 1 := mul_inv_cancel₀ hs'_pos.ne'
          rw [hsum1]; exact zero_lt_one
        · intro y hy
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_of_mem_erase hy))
      have hpv_K : p v ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hv))
      have hr'_eq : s' • r' = ∑ y ∈ (V.erase u).erase v, coeff y • p y := by
        have hsum1 : ∑ y ∈ (V.erase u).erase v, w' y = 1 := by
          have hsum : ∑ y ∈ (V.erase u).erase v, coeff y = s' := by
            have := hcoeff1; rw [← Finset.add_sum_erase _ _ hv] at this; linarith
          calc ∑ y ∈ (V.erase u).erase v, w' y
              = ∑ y ∈ (V.erase u).erase v, coeff y * s'⁻¹ := Finset.sum_congr rfl fun y hy => by
                simp [w', (Finset.mem_erase.mp hy).1, div_eq_mul_inv]
            _ = (∑ y ∈ (V.erase u).erase v, coeff y) * s'⁻¹ := (Finset.sum_mul _ _ _).symm
            _ = s' * s'⁻¹ := by rw [hsum]
            _ = 1 := mul_inv_cancel₀ hs'_pos.ne'
        dsimp [r']
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        dsimp [w']
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hy).1), smul_smul,
          mul_div_cancel₀ _ hs'_pos.ne']
      have hpw_open : p w ∈ openSegment ℝ (p v) r' := by
        refine ⟨coeff v, s', hc_pos, hs'_pos, by ring, ?_⟩
        rw [hr'_eq, ← hpw_comb, ← Finset.add_sum_erase _ _ hv]
      exact ((mem_extremePoints.mp hz_ext).2 (p v) hpv_K r' hr'_K hpw_open).1
  -- If `p v = p w` for extreme points `v, w ∈ V.erase u`, then `v = w`.
  have hv_eq_w : ∀ v ∈ V.erase u, 0 < cz v → v = w := fun v hv hczv => by
    have hpeq := hpv_eq_pw v hv hczv
    by_contra hvw
    rcases lt_trichotomy (t v) (t w) with hlt | heq | hlt
    · -- `t v < t w`: `w ∈ openSegment ℝ u v`
      let α : ℝ := t v / t w
      have hα_pos : 0 < α := div_pos (ht_pos v hv) (ht_pos w hw_erase)
      have hα_lt : α < 1 := (div_lt_one (ht_pos w hw_erase)).mpr hlt
      have hw_open : w ∈ openSegment ℝ u v := by
        refine ⟨1 - α, α, sub_pos.mpr hα_lt, hα_pos, by ring, ?_⟩
        have hp_sub : t v • (v - u) = t w • (w - u) := by
          calc t v • (v - u) = (1 - t v) • u + t v • v - u := by module
            _ = (1 - t w) • u + t w • w - u := by rw [show (1 - t v) • u + t v • v = p v from rfl, hpeq]
            _ = t w • (w - u) := by module
        have hw_eq : w - u = α • (v - u) := by
          dsimp [α]
          rw [div_eq_inv_mul, mul_smul, hp_sub, inv_smul_smul₀ (ht_pos w hw_erase).ne']
        calc (1 - α) • u + α • v = u + α • (v - u) := by module
          _ = u + (w - u) := by rw [hw_eq]
          _ = w := by module
      have hv_P : v ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hv))
      have hu_P : u ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
      exact hvw ((mem_extremePoints.mp (hV_ext (Finset.mem_of_mem_erase hw_erase))).2 u hu_P v hv_P hw_open).2
    · -- `t v = t w` implies `v = w`
      have h1 : t w • v = t w • w :=
        add_left_cancel (a := (1 - t w) • u) (by dsimp [p] at hpeq; rw [heq] at hpeq; exact hpeq)
      exact hvw (smul_right_injective E (ht_pos w hw_erase).ne' h1)
    · -- `t w < t v`: `v ∈ openSegment ℝ u w`
      let α : ℝ := t w / t v
      have hα_pos : 0 < α := div_pos (ht_pos w hw_erase) (ht_pos v hv)
      have hα_lt : α < 1 := (div_lt_one (ht_pos v hv)).mpr hlt
      have hv_open : v ∈ openSegment ℝ u w := by
        refine ⟨1 - α, α, sub_pos.mpr hα_lt, hα_pos, by ring, ?_⟩
        have hp_sub : t w • (w - u) = t v • (v - u) := by
          calc t w • (w - u) = (1 - t w) • u + t w • w - u := by module
            _ = (1 - t v) • u + t v • v - u := by rw [show (1 - t w) • u + t w • w = p w from rfl, ← hpeq]
            _ = t v • (v - u) := by module
        have hv_eq : v - u = α • (w - u) := by
          dsimp [α]
          rw [div_eq_inv_mul, mul_smul, hp_sub, inv_smul_smul₀ (ht_pos v hv).ne']
        calc (1 - α) • u + α • w = u + α • (w - u) := by module
          _ = u + (v - u) := by rw [hv_eq]
          _ = v := by module
      have hw_P : w ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hw_erase))
      have hu_P : u ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
      exact hvw ((mem_extremePoints.mp (hV_ext (Finset.mem_of_mem_erase hv))).2 u hu_P w hw_P hv_open).2.symm
  -- Therefore `cx v = 0` and `cy v = 0` for all `v ∈ V` with `v ≠ u ∧ v ≠ w`, so `x, y ∈ segment ℝ u w`.
  have hcx_zero : ∀ v ∈ V, v ≠ u → v ≠ w → cx v = 0 := fun v hv hvu hvw => by
    by_contra hne
    have hpos : 0 < cx v := lt_of_le_of_ne (hcx0 v hv) (Ne.symm hne)
    have hcz_pos : 0 < cz v := add_pos_of_pos_of_nonneg (mul_pos ha_pos hpos)
      (mul_nonneg hb_pos.le (hcy0 v hv))
    exact hvw (hv_eq_w v (Finset.mem_erase.mpr ⟨hvu, hv⟩) hcz_pos)
  have hcy_zero : ∀ v ∈ V, v ≠ u → v ≠ w → cy v = 0 := fun v hv hvu hvw => by
    by_contra hne
    have hpos : 0 < cy v := lt_of_le_of_ne (hcy0 v hv) (Ne.symm hne)
    have hcz_pos : 0 < cz v := add_pos_of_nonneg_of_pos (mul_nonneg ha_pos.le (hcx0 v hv))
      (mul_pos hb_pos hpos)
    exact hvw (hv_eq_w v (Finset.mem_erase.mpr ⟨hvu, hv⟩) hcz_pos)
  have hw_ne_u : w ≠ u := (Finset.mem_erase.mp hw_erase).1
  have mem_seg_of : ∀ (c : E → ℝ) (hc0 : ∀ v ∈ V, 0 ≤ c v) (hc1 : ∑ v ∈ V, c v = 1)
      (hcz : ∀ v ∈ V, v ≠ u → v ≠ w → c v = 0),
      (∑ v ∈ V, c v • v) ∈ segment ℝ u w := fun c hc0 hc1 hcz => by
    have hsum_uw : c u + c w = 1 := by
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hw_ne_u, Finset.mem_of_mem_erase hw_erase⟩)] at hc1
      rw [Finset.sum_eq_zero fun v hv => by
        have hv' := Finset.mem_erase.mp hv
        have hv'' := Finset.mem_erase.mp hv'.2
        rw [hcz v hv''.2 hv''.1 hv'.1]] at hc1
      linarith
    refine ⟨c u, c w, hc0 u hu, hc0 w (Finset.mem_of_mem_erase hw_erase), hsum_uw, ?_⟩
    rw [← Finset.add_sum_erase _ _ hu,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hw_ne_u, Finset.mem_of_mem_erase hw_erase⟩)]
    rw [Finset.sum_eq_zero fun v hv => by
      have hv' := Finset.mem_erase.mp hv
      have hv'' := Finset.mem_erase.mp hv'.2
      rw [hcz v hv''.2 hv''.1 hv'.1, zero_smul], add_zero]
  exact by rw [← hcx_eq]; exact mem_seg_of cx hcx0 hcx1 hcx_zero

/-- Simplex monotonicity lemma: if `u ∈ V` is not a maximizer of a continuous linear functional
`φ` on `V`, then `u` has an edge neighbor `w ∈ V` in `oneSkeleton V` with `φ u < φ w`. -/
private lemma exists_extreme_edge_of_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (n : ℕ) (V : Finset E), V.card ≤ n →
      (V : Set E) ⊆ (convexHull ℝ (V : Set E)).extremePoints ℝ →
      ∀ (u : E), u ∈ V → ∀ (φ : E →L[ℝ] ℝ), (∃ v ∈ V, φ u < φ v) →
        ∃ w ∈ V, w ≠ u ∧ IsExtreme ℝ (convexHull ℝ (V : Set E)) (segment ℝ u w) ∧ φ u < φ w := by
  intro n
  induction n with
  | zero =>
    intro V hcard _ u hu
    have : 0 < V.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  | succ n ih =>
    intro V hcard hV_ext u hu φ ⟨v₀, hv₀, hφ_lt⟩
    have hv₀_ne : v₀ ≠ u := fun h => by rw [h] at hφ_lt; exact lt_irrefl _ hφ_lt
    have hQ_ne : (V.erase u).Nonempty := ⟨v₀, Finset.mem_erase.mpr ⟨hv₀_ne, hv₀⟩⟩
    let Q : Set E := convexHull ℝ ((V.erase u : Finset E) : Set E)
    have hu_not_Q : u ∉ Q := not_mem_convexHull_erase_of_mem_extremePoints V hu (hV_ext hu)
    obtain ⟨ψ, c, hψ_lt, hψ_gt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
        ((V.erase u).finite_toSet.isClosed_convexHull ℝ) hu_not_Q
    have hψ_diff_pos : ∀ v ∈ V.erase u, 0 < ψ u - ψ v := fun v hv => by
      have hvQ : v ∈ Q := subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
      linarith [hψ_lt v hvQ]
    let R : E → ℝ := fun v => (φ v - φ u) / (ψ u - ψ v)
    obtain ⟨v₁, hv₁, hv₁_max⟩ := Finset.exists_max_image (V.erase u) R hQ_ne
    let lam : ℝ := R v₁
    have hlam_pos : 0 < lam := by
      have hv₀_erase : v₀ ∈ V.erase u := Finset.mem_erase.mpr ⟨hv₀_ne, hv₀⟩
      have hR0 : 0 < R v₀ := div_pos (sub_pos.mpr hφ_lt) (hψ_diff_pos v₀ hv₀_erase)
      exact lt_of_lt_of_le hR0 (hv₁_max v₀ hv₀_erase)
    let χ : E →L[ℝ] ℝ := φ + lam • ψ
    have hχ_le : ∀ v ∈ V, χ v ≤ χ u := fun v hv => by
      rcases eq_or_ne v u with rfl | hvu
      · exact le_rfl
      · have hv_er : v ∈ V.erase u := Finset.mem_erase.mpr ⟨hvu, hv⟩
        have hR_le : R v ≤ lam := hv₁_max v hv_er
        have hpos := hψ_diff_pos v hv_er
        have hmul : φ v - φ u ≤ lam * (ψ u - ψ v) := (div_le_iff₀ hpos).mp hR_le
        rw [show χ v = φ v + lam * ψ v from rfl, show χ u = φ u + lam * ψ u from rfl]
        linarith
    have hχ_v1 : χ v₁ = χ u := by
      have hpos := hψ_diff_pos v₁ hv₁
      have hmul : φ v₁ - φ u = lam * (ψ u - ψ v₁) := by
        dsimp [lam, R]; rw [div_mul_cancel₀ _ hpos.ne']
      change φ v₁ + lam * ψ v₁ = φ u + lam * ψ u
      linarith
    let VF : Finset E := V.filter (fun v => χ v = χ u)
    by_cases hVF_eq : VF = V
    · -- `χ` is constant on `V`, so `φ u < φ v` for every `v ∈ V.erase u`.
      have hcard2 : 2 ≤ V.card := by
        rw [← Finset.card_erase_add_one hu]
        have := Finset.card_pos.mpr hQ_ne
        omega
      obtain ⟨w, hw_er, hw_ext⟩ := exists_extreme_edge_of_mem_extremePoints V hV_ext hu hcard2
      have hw_VF : w ∈ VF := hVF_eq ▸ Finset.mem_of_mem_erase hw_er
      have hχ_w : χ w = χ u := (Finset.mem_filter.mp hw_VF).2
      have hφ_w : φ u < φ w := by
        have hpos := hψ_diff_pos w hw_er
        change φ w + lam * ψ w = φ u + lam * ψ u at hχ_w
        nlinarith
      exact ⟨w, Finset.mem_of_mem_erase hw_er, (Finset.mem_erase.mp hw_er).1, hw_ext, hφ_w⟩
    · -- `VF` is a proper subset of `V`, so `VF.card ≤ n`.
      have hVF_sub : VF ⊆ V := Finset.filter_subset _ V
      have hVF_lt : VF.card < V.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVF_sub, hVF_eq⟩)
      have hVF_card : VF.card ≤ n := by omega
      let F : Set E := {x ∈ convexHull ℝ (V : Set E) | χ x = χ u}
      have hF_ext : IsExtreme ℝ (convexHull ℝ (V : Set E)) F := by
        refine ⟨fun _ hx => hx.1, fun x hxP y hyP z hzF hz_open => ?_⟩
        have hχ_P : ∀ p ∈ convexHull ℝ (V : Set E), χ p ≤ χ u := fun p hp => by
          rw [Finset.mem_convexHull] at hp
          obtain ⟨w, hw0, hw1, rfl⟩ := hp
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
          calc ∑ v ∈ V, χ (w v • v)
              = ∑ v ∈ V, w v * χ v := Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
            _ ≤ ∑ v ∈ V, w v * χ u := Finset.sum_le_sum fun v hv =>
                mul_le_mul_of_nonneg_left (hχ_le v hv) (hw0 v hv)
            _ = χ u := by rw [← Finset.sum_mul, hw1, one_mul]
        obtain ⟨a, b, ha, hb, hab1, hab_eq⟩ := hz_open
        have hzx : χ z = a * χ x + b * χ y := by
          rw [← hab_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hax : χ x ≤ χ u := hχ_P x hxP
        have hay : χ y ≤ χ u := hχ_P y hyP
        have hax' : a * χ x ≤ a * χ u := mul_le_mul_of_nonneg_left hax ha.le
        have hay' : b * χ y ≤ b * χ u := mul_le_mul_of_nonneg_left hay hb.le
        have hsum_eq : a * χ x + b * χ y = a * χ u + b * χ u := by
          rw [← hzx, hzF.2, ← add_mul, hab1, one_mul]
        have hax_eq : a * χ x = a * χ u := by linarith
        have hay_eq : b * χ y = b * χ u := by linarith
        have hcx : χ x = χ u := mul_left_cancel₀ ha.ne' hax_eq
        exact Set.mem_sep hxP hcx
      have hF_eq : F = convexHull ℝ (VF : Set E) := by
        apply Set.Subset.antisymm
        · intro x ⟨hxP, hxχ⟩
          rw [Finset.mem_convexHull] at hxP
          obtain ⟨w, hw0, hw1, rfl⟩ := hxP
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hxχ ⊢
          have hw_zero : ∀ v ∈ V, v ∉ VF → w v = 0 := fun v hv hvF => by
            by_contra hne
            have hwv_pos : 0 < w v := lt_of_le_of_ne (hw0 v hv) (Ne.symm hne)
            have hχ_lt : χ v < χ u := lt_of_le_of_ne (hχ_le v hv)
              (fun h => hvF (Finset.mem_filter.mpr ⟨hv, h⟩))
            have hsum_lt : ∑ y ∈ V, w y * χ y < χ u := by
              calc ∑ y ∈ V, w y * χ y
                  = w v * χ v + ∑ y ∈ V.erase v, w y * χ y := (Finset.add_sum_erase _ _ hv).symm
                _ < w v * χ u + ∑ y ∈ V.erase v, w y * χ u :=
                    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hχ_lt hwv_pos)
                      (Finset.sum_le_sum fun y hy =>
                        mul_le_mul_of_nonneg_left (hχ_le y (Finset.mem_of_mem_erase hy))
                          (hw0 y (Finset.mem_of_mem_erase hy)))
                _ = (w v + ∑ y ∈ V.erase v, w y) * χ u := by rw [← Finset.sum_mul, add_mul]
                _ = χ u := by rw [Finset.add_sum_erase _ _ hv, hw1, one_mul]
            simp only [id_eq, map_sum] at hxχ
            have hsum_eq : ∑ y ∈ V, w y * χ y = χ u := by
              rw [← hxχ]; exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
            linarith
          have hw1' : ∑ v ∈ VF, w v = 1 := by
            rw [← hw1]
            exact Finset.sum_subset hVF_sub fun v hv hvF => hw_zero v hv hvF
          refine Finset.mem_convexHull.mpr ⟨w, fun v hv => hw0 v (hVF_sub hv), hw1', ?_⟩
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1']
          exact Finset.sum_subset hVF_sub fun v hv hvF => by
            simp [hw_zero v hv hvF]
        · apply convexHull_min
          · intro v hv
            obtain ⟨hvV, hvχ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
            exact ⟨subset_convexHull ℝ (V : Set E) (Finset.mem_coe.mpr hvV), hvχ⟩
          · intro x hx y hy a b ha hb hab
            refine ⟨(convex_convexHull ℝ _) hx.1 hy.1 ha hb hab, ?_⟩
            simp only [map_add, map_smul, smul_eq_mul] at hx hy ⊢
            rw [hx.2, hy.2, ← add_mul, hab, one_mul]
      have hVF_ext : (VF : Set E) ⊆ (convexHull ℝ (VF : Set E)).extremePoints ℝ := by
        intro v hv
        rw [← hF_eq]
        have hvP : v ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ :=
          hV_ext (hVF_sub (Finset.mem_coe.mp hv))
        have hvF : v ∈ F := hF_eq ▸ subset_convexHull ℝ _ hv
        exact inter_extremePoints_subset_extremePoints_of_subset hF_ext.1 ⟨hvF, hvP⟩
      have hu_VF : u ∈ VF := Finset.mem_filter.mpr ⟨hu, rfl⟩
      have hv1_VF : v₁ ∈ VF := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv₁, hχ_v1⟩
      have hφ_v1 : φ u < φ v₁ := by
        have hpos := hψ_diff_pos v₁ hv₁
        change φ v₁ + lam * ψ v₁ = φ u + lam * ψ u at hχ_v1
        nlinarith
      obtain ⟨w, hw_VF, hw_ne, hw_ext, hφ_w⟩ :=
        ih VF hVF_card hVF_ext u hu_VF φ ⟨v₁, hv1_VF, hφ_v1⟩
      rw [← hF_eq] at hw_ext
      exact ⟨w, hVF_sub hw_VF, hw_ne, hF_ext.trans hw_ext, hφ_w⟩

/-- Helper: `F = {x ∈ convexHull ℝ V | φ x = M}` is an extreme face of `convexHull ℝ V`
equal to `convexHull ℝ (V.filter (fun v => φ v = M))`, when `∀ v ∈ V, φ v ≤ M`. -/
private lemma max_face_isExtreme_and_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Finset E) (φ : E →L[ℝ] ℝ) (M : ℝ) (hM : ∀ v ∈ V, φ v ≤ M) :
    let F : Set E := {x ∈ convexHull ℝ (V : Set E) | φ x = M}
    let VF : Finset E := V.filter (fun v => φ v = M)
    IsExtreme ℝ (convexHull ℝ (V : Set E)) F ∧ F = convexHull ℝ (VF : Set E) := by
  classical
  intro F VF
  have hVF_sub : VF ⊆ V := Finset.filter_subset _ V
  have hφ_P : ∀ p ∈ convexHull ℝ (V : Set E), φ p ≤ M := fun p hp => by
    rw [Finset.mem_convexHull] at hp
    obtain ⟨w, hw0, hw1, rfl⟩ := hp
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
    calc ∑ v ∈ V, φ (w v • v)
        = ∑ v ∈ V, w v * φ v := Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ v ∈ V, w v * M := Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (hM v hv) (hw0 v hv)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨⟨fun _ hx => hx.1, fun x hxP y hyP z hzF hz_open => ?_⟩, ?_⟩
  · obtain ⟨a, b, ha, hb, hab1, hab_eq⟩ := hz_open
    have hzx : φ z = a * φ x + b * φ y := by
      rw [← hab_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hax := hφ_P x hxP
    have hay := hφ_P y hyP
    have hax' : a * φ x ≤ a * M := mul_le_mul_of_nonneg_left hax ha.le
    have hay' : b * φ y ≤ b * M := mul_le_mul_of_nonneg_left hay hb.le
    have hsum_eq : a * φ x + b * φ y = a * M + b * M := by
      rw [← hzx, hzF.2, ← add_mul, hab1, one_mul]
    have hax_eq : a * φ x = a * M := by linarith
    have hay_eq : b * φ y = b * M := by linarith
    have hcx : φ x = M := mul_left_cancel₀ ha.ne' hax_eq
    exact Set.mem_sep hxP hcx
  · apply Set.Subset.antisymm
    · intro x ⟨hxP, hxφ⟩
      rw [Finset.mem_convexHull] at hxP
      obtain ⟨w, hw0, hw1, rfl⟩ := hxP
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hxφ ⊢
      have hw_zero : ∀ v ∈ V, v ∉ VF → w v = 0 := fun v hv hvF => by
        by_contra hne
        have hwv_pos : 0 < w v := lt_of_le_of_ne (hw0 v hv) (Ne.symm hne)
        have hφ_lt : φ v < M := lt_of_le_of_ne (hM v hv)
          (fun h => hvF (Finset.mem_filter.mpr ⟨hv, h⟩))
        have hsum_lt : ∑ y ∈ V, w y * φ y < M := by
          calc ∑ y ∈ V, w y * φ y
              = w v * φ v + ∑ y ∈ V.erase v, w y * φ y := (Finset.add_sum_erase _ _ hv).symm
            _ < w v * M + ∑ y ∈ V.erase v, w y * M :=
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hφ_lt hwv_pos)
                  (Finset.sum_le_sum fun y hy =>
                    mul_le_mul_of_nonneg_left (hM y (Finset.mem_of_mem_erase hy))
                      (hw0 y (Finset.mem_of_mem_erase hy)))
            _ = (w v + ∑ y ∈ V.erase v, w y) * M := by rw [← Finset.sum_mul, add_mul]
            _ = M := by rw [Finset.add_sum_erase _ _ hv, hw1, one_mul]
        simp only [id_eq, map_sum] at hxφ
        have hsum_eq : ∑ y ∈ V, w y * φ y = M := by
          rw [← hxφ]; exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
        linarith
      have hw1' : ∑ v ∈ VF, w v = 1 := by
        rw [← hw1]
        exact Finset.sum_subset hVF_sub fun v hv hvF => hw_zero v hv hvF
      refine Finset.mem_convexHull.mpr ⟨w, fun v hv => hw0 v (hVF_sub hv), hw1', ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1']
      exact Finset.sum_subset hVF_sub fun v hv hvF => by simp [hw_zero v hv hvF]
    · apply convexHull_min
      · intro v hv
        obtain ⟨hvV, hvφ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        exact ⟨subset_convexHull ℝ (V : Set E) (Finset.mem_coe.mpr hvV), hvφ⟩
      · intro x hx y hy a b ha hb hab
        refine ⟨(convex_convexHull ℝ _) hx.1 hy.1 ha hb hab, ?_⟩
        simp only [map_add, map_smul, smul_eq_mul] at hx hy ⊢
        rw [hx.2, hy.2, ← add_mul, hab, one_mul]

/-- Along any continuous linear functional `φ`, every vertex `u ∈ V \ S` with `φ u ≥ c`
(where `φ s = c` for all `s ∈ S`) can reach a `φ`-maximizer in `V` inside
`(oneSkeleton V).induce {v : V | v ∉ S}`, provided `c < M` and `M` is attained on `V`. -/
private lemma reachable_max_face_of_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Finset E) (hV_ext : (V : Set E) ⊆ (convexHull ℝ (V : Set E)).extremePoints ℝ)
    (S : Finset V) (φ : E →L[ℝ] ℝ) (c M : ℝ) (_hcM : c < M)
    (hS : ∀ s ∈ S, φ (s : E) = c)
    (hM : ∀ v ∈ V, φ v ≤ M) (hex_M : ∃ v ∈ V, φ v = M) :
    ∀ (u : V) (huS : u ∉ S), c ≤ φ (u : E) →
      ∃ (m : V) (hmS : m ∉ S), φ (m : E) = M ∧
        ((oneSkeleton V).induce {v : V | v ∉ S}).Reachable ⟨u, huS⟩ ⟨m, hmS⟩ := by
  classical
  suffices h : ∀ (k : ℕ) (u : V) (huS : u ∉ S),
      (V.filter (fun v => φ (u : E) < φ v)).card ≤ k → c ≤ φ (u : E) →
      ∃ (m : V) (hmS : m ∉ S), φ (m : E) = M ∧
        ((oneSkeleton V).induce {v : V | v ∉ S}).Reachable ⟨u, huS⟩ ⟨m, hmS⟩ by
    intro u huS hcu
    exact h V.card u huS (Finset.card_le_card (Finset.filter_subset _ _)) hcu
  intro k
  induction k with
  | zero =>
    intro u huS hk hcu
    have hno : ∀ v ∈ V, φ v ≤ φ (u : E) := fun v hv => by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (V.filter (fun x => φ (u : E) < φ x)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hlt⟩⟩
      omega
    obtain ⟨vM, hvM, hφvM⟩ := hex_M
    have hφu : φ (u : E) = M := le_antisymm (hM u.1 u.2) (hφvM ▸ hno vM hvM)
    exact ⟨u, huS, hφu, SimpleGraph.Reachable.refl _⟩
  | succ k ih =>
    intro u huS hk hcu
    by_cases hmax : ∃ v ∈ V, φ (u : E) < φ v
    · obtain ⟨w, hwV, hw_ne, hw_ext, hφ_w⟩ :=
        exists_extreme_edge_of_lt V.card V le_rfl hV_ext u.1 u.2 φ hmax
      let w' : V := ⟨w, hwV⟩
      have hwS : w' ∉ S := fun hwS => by
        have := hS w' hwS
        linarith
      have hsub : V.filter (fun v => φ w < φ v) ⊂ V.filter (fun v => φ (u : E) < φ v) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w, Finset.mem_filter.mpr ⟨hwV, hφ_w⟩,
            fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro x hx
          obtain ⟨hxV, hx_lt⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxV, lt_trans hφ_w hx_lt⟩
      have hk' : (V.filter (fun v => φ w < φ v)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨m, hmS, hmM, hreach⟩ := ih w' hwS hk' (le_trans hcu hφ_w.le)
      have hadj : ((oneSkeleton V).induce {v : V | v ∉ S}).Adj ⟨u, huS⟩ ⟨w', hwS⟩ :=
        ⟨fun h => hw_ne (congrArg Subtype.val h).symm, hw_ext⟩
      exact ⟨m, hmS, hmM, hadj.reachable.trans hreach⟩
    · push Not at hmax
      obtain ⟨vM, hvM, hφvM⟩ := hex_M
      have hφu : φ (u : E) = M := le_antisymm (hM u.1 u.2) (hφvM ▸ hmax vM hvM)
      exact ⟨u, huS, hφu, SimpleGraph.Reachable.refl _⟩

/-- Every pair of vertices in the `φ`-maximizing face `{v ∈ V | φ v = M}` (with `c < M`
and `φ = c` on `S`) is reachable in `(oneSkeleton V).induce {v | v ∉ S}`. -/
private lemma max_face_reachable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Finset E) (hV_ext : (V : Set E) ⊆ (convexHull ℝ (V : Set E)).extremePoints ℝ)
    (S : Finset V) (φ : E →L[ℝ] ℝ) (c M : ℝ) (_hcM : c < M)
    (hS : ∀ s ∈ S, φ (s : E) = c) (hM : ∀ v ∈ V, φ v ≤ M) :
    ∀ (a b : V) (haS : a ∉ S) (hbS : b ∉ S),
      φ (a : E) = M → φ (b : E) = M →
      ((oneSkeleton V).induce {v : V | v ∉ S}).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ := by
  classical
  intro a b haS hbS haM hbM
  rcases eq_or_ne a b with rfl | hab
  · exact SimpleGraph.Reachable.refl _
  let VF : Finset E := V.filter (fun v => φ v = M)
  have hVF_sub : VF ⊆ V := Finset.filter_subset _ V
  obtain ⟨hF_ext, hF_eq⟩ := max_face_isExtreme_and_eq V φ M hM
  have hVF_ext : (VF : Set E) ⊆ (convexHull ℝ (VF : Set E)).extremePoints ℝ := by
    intro v hv
    rw [← hF_eq]
    have hvP : v ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ :=
      hV_ext (hVF_sub (Finset.mem_coe.mp hv))
    have hvF : v ∈ {x ∈ convexHull ℝ (V : Set E) | φ x = M} :=
      ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (hVF_sub (Finset.mem_coe.mp hv))),
       (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2⟩
    exact inter_extremePoints_subset_extremePoints_of_subset hF_ext.1 ⟨hvF, hvP⟩
  have ha_VF : (a : E) ∈ VF := Finset.mem_filter.mpr ⟨a.2, haM⟩
  have hb_VF : (b : E) ∈ VF := Finset.mem_filter.mpr ⟨b.2, hbM⟩
  have hb_not_Q : (b : E) ∉ convexHull ℝ ((VF.erase (b : E) : Finset E) : Set E) :=
    not_mem_convexHull_erase_of_mem_extremePoints VF hb_VF (hVF_ext hb_VF)
  obtain ⟨η, cη, hη_lt, hη_gt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((VF.erase (b : E)).finite_toSet.isClosed_convexHull ℝ) hb_not_Q
  have hη_le : ∀ v ∈ VF, η v ≤ η (b : E) := fun v hv => by
    rcases eq_or_ne v (b : E) with rfl | hvb
    · exact le_rfl
    · have hvQ : v ∈ convexHull ℝ ((VF.erase (b : E) : Finset E) : Set E) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvb, hv⟩))
      linarith [hη_lt v hvQ]
  have hη_lt_all : ∀ v ∈ VF, v ≠ (b : E) → η v < η (b : E) := fun v hv hvb => by
    have hvQ : v ∈ convexHull ℝ ((VF.erase (b : E) : Finset E) : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvb, hv⟩))
    linarith [hη_lt v hvQ]
  have hη_ab : η (a : E) < η (b : E) :=
    hη_lt_all (a : E) ha_VF (fun h => hab (Subtype.ext h))
  -- Apply `reachable_max_face_of_ge` on `VF` with `S' = ∅` and `c' = η a - 1`.
  obtain ⟨m, _, hm_eq, hreach_VF⟩ :=
    reachable_max_face_of_ge VF hVF_ext (∅ : Finset VF) η (η (a : E) - 1) (η (b : E))
      (by linarith) (fun s hs => absurd hs (Finset.notMem_empty s)) hη_le ⟨b, hb_VF, rfl⟩
      ⟨a, ha_VF⟩ (Finset.notMem_empty _) (by linarith)
  have hm_eq_b : (m : E) = (b : E) := by
    by_contra hmb
    exact lt_irrefl _ (hm_eq ▸ hη_lt_all m.1 m.2 hmb)
  -- Lift the walk from `(oneSkeleton VF).induce ...` to `(oneSkeleton V).induce {v | v ∉ S}`.
  let liftV : {v : VF // v ∉ (∅ : Finset VF)} → {v : V // v ∉ S} := fun v =>
    ⟨⟨v.1.1, hVF_sub v.1.2⟩, fun hvS => by
      have h1 := hS ⟨v.1.1, hVF_sub v.1.2⟩ hvS
      have h2 := (Finset.mem_filter.mp v.1.2).2
      linarith⟩
  have hwalk : ∀ (x y : {v : VF // v ∉ (∅ : Finset VF)}),
      ((oneSkeleton VF).induce {v : VF | v ∉ (∅ : Finset VF)}).Reachable x y →
      ((oneSkeleton V).induce {v : V | v ∉ S}).Reachable (liftV x) (liftV y) := by
    intro x y hr
    rcases hr with ⟨wk⟩
    induction wk with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      apply SimpleGraph.Adj.reachable
      refine ⟨fun h => hadj.1 (Subtype.ext (congrArg (Subtype.val : V → E) h)), ?_⟩
      have hadj2 : IsExtreme ℝ (convexHull ℝ (VF : Set E)) (segment ℝ _ _) := hadj.2
      rw [← hF_eq] at hadj2
      exact hF_ext.trans hadj2
  have h1 := hwalk ⟨⟨a, ha_VF⟩, Finset.notMem_empty _⟩ ⟨m, Finset.notMem_empty _⟩ hreach_VF
  have hlift_a : liftV ⟨⟨a, ha_VF⟩, Finset.notMem_empty _⟩ = ⟨a, haS⟩ := by
    ext; rfl
  have hlift_m : liftV ⟨m, Finset.notMem_empty _⟩ = ⟨b, hbS⟩ := by
    ext; exact hm_eq_b
  rw [hlift_a, hlift_m] at h1
  exact h1

end Helpers

public section

/-- **Balinski's Theorem**: Let `V` be the finite set of extreme points (vertices) of a
`d`-dimensional convex polytope `P = convexHull ℝ V` in a finite-dimensional real normed space `E`
with `1 ≤ d = Module.finrank ℝ E` and `affineSpan ℝ (V : Set E) = ⊤`.
Then removing any subset `S` of fewer than `d` vertices leaves a nonempty connected subgraph of
the 1-skeleton `oneSkeleton V`. -/
theorem balinski
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Finset E)
    (hV_ext : (V : Set E) ⊆ (convexHull ℝ (V : Set E)).extremePoints ℝ)
    (hV_span : affineSpan ℝ (V : Set E) = ⊤)
    (hd : 1 ≤ Module.finrank ℝ E)
    (S : Finset V) (hS : S.card < Module.finrank ℝ E) :
    ((oneSkeleton V).induce {v : V | v ∉ S}).Connected := by
  classical
  -- First show `V.card ≥ d + 1`, so `{v : V | v ∉ S}` is nonempty.
  have hV_card : Module.finrank ℝ E + 1 ≤ V.card := by
    by_contra hlt
    push Not at hlt
    have hV_ne : V.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h0
      have htop : vectorSpan ℝ (V : Set E) = ⊤ := by
        rw [← direction_affineSpan, hV_span, AffineSubspace.direction_top]
      rw [h0, Finset.coe_empty, vectorSpan_def, Set.vsub_empty, Submodule.span_empty] at htop
      have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
      exact bot_ne_top htop
    have hfin : Module.finrank ℝ (vectorSpan ℝ (V : Set E)) ≤ V.card - 1 := by
      have hc : V.card = (V.card - 1) + 1 := by
        have := Finset.card_pos.mpr hV_ne; omega
      have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) V hc
      rwa [Finset.image_id] at hle
    have htop : vectorSpan ℝ (V : Set E) = ⊤ := by
      rw [← direction_affineSpan, hV_span, AffineSubspace.direction_top]
    rw [htop, finrank_top ℝ E] at hfin
    omega
  have hne : Nonempty {v : V // v ∉ S} := by
    have hsub : (Finset.univ.filter (fun v : V => v ∉ S)).Nonempty := by
      rw [← Finset.card_pos]
      have : (Finset.univ.filter (fun v : V => v ∉ S)).card + S.card ≥ (Finset.univ : Finset V).card := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun v : V => v ∉ S)
        have hle : (Finset.univ.filter (fun v : V => ¬ v ∉ S)).card ≤ S.card := by
          refine Finset.card_le_card fun x hx => ?_
          simpa using hx
        omega
      rw [Finset.card_univ, Fintype.card_coe] at this
      omega
    obtain ⟨v, hv⟩ := hsub
    exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩⟩
  refine ⟨fun u w => ?_⟩
  by_contra hnot
  let u₀ : V := u.1
  let w₀ : V := w.1
  have hu₀S : u₀ ∉ S := u.2
  have hw₀S : w₀ ∉ S := w.2
  -- `T = {w₀} ∪ S` has at most `S.card + 1 ≤ finrank ℝ E` points, so `vectorSpan ℝ T ≠ ⊤`.
  let T : Finset E := insert (w₀ : E) (S.image Subtype.val)
  have hT_card : T.card ≤ S.card + 1 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    exact Nat.add_le_add_right Finset.card_image_le 1
  have hT_fin : Module.finrank ℝ (vectorSpan ℝ (T : Set E)) < Module.finrank ℝ E := by
    have hT_ne : T.Nonempty := ⟨w₀, Finset.mem_insert_self _ _⟩
    have h1 : Module.finrank ℝ (vectorSpan ℝ (T : Set E)) ≤ T.card - 1 := by
      have hc : T.card = (T.card - 1) + 1 := by
        have := Finset.card_pos.mpr hT_ne; omega
      have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) T hc
      rwa [Finset.image_id] at hle
    omega
  have hW_ne_top : vectorSpan ℝ (T : Set E) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hT_fin
    exact lt_irrefl _ hT_fin
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ∉ vectorSpan ℝ (T : Set E) := by
    by_contra hno
    push Not at hno
    exact hW_ne_top (eq_top_iff.mpr fun x _ => hno x)
  obtain ⟨φ, c₀, hφ_lt, hφ_gt⟩ :=
    geometric_hahn_banach_closed_point (vectorSpan ℝ (T : Set E)).convex
      (vectorSpan ℝ (T : Set E)).isClosed_of_finiteDimensional hx₀
  have hφ_zero : ∀ z ∈ vectorSpan ℝ (T : Set E), φ z = 0 := fun z hz => by
    by_contra hne0
    have hsmul : ∀ t : ℝ, t • z ∈ vectorSpan ℝ (T : Set E) := fun t =>
      (vectorSpan ℝ (T : Set E)).smul_mem t hz
    have h1 := hφ_lt ((c₀ / φ z + 1) • z) (hsmul _)
    have h2 := hφ_lt ((c₀ / φ z - 1) • z) (hsmul _)
    simp only [map_smul, smul_eq_mul] at h1 h2
    have hmul1 : (c₀ / φ z + 1) * φ z = c₀ + φ z := by field_simp [hne0]
    have hmul2 : (c₀ / φ z - 1) * φ z = c₀ - φ z := by field_simp [hne0]
    linarith
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have := hφ_gt
    simp [h0] at this
    have h0' := hφ_lt 0 (Submodule.zero_mem _)
    simp [h0] at h0'
    linarith
  let c : ℝ := φ (w₀ : E)
  have hφ_T : ∀ z ∈ T, φ z = c := fun z hz => by
    have hsub : z - (w₀ : E) ∈ vectorSpan ℝ (T : Set E) :=
      vsub_mem_vectorSpan ℝ hz (Finset.mem_insert_self _ _)
    have hz0 := hφ_zero _ hsub
    rw [map_sub, sub_eq_zero] at hz0
    exact hz0
  have hφ_S : ∀ s ∈ S, φ (s : E) = c := fun s hs =>
    hφ_T (s : E) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
  have hφ_not_const : ∃ v ∈ V, φ v ≠ c := by
    by_contra hconst
    push Not at hconst
    have hV_sub : ∀ z ∈ vectorSpan ℝ (V : Set E), φ z = 0 := by
      intro z hz
      rw [vectorSpan_eq_span_vsub_set_left ℝ (Finset.mem_coe.mpr w₀.2)] at hz
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hz
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [vsub_eq_sub, map_sub, hconst v hv, sub_self]
    have htop : vectorSpan ℝ (V : Set E) = ⊤ := by
      rw [← direction_affineSpan, hV_span, AffineSubspace.direction_top]
    apply hφ_ne
    ext x
    exact hV_sub x (htop ▸ Submodule.mem_top)
  have hV_ne : V.Nonempty := ⟨w₀.1, w₀.2⟩
  obtain ⟨v_max, hv_max, hv_max_ge⟩ := Finset.exists_max_image V φ hV_ne
  obtain ⟨v_min, hv_min, hv_min_le⟩ := Finset.exists_min_image V φ hV_ne
  let M : ℝ := φ v_max
  let m : ℝ := φ v_min
  have h_lt_or_gt : c < M ∨ m < c := by
    obtain ⟨v, hv, hvc⟩ := hφ_not_const
    rcases lt_or_gt_of_ne hvc with hlt | hgt
    · right; exact lt_of_le_of_lt (hv_min_le v hv) hlt
    · left; exact lt_of_lt_of_le hgt (hv_max_ge v hv)
  rcases h_lt_or_gt with hcM | hmc
  · by_cases hcu : c ≤ φ (u₀ : E)
    · obtain ⟨m₁, hm₁S, hm₁M, hreach_u⟩ :=
        reachable_max_face_of_ge V hV_ext S φ c M hcM hφ_S hv_max_ge ⟨v_max, hv_max, rfl⟩
          u₀ hu₀S hcu
      obtain ⟨m₂, hm₂S, hm₂M, hreach_w⟩ :=
        reachable_max_face_of_ge V hV_ext S φ c M hcM hφ_S hv_max_ge ⟨v_max, hv_max, rfl⟩
          w₀ hw₀S (le_refl c)
      have hreach_m := max_face_reachable V hV_ext S φ c M hcM hφ_S hv_max_ge
        m₁ m₂ hm₁S hm₂S hm₁M hm₂M
      exact hnot (hreach_u.trans (hreach_m.trans hreach_w.symm))
    · push Not at hcu
      have hmc' : m < c := lt_of_le_of_lt (hv_min_le u₀.1 u₀.2) hcu
      let φ' : E →L[ℝ] ℝ := -φ
      have hS' : ∀ s ∈ S, φ' (s : E) = -c := fun s hs => by
        simp [φ', hφ_S s hs]
      have hM' : ∀ v ∈ V, φ' v ≤ -m := fun v hv => by
        change -φ v ≤ -m
        exact neg_le_neg (hv_min_le v hv)
      obtain ⟨m₁, hm₁S, hm₁M, hreach_u⟩ :=
        reachable_max_face_of_ge V hV_ext S φ' (-c) (-m) (neg_lt_neg hmc') hS' hM'
          ⟨v_min, hv_min, by simp [φ', m]⟩ u₀ hu₀S (by simp [φ', hcu.le])
      obtain ⟨m₂, hm₂S, hm₂M, hreach_w⟩ :=
        reachable_max_face_of_ge V hV_ext S φ' (-c) (-m) (neg_lt_neg hmc') hS' hM'
          ⟨v_min, hv_min, by simp [φ', m]⟩ w₀ hw₀S (by simp [φ', c])
      have hreach_m := max_face_reachable V hV_ext S φ' (-c) (-m) (neg_lt_neg hmc') hS' hM'
        m₁ m₂ hm₁S hm₂S hm₁M hm₂M
      exact hnot (hreach_u.trans (hreach_m.trans hreach_w.symm))
  · let φ' : E →L[ℝ] ℝ := -φ
    have hS' : ∀ s ∈ S, φ' (s : E) = -c := fun s hs => by
      simp [φ', hφ_S s hs]
    have hM' : ∀ v ∈ V, φ' v ≤ -m := fun v hv => by
      change -φ v ≤ -m
      exact neg_le_neg (hv_min_le v hv)
    have hcu' : φ (u₀ : E) ≤ c := by
      by_contra hgt
      push Not at hgt
      have hcM : c < M := lt_of_lt_of_le hgt (hv_max_ge u₀.1 u₀.2)
      obtain ⟨m₁, hm₁S, hm₁M, hreach_u⟩ :=
        reachable_max_face_of_ge V hV_ext S φ c M hcM hφ_S hv_max_ge ⟨v_max, hv_max, rfl⟩
          u₀ hu₀S hgt.le
      obtain ⟨m₂, hm₂S, hm₂M, hreach_w⟩ :=
        reachable_max_face_of_ge V hV_ext S φ c M hcM hφ_S hv_max_ge ⟨v_max, hv_max, rfl⟩
          w₀ hw₀S (le_refl c)
      have hreach_m := max_face_reachable V hV_ext S φ c M hcM hφ_S hv_max_ge
        m₁ m₂ hm₁S hm₂S hm₁M hm₂M
      exact hnot (hreach_u.trans (hreach_m.trans hreach_w.symm))
    obtain ⟨m₁, hm₁S, hm₁M, hreach_u⟩ :=
      reachable_max_face_of_ge V hV_ext S φ' (-c) (-m) (neg_lt_neg hmc) hS' hM'
        ⟨v_min, hv_min, by simp [φ', m]⟩ u₀ hu₀S (by simp [φ', hcu'])
    obtain ⟨m₂, hm₂S, hm₂M, hreach_w⟩ :=
      reachable_max_face_of_ge V hV_ext S φ' (-c) (-m) (neg_lt_neg hmc) hS' hM'
        ⟨v_min, hv_min, by simp [φ', m]⟩ w₀ hw₀S (by simp [φ', c])
    have hreach_m := max_face_reachable V hV_ext S φ' (-c) (-m) (neg_lt_neg hmc) hS' hM'
      m₁ m₂ hm₁S hm₂S hm₁M hm₂M
    exact hnot (hreach_u.trans (hreach_m.trans hreach_w.symm))

end

end BalinskiTheorem
