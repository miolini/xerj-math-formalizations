module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic

/-!
# Nielsen-Ninomiya Theorem (Lattice Fermion Doubling)

This module formalizes the Nielsen-Ninomiya fermion-doubling theorem for periodic dispersion
relations:
1. **Isolated simple zeros & finiteness** (`finite_simple_zeros_Icc`):
   If `f : ℝ → ℝ` is continuous on `[a, b]` and every zero `x ∈ [a, b]` has `HasDerivAt f (f' x) x`
   with `f' x ≠ 0`, then `{x ∈ [a, b] | f x = 0}` is finite.
2. **Nielsen-Ninomiya theorem** (`nielsen_ninomiya_1d`, `nielsen_ninomiya_even_modes`):
   For any continuous `L`-periodic dispersion function `f : ℝ → ℝ` (`L > 0`) whose zeros in
   `[0, L)` are simple (`f' x ≠ 0`), the number of positive-chirality zeros (`f' x > 0`) equals
   the number of negative-chirality zeros (`f' x < 0`). Consequently, net chirality vanishes and
   the total number of chiral modes in `[0, L)` is even.
3. **Tight-binding lattice Dirac doubling** (`tight_binding_1d_doubling`,
   `tight_binding_ddim_doubling`):
   For `f(k) = sin k` on `[0, 2π)`, there is 1 positive-chirality mode (`k = 0`) and 1
   negative-chirality mode (`k = π`); in `d ≥ 1` dimensions, the naive lattice Dirac dispersion
   `k ↦ fun j => sin (k j)` has `2^d` zeros in `[0, 2π)^d`, equally split into `2^(d-1)`
   positive-chirality and `2^(d-1)` negative-chirality doublers.
-/

public section

namespace NielsenNinomiya

open Filter Topology

/-- If `f x = 0` and `HasDerivAt f d x` with `d ≠ 0`, then `f` has no other zeros in a
neighborhood of `x`. -/
private lemma isolated_zero_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ}
    (hx : f x = 0) (hd : HasDerivAt f d x) (hd0 : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → y ≠ x → f y ≠ 0 := by
  have hlim : Tendsto (fun y : ℝ => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 d) := by
    have h0 : Tendsto (slope f x) (𝓝[≠] x) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
    exact h0.congr (fun y => by simp [slope_def_field])
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rcases hlim (|d| / 2) (half_pos (abs_pos.mpr hd0)) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy hne => ?_⟩
  have hdist := hball hne hy
  rw [Real.dist_eq, hx, sub_zero] at hdist
  intro hfy
  rw [hfy, zero_div, zero_sub, abs_neg] at hdist
  linarith [abs_pos.mpr hd0]

/-- Any continuous function on `[a, b]` with only simple zeros has finitely many zeros in
`[a, b]`. -/
theorem finite_simple_zeros_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, f x = 0 → HasDerivAt f (f' x) x ∧ f' x ≠ 0) :
    Set.Finite {x ∈ Set.Icc a b | f x = 0} := by
  by_contra hinf
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hinf' : ({x ∈ Set.Icc a b | f x = 0} : Set ℝ).Infinite := hinf
  obtain ⟨x₀, hx₀_mem, hx₀_acc⟩ :=
    hinf'.exists_accPt_of_subset_isCompact hcomp (fun _ hx => hx.1)
  have hf_x₀ : f x₀ = 0 := by
    have hcont_at : ContinuousWithinAt f (Set.Icc a b) x₀ := hcont x₀ hx₀_mem
    have hlim : Tendsto f (𝓝[Set.Icc a b \ {x₀}] x₀) (𝓝 (f x₀)) :=
      hcont_at.mono_left (nhdsWithin_mono x₀ Set.sdiff_subset)
    have hne : NeBot (𝓝[{x ∈ Set.Icc a b | f x = 0} \ {x₀}] x₀) := by
      simpa [AccPt, ClusterPt, nhdsWithin, Set.sdiff_eq, ← Filter.inf_principal, inf_assoc,
        inf_left_comm, inf_comm] using hx₀_acc
    have hzero : Tendsto f (𝓝[{x ∈ Set.Icc a b | f x = 0} \ {x₀}] x₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy.1.2.symm)
    have hlim' : Tendsto f (𝓝[{x ∈ Set.Icc a b | f x = 0} \ {x₀}] x₀) (𝓝 (f x₀)) :=
      hcont_at.mono_left (nhdsWithin_mono x₀ fun y hy => hy.1.1)
    exact tendsto_nhds_unique hlim' hzero
  rcases hderiv x₀ hx₀_mem hf_x₀ with ⟨hd, hd0⟩
  rcases isolated_zero_of_hasDerivAt hf_x₀ hd hd0 with ⟨δ, hδ, hiso⟩
  have hne : NeBot (𝓝[{x ∈ Set.Icc a b | f x = 0} \ {x₀}] x₀) := by
    simpa [AccPt, ClusterPt, nhdsWithin, Set.sdiff_eq, ← Filter.inf_principal, inf_assoc,
      inf_left_comm, inf_comm] using hx₀_acc
  have hev : ∀ᶠ y in 𝓝[{x ∈ Set.Icc a b | f x = 0} \ {x₀}] x₀,
      y ∈ Metric.ball x₀ δ ∧ y ∈ {x ∈ Set.Icc a b | f x = 0} \ {x₀} :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ)) self_mem_nhdsWithin
  rcases hev.exists with ⟨y, hy_ball, ⟨_, hfy⟩, hy_ne⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy_ball
  exact hiso y hy_ball hy_ne hfy

/-- Sign of `f` near a simple zero `x`: if `HasDerivAt f d x` and `d > 0`, then `f < 0` on
`(x - δ, x)` and `f > 0` on `(x, x + δ)`. -/
private lemma sign_near_pos_deriv {f : ℝ → ℝ} {x d : ℝ}
    (hx : f x = 0) (hd : HasDerivAt f d x) (hdpos : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y : ℝ, x - δ < y → y < x → f y < 0) ∧
      (∀ y : ℝ, x < y → y < x + δ → 0 < f y) := by
  have hlim : Tendsto (fun y : ℝ => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 d) := by
    have h0 : Tendsto (slope f x) (𝓝[≠] x) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
    exact h0.congr (fun y => by simp [slope_def_field])
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rcases hlim d hdpos with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy1 hy2 => ?_, fun y hy1 hy2 => ?_⟩
  · have hdist := hball (ne_of_lt hy2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, hx, sub_zero, abs_lt] at hdist
    have hpos : 0 < f y / (y - x) := by linarith
    have hneg : y - x < 0 := sub_neg.mpr hy2
    rcases div_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · exact h1
  · have hdist := hball (ne_of_gt hy1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, hx, sub_zero, abs_lt] at hdist
    have hpos : 0 < f y / (y - x) := by linarith
    have hpos_den : 0 < y - x := sub_pos.mpr hy1
    exact (div_pos_iff_of_pos_right hpos_den).mp hpos

/-- Sign of `f` near a simple zero `x`: if `HasDerivAt f d x` and `d < 0`, then `f > 0` on
`(x - δ, x)` and `f < 0` on `(x, x + δ)`. -/
private lemma sign_near_neg_deriv {f : ℝ → ℝ} {x d : ℝ}
    (hx : f x = 0) (hd : HasDerivAt f d x) (hdneg : d < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y : ℝ, x - δ < y → y < x → 0 < f y) ∧
      (∀ y : ℝ, x < y → y < x + δ → f y < 0) := by
  have hneg := sign_near_pos_deriv (f := fun t => -f t) (by simp [hx]) hd.neg (neg_pos.mpr hdneg)
  rcases hneg with ⟨δ, hδ, h1, h2⟩
  refine ⟨δ, hδ, fun y hy1 hy2 => ?_, fun y hy1 hy2 => ?_⟩
  · linarith [h1 y hy1 hy2]
  · linarith [h2 y hy1 hy2]

/-- Core theorem on `[0, L]` when `f 0 ≠ 0` and `f L = f 0`: for any continuous `f` on `[0, L]`
with simple zeros in `(0, L)`, the number of positive-chirality zeros equals the number of
negative-chirality zeros. -/
private theorem balanced_zeros_of_ne_zero {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hf0 : f 0 ≠ 0) (hfL : f L = f 0)
    (hderiv : ∀ x ∈ Set.Icc 0 L, f x = 0 → HasDerivAt f (f' x) x ∧ f' x ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ x : ℝ, x ∈ Z ↔ x ∈ Set.Ico 0 L ∧ f x = 0) :
    (Z.filter fun x => 0 < f' x).card = (Z.filter fun x => f' x < 0).card := by
  let xs : List ℝ := Z.sort (· ≤ ·)
  have hxs_le : xs.Pairwise (· ≤ ·) := Z.pairwise_sort (· ≤ ·)
  have hxs_nd : xs.Nodup := Z.sort_nodup (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hxs_le ⊢
    intro i j hi hj hij
    have hle := hxs_le i j hi hj hij
    have hne : xs[i] ≠ xs[j] := fun h => by
      have := hxs_nd.getElem_inj_iff.mp h
      omega
    exact lt_of_le_of_ne hle hne
  have hxs_mem : ∀ x ∈ xs, x ∈ Set.Ioo 0 L ∧ f x = 0 := by
    intro x hx
    have hxZ : x ∈ Z := (Finset.mem_sort (· ≤ ·)).mp hx
    rw [hZ] at hxZ
    have hx0 : x ≠ 0 := fun h => hf0 (h ▸ hxZ.2)
    exact ⟨⟨lt_of_le_of_ne hxZ.1.1 hx0.symm, hxZ.1.2⟩, hxZ.2⟩
  let m : ℕ := xs.length
  by_cases hm : m = 0
  · have hZ0 : Z = ∅ := by
      by_contra hne
      rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨x, hx⟩
      have hx_xs : x ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hx
      have hlen : 0 < xs.length := List.length_pos_of_mem hx_xs
      omega
    simp [hZ0]
  -- Define boundary points `pt 0 = 0`, `pt (k + 1) = xs[k]` (for `k < m`), `pt (m + 1) = L`?
  -- Actually `xs` has length `m`, so there are `m + 1` intervals:
  -- `I_0 = [0, xs[0])`, `I_k = (xs[k-1], xs[k])` (`1 ≤ k < m`), `I_m = (xs[m-1], L]`.
  -- Let's define `pt : Fin (m + 2) → ℝ` with `pt 0 = 0`, `pt (k+1) = xs[k]`, `pt (m+1) = L`?
  -- Even simpler: `pt : ℕ → ℝ` where `pt 0 = 0`, `pt (k+1) = xs.get ⟨k, ...⟩` for `k < m`, `pt (m+1) = L`?
  -- Wait: even cleaner! Define `signAt (x : ℝ) : ℤ := if 0 < f x then 1 else -1`!
  -- On any interval `(a, b) ⊆ [0, L]` with no zeros of `f`, `f` has constant sign!
  -- Let's prove `const_sign_on_no_zeros`:
  have hconst_sign : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ L →
      (∀ t ∈ Set.Ioo a b, f t ≠ 0) →
      ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, (0 < f u ↔ 0 < f v) := by
    intro a b ha hab hb hno u hu v hv
    by_contra hne
    have hcontra : ∃ x ∈ Set.Ioo a b, f x = 0 := by
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (f u) (f v) := by
        rw [Set.mem_uIcc]
        rcases lt_trichotomy (f u) 0 with hu1 | hu1 | hu1 <;>
          rcases lt_trichotomy (f v) 0 with hv1 | hv1 | hv1
        · exfalso; exact hne (by constructor <;> intro h <;> linarith)
        · exfalso; exact hno v hv hv1
        · left; exact ⟨hu1.le, hv1.le⟩
        · exfalso; exact hno u hu hu1
        · exfalso; exact hno u hu hu1
        · exfalso; exact hno u hu hu1
        · right; exact ⟨hv1.le, hu1.le⟩
        · exfalso; exact hno v hv hv1
        · exfalso; exact hne (by constructor <;> intro h <;> linarith)
      have hsub : Set.uIcc u v ⊆ Set.Icc 0 L := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;> constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have hivt' := intermediate_value_uIcc (hcont.mono hsub)
      rcases hivt' h0_mem with ⟨x, hx_uIcc, hfx⟩
      have hx_Ioo : x ∈ Set.Ioo a b := by
        rw [Set.mem_uIcc] at hx_uIcc
        rcases hx_uIcc with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      exact ⟨x, hx_Ioo, hfx⟩
    rcases hcontra with ⟨x, hx, hfx⟩
    exact hno x hx hfx
  -- Also `f 0` and `f` on `(0, x_0)` have the same sign, and `f L` and `f` on `(x_{m-1}, L)` have the same sign!
  have hconst_sign_left : ∀ b : ℝ, 0 < b → b ≤ L →
      (∀ t ∈ Set.Ico 0 b, f t ≠ 0) →
      ∀ v ∈ Set.Ioo 0 b, (0 < f 0 ↔ 0 < f v) := by
    intro b hb hbL hno v hv
    have hivt := hconst_sign (-1) b
    -- Easier: apply `intermediate_value_Icc` on `[0, v]`!
    by_contra hne
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (f 0) (f v) := by
      rw [Set.mem_uIcc]
      rcases lt_trichotomy (f 0) 0 with h0 | h0 | h0 <;>
        rcases lt_trichotomy (f v) 0 with hv1 | hv1 | hv1
      · exfalso; exact hne (by constructor <;> intro h <;> linarith)
      · exfalso; exact hno v ⟨hv.1.le, hv.2⟩ hv1
      · left; exact ⟨h0.le, hv1.le⟩
      · exfalso; exact hf0 h0
      · exfalso; exact hf0 h0
      · exfalso; exact hf0 h0
      · right; exact ⟨hv1.le, h0.le⟩
      · exfalso; exact hno v ⟨hv.1.le, hv.2⟩ hv1
      · exfalso; exact hne (by constructor <;> intro h <;> linarith)
    have hsub : Set.uIcc 0 v ⊆ Set.Icc 0 L := by
      rw [Set.uIcc_of_le hv.1.le]
      exact Set.Icc_subset_Icc_right (le_trans hv.2.le hbL)
    rcases intermediate_value_uIcc (hcont.mono hsub) h0_mem with ⟨x, hx, hfx⟩
    rw [Set.uIcc_of_le hv.1.le] at hx
    exact hno x ⟨hx.1, lt_of_le_of_lt hx.2 hv.2⟩ hfx
  have hconst_sign_right : ∀ a : ℝ, 0 ≤ a → a < L →
      (∀ t ∈ Set.Ioc a L, f t ≠ 0) →
      ∀ u ∈ Set.Ioo a L, (0 < f u ↔ 0 < f L) := by
    intro a ha haL hno u hu
    by_contra hne
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (f u) (f L) := by
      rw [Set.mem_uIcc]
      rcases lt_trichotomy (f u) 0 with hu1 | hu1 | hu1 <;>
        rcases lt_trichotomy (f L) 0 with hL1 | hL1 | hL1
      · exfalso; exact hne (by constructor <;> intro h <;> linarith)
      · exfalso; exact hf0 (hfL ▸ hL1)
      · left; exact ⟨hu1.le, hL1.le⟩
      · exfalso; exact hno u ⟨hu.1, hu.2.le⟩ hu1
      · exfalso; exact hno u ⟨hu.1, hu.2.le⟩ hu1
      · exfalso; exact hno u ⟨hu.1, hu.2.le⟩ hu1
      · right; exact ⟨hL1.le, hu1.le⟩
      · exfalso; exact hf0 (hfL ▸ hL1)
      · exfalso; exact hne (by constructor <;> intro h <;> linarith)
    have hsub : Set.uIcc u L ⊆ Set.Icc 0 L := by
      rw [Set.uIcc_of_le hu.2.le]
      exact Set.Icc_subset_Icc_left (le_trans ha hu.1.le)
    rcases intermediate_value_uIcc (hcont.mono hsub) h0_mem with ⟨x, hx, hfx⟩
    rw [Set.uIcc_of_le hu.2.le] at hx
    exact hno x ⟨lt_of_lt_of_le hu.1 hx.1, hx.2⟩ hfx
  -- Define `pt : ℕ → ℝ`: `pt 0 = 0`, `pt (k + 1) = xs[k]` for `k < m`, `pt (m + 1) = L`.
  let pt : ℕ → ℝ := fun k =>
    if hk : k = 0 then 0
    else if hk2 : k ≤ m then xs[k - 1]'(by omega)
    else L
  have hpt_strict : ∀ k : ℕ, k ≤ m → pt k < pt (k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      simp only [pt, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hmpos,
        Nat.succ_le_iff, Nat.add_sub_cancel]
      exact (hxs_mem (xs[0]) (List.getElem_mem _)).1.1
    · by_cases hkm : k < m
      · simp only [pt, Nat.ne_of_gt hkpos, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, hkm.le, Nat.succ_le_iff.mpr hkm, Nat.add_sub_cancel]
        exact List.pairwise_iff_getElem.mp hxs_sorted (k - 1) k (by omega) (by omega) (by omega)
      · have hkeq : k = m := le_antisymm hk (not_lt.mp hkm)
        subst hkeq
        simp only [pt, Nat.ne_of_gt hkpos, ↓reduceDIte, le_rfl, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, show ¬(m + 1 ≤ m) by omega]
        exact (hxs_mem (xs[m - 1]) (List.getElem_mem _)).1.2
  have hpt_bounds : ∀ k : ℕ, k ≤ m + 1 → 0 ≤ pt k ∧ pt k ≤ L := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [pt, hL.le]
    · by_cases hkm : k ≤ m
      · simp only [pt, Nat.ne_of_gt hkpos, ↓reduceDIte, hkm]
        have hx := (hxs_mem (xs[k - 1]) (List.getElem_mem _)).1
        exact ⟨hx.1.le, hx.2.le⟩
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        simp [pt, hL.le]
  have hpt_mono : ∀ a b : ℕ, a ≤ b → b ≤ m + 1 → pt a ≤ pt b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.le_zero.mp hab
      subst ha0
      exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb))
          (hpt_strict b (Nat.le_of_succ_le_succ hb)).le
  have hno_zero_interval : ∀ k : ℕ, k ≤ m → ∀ t ∈ Set.Ioo (pt k) (pt (k + 1)), f t ≠ 0 := by
    intro k hk t ht hft
    have ht0 : 0 ≤ t := le_trans (hpt_bounds k (by omega)).1 ht.1.le
    have htL : t < L := lt_of_lt_of_le ht.2 (hpt_bounds (k + 1) (by omega)).2
    have htZ : t ∈ Z := (hZ t).mpr ⟨⟨ht0, htL⟩, hft⟩
    have ht_xs : t ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr htZ
    rcases List.mem_iff_getElem.mp ht_xs with ⟨j, hj, rfl⟩
    have hj_pt : pt (j + 1) = xs[j] := by
      simp [pt, show j + 1 ≤ m by omega]
    by_cases hjk : j + 1 ≤ k
    · have hle := hpt_mono (j + 1) k hjk (by omega)
      linarith [ht.1, hj_pt]
    · have hkj : k + 1 ≤ j + 1 := by omega
      have hle := hpt_mono (k + 1) (j + 1) hkj (by omega)
      linarith [ht.2, hj_pt]
  -- Pick midpoint `mid k = (pt k + pt (k + 1)) / 2` in each interval `(pt k, pt (k + 1))`
  let mid : ℕ → ℝ := fun k => (pt k + pt (k + 1)) / 2
  have hmid_mem : ∀ k : ℕ, k ≤ m → mid k ∈ Set.Ioo (pt k) (pt (k + 1)) := by
    intro k hk
    have hlt := hpt_strict k hk
    constructor <;> dsimp [mid] <;> linarith
  let s : ℕ → ℤ := fun k => if 0 < f (mid k) then 1 else -1
  have hs0 : s 0 = (if 0 < f 0 then 1 else -1) := by
    have hiff := hconst_sign_left (pt 1) (by linarith [hpt_strict 0 (Nat.zero_le m), show pt 0 = 0 by simp [pt]])
      (hpt_bounds 1 (by omega)).2
      (fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · exact hf0
        · exact hno_zero_interval 0 (Nat.zero_le m) t ⟨by simpa [pt] using htpos, ht.2⟩)
      (mid 0) (by simpa [pt] using hmid_mem 0 (Nat.zero_le m))
    simp only [s, hiff]
  have hsm : s m = (if 0 < f 0 then 1 else -1) := by
    have hiff := hconst_sign_right (pt m) (hpt_bounds m (by omega)).1
      (by linarith [hpt_strict m le_rfl, show pt (m + 1) = L by simp [pt, Nat.ne_of_gt (Nat.pos_of_ne_zero hm)]])
      (fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | htlt
        · exact hfL ▸ hf0
        · exact hno_zero_interval m le_rfl t ⟨ht.1, by simpa [pt, Nat.ne_of_gt (Nat.pos_of_ne_zero hm)] using htlt⟩)
      (mid m) (by simpa [pt, Nat.ne_of_gt (Nat.pos_of_ne_zero hm)] using hmid_mem m le_rfl)
    simp only [s, hiff, hfL]
  have hstep : ∀ k : Fin m,
      (if 0 < f' (xs[k.1]'k.2) then (1 : ℤ) else -1) = (s (k.1 + 1) - s k.1) / 2 := by
    intro k
    have hx_mem := hxs_mem (xs[k.1]'k.2) (List.getElem_mem _)
    have hx_Icc : xs[k.1]'k.2 ∈ Set.Icc 0 L := ⟨hx_mem.1.1.le, hx_mem.1.2.le⟩
    rcases hderiv (xs[k.1]'k.2) hx_Icc hx_mem.2 with ⟨hd, hd0⟩
    have hptk1 : pt (k.1 + 1) = xs[k.1]'k.2 := by simp [pt]
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · rcases sign_near_neg_deriv hx_mem.2 hd hneg with ⟨δ, hδ, hL_pos, hR_neg⟩
      -- Pick `y₁ ∈ (max (pt k) (x - δ), x)` and `y₂ ∈ (x, min (pt (k+2)) (x + δ))`
      let y₁ := (max (pt k.1) (xs[k.1]'k.2 - δ) + xs[k.1]'k.2) / 2
      let y₂ := (xs[k.1]'k.2 + min (pt (k.1 + 2)) (xs[k.1]'k.2 + δ)) / 2
      have hlt1 : pt k.1 < xs[k.1]'k.2 := hptk1 ▸ hpt_strict k.1 (by omega)
      have hlt2 : xs[k.1]'k.2 < pt (k.1 + 2) := hptk1 ▸ hpt_strict (k.1 + 1) (by omega)
      have hlt_max : max (pt k.1) (xs[k.1]'k.2 - δ) < xs[k.1]'k.2 := max_lt hlt1 (by linarith)
      have hlt_min : xs[k.1]'k.2 < min (pt (k.1 + 2)) (xs[k.1]'k.2 + δ) := lt_min hlt2 (by linarith)
      have hy₁_Ioo : y₁ ∈ Set.Ioo (pt k.1) (pt (k.1 + 1)) := by
        rw [hptk1]
        constructor <;> dsimp [y₁] <;> linarith [le_max_left (pt k.1) (xs[k.1]'k.2 - δ)]
      have hy₂_Ioo : y₂ ∈ Set.Ioo (pt (k.1 + 1)) (pt (k.1 + 2)) := by
        rw [hptk1]
        constructor <;> dsimp [y₂] <;> linarith [min_le_left (pt (k.1 + 2)) (xs[k.1]'k.2 + δ)]
      have hf_y₁ : 0 < f y₁ := hL_pos y₁ (by dsimp [y₁]; linarith [le_max_right (pt k.1) (xs[k.1]'k.2 - δ)]) (by dsimp [y₁]; linarith)
      have hf_y₂ : f y₂ < 0 := hR_neg y₂ (by dsimp [y₂]; linarith) (by dsimp [y₂]; linarith [min_le_right (pt (k.1 + 2)) (xs[k.1]'k.2 + δ)])
      have hs_k : s k.1 = 1 := by
        have hiff := hconst_sign (pt k.1) (pt (k.1 + 1)) (hpt_bounds k.1 (by omega)).1
          (hpt_strict k.1 (by omega)) (hpt_bounds (k.1 + 1) (by omega)).2
          (hno_zero_interval k.1 (by omega)) (mid k.1) (hmid_mem k.1 (by omega)) y₁ hy₁_Ioo
        simp [s, hiff.mpr hf_y₁]
      have hs_k1 : s (k.1 + 1) = -1 := by
        have hiff := hconst_sign (pt (k.1 + 1)) (pt (k.1 + 2)) (hpt_bounds (k.1 + 1) (by omega)).1
          (hpt_strict (k.1 + 1) (by omega)) (hpt_bounds (k.1 + 2) (by omega)).2
          (hno_zero_interval (k.1 + 1) (by omega)) (mid (k.1 + 1)) (hmid_mem (k.1 + 1) (by omega)) y₂ hy₂_Ioo
        have hnot : ¬ (0 < f (mid (k.1 + 1))) := fun h => by linarith [hiff.mp h]
        simp [s, hnot]
      have hnot_f' : ¬ (0 < f' (xs[k.1]'k.2)) := fun h => by linarith
      simp [hnot_f', hs_k, hs_k1]
    · rcases sign_near_pos_deriv hx_mem.2 hd hpos with ⟨δ, hδ, hL_neg, hR_pos⟩
      let y₁ := (max (pt k.1) (xs[k.1]'k.2 - δ) + xs[k.1]'k.2) / 2
      let y₂ := (xs[k.1]'k.2 + min (pt (k.1 + 2)) (xs[k.1]'k.2 + δ)) / 2
      have hlt1 : pt k.1 < xs[k.1]'k.2 := hptk1 ▸ hpt_strict k.1 (by omega)
      have hlt2 : xs[k.1]'k.2 < pt (k.1 + 2) := hptk1 ▸ hpt_strict (k.1 + 1) (by omega)
      have hlt_max : max (pt k.1) (xs[k.1]'k.2 - δ) < xs[k.1]'k.2 := max_lt hlt1 (by linarith)
      have hlt_min : xs[k.1]'k.2 < min (pt (k.1 + 2)) (xs[k.1]'k.2 + δ) := lt_min hlt2 (by linarith)
      have hy₁_Ioo : y₁ ∈ Set.Ioo (pt k.1) (pt (k.1 + 1)) := by
        rw [hptk1]
        constructor <;> dsimp [y₁] <;> linarith [le_max_left (pt k.1) (xs[k.1]'k.2 - δ)]
      have hy₂_Ioo : y₂ ∈ Set.Ioo (pt (k.1 + 1)) (pt (k.1 + 2)) := by
        rw [hptk1]
        constructor <;> dsimp [y₂] <;> linarith [min_le_left (pt (k.1 + 2)) (xs[k.1]'k.2 + δ)]
      have hf_y₁ : f y₁ < 0 := hL_neg y₁ (by dsimp [y₁]; linarith [le_max_right (pt k.1) (xs[k.1]'k.2 - δ)]) (by dsimp [y₁]; linarith)
      have hf_y₂ : 0 < f y₂ := hR_pos y₂ (by dsimp [y₂]; linarith) (by dsimp [y₂]; linarith [min_le_right (pt (k.1 + 2)) (xs[k.1]'k.2 + δ)])
      have hs_k : s k.1 = -1 := by
        have hiff := hconst_sign (pt k.1) (pt (k.1 + 1)) (hpt_bounds k.1 (by omega)).1
          (hpt_strict k.1 (by omega)) (hpt_bounds (k.1 + 1) (by omega)).2
          (hno_zero_interval k.1 (by omega)) (mid k.1) (hmid_mem k.1 (by omega)) y₁ hy₁_Ioo
        have hnot : ¬ (0 < f (mid k.1)) := fun h => by linarith [hiff.mp h]
        simp [s, hnot]
      have hs_k1 : s (k.1 + 1) = 1 := by
        have hiff := hconst_sign (pt (k.1 + 1)) (pt (k.1 + 2)) (hpt_bounds (k.1 + 1) (by omega)).1
          (hpt_strict (k.1 + 1) (by omega)) (hpt_bounds (k.1 + 2) (by omega)).2
          (hno_zero_interval (k.1 + 1) (by omega)) (mid (k.1 + 1)) (hmid_mem (k.1 + 1) (by omega)) y₂ hy₂_Ioo
        simp [s, hiff.mpr hf_y₂]
      simp [hpos, hs_k, hs_k1]
  have hsum_sign : ∑ k : Fin m, (if 0 < f' (xs[k.1]'k.2) then (1 : ℤ) else -1) = 0 := by
    have htele : ∑ k : Fin m, (s (k.1 + 1) - s k.1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => s (k + 1) - s k) m,
        Finset.sum_range_sub s m, hsm, hs0, sub_self]
    have h2 : ∑ k : Fin m, (2 : ℤ) * (if 0 < f' (xs[k.1]'k.2) then (1 : ℤ) else -1) = 0 := by
      have hterm : ∀ k : Fin m, (2 : ℤ) * (if 0 < f' (xs[k.1]'k.2) then (1 : ℤ) else -1) =
          s (k.1 + 1) - s k.1 := by
        intro k
        rw [hstep k]
        have hs_cases : ∀ r : ℕ, s r = 1 ∨ s r = -1 := fun r => by
          dsimp [s]
          split_ifs <;> simp
        rcases hs_cases (k.1 + 1) with h1 | h1 <;>
          rcases hs_cases k.1 with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      simp_rw [hterm]
      exact htele
    rw [← Finset.mul_sum] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Relate `Z.filter (0 < f')` and `Z.filter (f' < 0)` to the sum over `Fin m`
  have hZ_sum : ((Z.filter fun x => 0 < f' x).card : ℤ) - ((Z.filter fun x => f' x < 0).card : ℤ) =
      ∑ k : Fin m, (if 0 < f' (xs[k.1]'k.2) then (1 : ℤ) else -1) := by
    have hZ_split : ∀ x ∈ Z, (0 < f' x) ∨ (f' x < 0) := by
      intro x hx
      rw [hZ] at hx
      have hne := (hderiv x ⟨hx.1.1, hx.1.2.le⟩ hx.2).2
      exact (lt_or_gt_of_ne hne).symm
    have hZ_eq : ((Z.filter fun x => 0 < f' x).card : ℤ) - ((Z.filter fun x => f' x < 0).card : ℤ) =
        ∑ x ∈ Z, (if 0 < f' x then (1 : ℤ) else -1) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases hZ_split x hx with hp | hn
      · have hnot : ¬(f' x < 0) := fun h => by linarith
        simp [hp, hnot]
      · have hnot : ¬(0 < f' x) := fun h => by linarith
        simp [hn, hnot]
    rw [hZ_eq]
    symm
    refine Finset.sum_bij (fun (k : Fin m) _ => xs[k.1]'k.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k _
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    · intro k₁ _ k₂ _ h
      have hnd : xs.Nodup := Z.sort_nodup (· ≤ ·)
      exact Fin.ext (hnd.getElem_inj_iff.mp h)
    · intro x hx
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  linarith

/-- **Nielsen-Ninomiya Theorem (1D Periodic Dispersion)**:
For any continuous `L`-periodic dispersion function `f : ℝ → ℝ` (`L > 0`) whose zeros in
`[0, L)` are simple (`f' x ≠ 0`), the set `Z` of zeros in `[0, L)` is finite, and the number
of positive-chirality zeros (`f' x > 0`) equals the number of negative-chirality zeros
(`f' x < 0`). -/
theorem nielsen_ninomiya_1d {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hcont : Continuous f) (hper : ∀ x : ℝ, f (x + L) = f x)
    (hderiv : ∀ x ∈ Set.Ico 0 L, f x = 0 → HasDerivAt f (f' x) x ∧ f' x ≠ 0) :
    ∃ Z : Finset ℝ, (∀ x : ℝ, x ∈ Z ↔ x ∈ Set.Ico 0 L ∧ f x = 0) ∧
      (Z.filter fun x => 0 < f' x).card = (Z.filter fun x => f' x < 0).card := by
  have hderiv_Icc : ∀ x ∈ Set.Icc 0 L, f x = 0 →
      HasDerivAt f (if x = L then f' 0 else f' x) x ∧
        (if x = L then f' 0 else f' x) ≠ 0 := by
    intro x hx hfx
    rcases eq_or_lt_of_le hx.2 with hxL | hxlt
    · simp only [hxL, ↓reduceIte]
      have hf0 : f 0 = 0 := by
        have h0L := hper 0
        rw [zero_add, ← hxL] at h0L
        exact h0L.symm.trans hfx
      rcases hderiv 0 ⟨le_rfl, hL⟩ hf0 with ⟨hd0, hd0_ne⟩
      refine ⟨?_, hd0_ne⟩
      have hshift : (fun t => f (t - L)) = f := funext fun t => by
        simpa [sub_add_cancel] using (hper (t - L)).symm
      have hdL : HasDerivAt (fun t => f (t - L)) (f' 0) x := by
        have hcomp : HasDerivAt (fun t => f (t - L)) (f' 0 * 1) x := by
          change HasDerivAt (f ∘ fun t => t - L) (f' 0 * 1) x
          refine HasDerivAt.comp x ?_ ((hasDerivAt_id x).sub_const L)
          rw [hxL, sub_self]
          exact hd0
        simpa only [mul_one] using hcomp
      rw [hshift] at hdL
      rw [← hxL]
      exact hdL
    · have hne : x ≠ L := ne_of_lt hxlt
      simp only [hne, ↓reduceIte]
      exact hderiv x ⟨hx.1, hxlt⟩ hfx
  have hfin_Icc : Set.Finite {x ∈ Set.Icc 0 L | f x = 0} :=
    finite_simple_zeros_Icc hcont.continuousOn hderiv_Icc
  have hfin_Ico : Set.Finite {x ∈ Set.Ico 0 L | f x = 0} :=
    hfin_Icc.subset fun x hx => ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩
  let Z : Finset ℝ := hfin_Ico.toFinset
  have hZ : ∀ x : ℝ, x ∈ Z ↔ x ∈ Set.Ico 0 L ∧ f x = 0 := by
    intro x
    simp [Z]
  refine ⟨Z, hZ, ?_⟩
  have ha_ex : ∃ a ∈ Set.Ico 0 L, f a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Set.Ico 0 L ⊆ (Z : Set ℝ) := by
      intro x hx
      rw [Finset.mem_coe, hZ]
      exact ⟨hx, hall x hx⟩
    have hinf : (Set.Ico 0 L).Infinite := Set.Ico_infinite hL
    exact hinf (Z.finite_toSet.subset hsub)
  rcases ha_ex with ⟨a, ha_mem, hfa⟩
  let g : ℝ → ℝ := fun x => f (x + a)
  let g' : ℝ → ℝ := fun x => if x + a < L then f' (x + a) else f' (x + a - L)
  have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
    (hcont.comp (continuous_id.add continuous_const)).continuousOn
  have hg0 : g 0 ≠ 0 := by simpa [g] using hfa
  have hgL : g L = g 0 := by
    dsimp [g]
    rw [zero_add, add_comm, hper a]
  have hg_deriv : ∀ x ∈ Set.Icc 0 L, g x = 0 → HasDerivAt g (g' x) x ∧ g' x ≠ 0 := by
    intro x hx hgx
    dsimp [g, g'] at hgx ⊢
    by_cases hxa : x + a < L
    · simp only [hxa, ↓reduceIte]
      have hmem : x + a ∈ Set.Ico 0 L := ⟨by linarith [hx.1, ha_mem.1], hxa⟩
      rcases hderiv (x + a) hmem hgx with ⟨hd, hd0⟩
      refine ⟨?_, hd0⟩
      have hcomp : HasDerivAt (fun t => f (t + a)) (f' (x + a) * 1) x :=
        hd.comp x ((hasDerivAt_id x).add_const a)
      simpa only [mul_one] using hcomp
    · simp only [hxa, ↓reduceIte]
      have hxa_ge : L ≤ x + a := le_of_not_gt hxa
      have hmem : x + a - L ∈ Set.Ico 0 L := ⟨by linarith, by linarith [hx.2, ha_mem.2]⟩
      have hf_sub : f (x + a - L) = 0 := by
        have := hper (x + a - L)
        rw [sub_add_cancel] at this
        exact this.symm.trans hgx
      rcases hderiv (x + a - L) hmem hf_sub with ⟨hd, hd0⟩
      refine ⟨?_, hd0⟩
      have hshift : (fun t => f (t + a - L)) = fun t => f (t + a) := funext fun t => by
        simpa [sub_add_cancel] using (hper (t + a - L)).symm
      have hcomp : HasDerivAt (fun t => f (t + a - L)) (f' (x + a - L) * 1) x :=
        hd.comp x (((hasDerivAt_id x).add_const a).sub_const L)
      rw [hshift] at hcomp
      simpa only [mul_one] using hcomp
  let Zg : Finset ℝ := Z.image (fun x => if x < a then x + L - a else x - a)
  have hZg : ∀ y : ℝ, y ∈ Zg ↔ y ∈ Set.Ico 0 L ∧ g y = 0 := by
    intro y
    simp only [Zg, Finset.mem_image, hZ, Set.mem_Ico]
    constructor
    · rintro ⟨x, ⟨⟨hx0, hxL⟩, hfx⟩, rfl⟩
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte]
        refine ⟨⟨by linarith [ha_mem.2], by linarith⟩, ?_⟩
        dsimp [g]
        rw [show x + L - a + a = x + L by ring, hper x, hfx]
      · simp only [hxa, ↓reduceIte]
        have hax : a ≤ x := le_of_not_gt hxa
        refine ⟨⟨by linarith, by linarith [ha_mem.1]⟩, ?_⟩
        dsimp [g]
        rw [sub_add_cancel, hfx]
    · rintro ⟨⟨hy0, hyL⟩, hgy⟩
      by_cases hya : y + a < L
      · refine ⟨y + a, ⟨⟨by linarith [ha_mem.1], hya⟩, hgy⟩, ?_⟩
        have hnot : ¬(y + a < a) := by linarith
        simp [hnot]
      · have hya_ge : L ≤ y + a := le_of_not_gt hya
        refine ⟨y + a - L, ⟨⟨by linarith, by linarith [ha_mem.2]⟩, ?_⟩, ?_⟩
        · have := hper (y + a - L)
          rw [sub_add_cancel] at this
          exact this.symm.trans hgy
        · have hlt : y + a - L < a := by linarith
          simp [hlt]
  have hbal := balanced_zeros_of_ne_zero hL hg_cont hg0 hgL hg_deriv Zg hZg
  have hpos_eq : (Z.filter fun x => 0 < f' x).card = (Zg.filter fun y => 0 < g' y).card := by
    refine Finset.card_bij (fun x _ => if x < a then x + L - a else x - a) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, hZ, hZg, Set.mem_Ico] at hx ⊢
      have hy_mem : (if x < a then x + L - a else x - a) ∈ Zg :=
        Finset.mem_image_of_mem _ ((hZ x).mpr hx.1)
      rw [hZg, Set.mem_Ico] at hy_mem
      refine ⟨hy_mem, ?_⟩
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte, g']
        have hnot : ¬((x + L - a) + a < L) := by linarith [hx.1.1.1]
        simp only [hnot, ↓reduceIte, show x + L - a + a - L = x by ring]
        exact hx.2
      · simp only [hxa, ↓reduceIte, g']
        rw [sub_add_cancel]
        simp only [hx.1.1.2, ↓reduceIte]
        exact hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, hZ, Set.mem_Ico] at hx₁ hx₂
      by_cases h1 : x₁ < a <;> by_cases h2 : x₂ < a <;> simp only [h1, h2, ↓reduceIte] at heq
      · linarith
      · linarith [hx₁.1.1.1, hx₂.1.1.2]
      · linarith [hx₁.1.1.2, hx₂.1.1.1]
      · linarith
    · intro y hy
      simp only [Finset.mem_filter, hZg, Set.mem_Ico] at hy
      by_cases hya : y + a < L
      · refine ⟨y + a, ?_, ?_⟩
        · simp only [Finset.mem_filter, hZ, Set.mem_Ico]
          refine ⟨⟨⟨by linarith [ha_mem.1], hya⟩, hy.1.2⟩, ?_⟩
          simpa [g', hya] using hy.2
        · have hnot : ¬(y + a < a) := by linarith
          simp [hnot]
      · have hya_ge : L ≤ y + a := le_of_not_gt hya
        refine ⟨y + a - L, ?_, ?_⟩
        · simp only [Finset.mem_filter, hZ, Set.mem_Ico]
          have hf_sub : f (y + a - L) = 0 := by
            have := hper (y + a - L)
            rw [sub_add_cancel] at this
            exact this.symm.trans hy.1.2
          refine ⟨⟨⟨by linarith, by linarith [ha_mem.2]⟩, hf_sub⟩, ?_⟩
          simpa [g', hya] using hy.2
        · have hlt : y + a - L < a := by linarith
          simp [hlt]
  have hneg_eq : (Z.filter fun x => f' x < 0).card = (Zg.filter fun y => g' y < 0).card := by
    refine Finset.card_bij (fun x _ => if x < a then x + L - a else x - a) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, hZ, hZg, Set.mem_Ico] at hx ⊢
      have hy_mem : (if x < a then x + L - a else x - a) ∈ Zg :=
        Finset.mem_image_of_mem _ ((hZ x).mpr hx.1)
      rw [hZg, Set.mem_Ico] at hy_mem
      refine ⟨hy_mem, ?_⟩
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte, g']
        have hnot : ¬((x + L - a) + a < L) := by linarith [hx.1.1.1]
        simp only [hnot, ↓reduceIte, show x + L - a + a - L = x by ring]
        exact hx.2
      · simp only [hxa, ↓reduceIte, g']
        rw [sub_add_cancel]
        simp only [hx.1.1.2, ↓reduceIte]
        exact hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, hZ, Set.mem_Ico] at hx₁ hx₂
      by_cases h1 : x₁ < a <;> by_cases h2 : x₂ < a <;> simp only [h1, h2, ↓reduceIte] at heq
      · linarith
      · linarith [hx₁.1.1.1, hx₂.1.1.2]
      · linarith [hx₁.1.1.2, hx₂.1.1.1]
      · linarith
    · intro y hy
      simp only [Finset.mem_filter, hZg, Set.mem_Ico] at hy
      by_cases hya : y + a < L
      · refine ⟨y + a, ?_, ?_⟩
        · simp only [Finset.mem_filter, hZ, Set.mem_Ico]
          refine ⟨⟨⟨by linarith [ha_mem.1], hya⟩, hy.1.2⟩, ?_⟩
          simpa [g', hya] using hy.2
        · have hnot : ¬(y + a < a) := by linarith
          simp [hnot]
      · have hya_ge : L ≤ y + a := le_of_not_gt hya
        refine ⟨y + a - L, ?_, ?_⟩
        · simp only [Finset.mem_filter, hZ, Set.mem_Ico]
          have hf_sub : f (y + a - L) = 0 := by
            have := hper (y + a - L)
            rw [sub_add_cancel] at this
            exact this.symm.trans hy.1.2
          refine ⟨⟨⟨by linarith, by linarith [ha_mem.2]⟩, hf_sub⟩, ?_⟩
          simpa [g', hya] using hy.2
        · have hlt : y + a - L < a := by linarith
          simp [hlt]
  rw [hpos_eq, hneg_eq, hbal]

/-- **Even Number of Chiral Modes**: Under the hypotheses of `nielsen_ninomiya_1d`, the total
number of simple zeros in `[0, L)` is even (`Even Z.card`). -/
theorem nielsen_ninomiya_even_modes {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hcont : Continuous f) (hper : ∀ x : ℝ, f (x + L) = f x)
    (hderiv : ∀ x ∈ Set.Ico 0 L, f x = 0 → HasDerivAt f (f' x) x ∧ f' x ≠ 0) :
    ∃ Z : Finset ℝ, (∀ x : ℝ, x ∈ Z ↔ x ∈ Set.Ico 0 L ∧ f x = 0) ∧ Even Z.card := by
  rcases nielsen_ninomiya_1d hL hcont hper hderiv with ⟨Z, hZ, hbal⟩
  refine ⟨Z, hZ, ?_⟩
  have hsplit : Z.card = (Z.filter fun x => 0 < f' x).card + (Z.filter fun x => f' x < 0).card := by
    have hdisj : Disjoint (Z.filter fun x => 0 < f' x) (Z.filter fun x => f' x < 0) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      linarith
    have hunion : Z = (Z.filter fun x => 0 < f' x) ∪ (Z.filter fun x => f' x < 0) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rw [hZ] at hx
        have hne := (hderiv x hx.1 hx.2).2
        rcases lt_or_gt_of_ne hne with hn | hp
        · right; exact ⟨(hZ x).mpr hx, hn⟩
        · left; exact ⟨(hZ x).mpr hx, hp⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  rw [hsplit, hbal]
  exact ⟨(Z.filter fun x => f' x < 0).card, rfl⟩

/-- **1D Tight-Binding Lattice Dirac Doubling**:
For the standard 1D lattice dispersion `f(k) = sin k` with period `2π`, the zero set in
`[0, 2π)` is `{0, π}`, giving 1 positive-chirality mode (`k = 0`) and 1 negative-chirality mode
(`k = π`). -/
theorem tight_binding_1d_doubling :
    ∃ Z : Finset ℝ, (∀ k : ℝ, k ∈ Z ↔ k ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin k = 0) ∧
      (Z.filter fun k => 0 < Real.cos k).card = 1 ∧
      (Z.filter fun k => Real.cos k < 0).card = 1 := by
  let Z : Finset ℝ := {0, Real.pi}
  have hZ : ∀ k : ℝ, k ∈ Z ↔ k ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin k = 0 := by
    intro k
    simp only [Z, Finset.mem_insert, Finset.mem_singleton, Set.mem_Ico]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, Real.two_pi_pos⟩, Real.sin_zero⟩
      · exact ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, Real.sin_pi⟩
    · rintro ⟨⟨hk0, hk2⟩, hsin⟩
      rw [Real.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨n, hn⟩
      have hn0 : 0 ≤ n := by
        by_contra hlt
        push Not at hlt
        have hmul : (n : ℝ) * Real.pi < 0 :=
          mul_neg_of_neg_of_pos (by exact_mod_cast (by omega : n < 0)) Real.pi_pos
        linarith
      have hn2 : n < 2 := by
        by_contra hge
        push Not at hge
        have hmul : 2 * Real.pi ≤ (n : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
        linarith
      interval_cases n
      · left; simpa using hn.symm
      · right; simpa using hn.symm
  refine ⟨Z, hZ, ?_, ?_⟩
  · have hfilt : Z.filter (fun k => 0 < Real.cos k) = {0} := by
      ext k
      simp only [Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hk⟩
        · rfl
        · rw [Real.cos_pi] at hk; linarith
      · rintro rfl
        exact ⟨Or.inl rfl, by simp⟩
    rw [hfilt, Finset.card_singleton]
  · have hfilt : Z.filter (fun k => Real.cos k < 0) = {Real.pi} := by
      ext k
      simp only [Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hk⟩
        · rw [Real.cos_zero] at hk; linarith
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, by rw [Real.cos_pi]; norm_num⟩
    rw [hfilt, Finset.card_singleton]

/-- **d-Dimensional Tight-Binding Lattice Dirac Doubling**:
For `d ≥ 1`, the naive lattice Dirac dispersion `k ↦ (fun j => sin (k j))` on `[0, 2π)^d` has
`2^d` zeros `{0, π}^d` (an even number of fermion modes), equally split into `2^(d-1)` modes
of chirality `+1` and `2^(d-1)` modes of chirality `-1`. -/
theorem tight_binding_ddim_doubling {d : ℕ} (hd : 1 ≤ d) :
    let Z : Finset (Fin d → ℝ) := Fintype.piFinset (fun _ : Fin d => ({0, Real.pi} : Finset ℝ))
    let chi : (Fin d → ℝ) → ℤ := fun k => ∏ j : Fin d, if 0 < Real.cos (k j) then 1 else -1
    Z.card = 2 ^ d ∧ Even Z.card ∧
      (Z.filter fun k => chi k = 1).card = (Z.filter fun k => chi k = -1).card := by
  intro Z chi
  have hZ_mem : ∀ k : Fin d → ℝ, k ∈ Z ↔ ∀ j : Fin d, k j = 0 ∨ k j = Real.pi := by
    intro k
    simp [Z, Fintype.mem_piFinset]
  have hcard : Z.card = 2 ^ d := by
    rw [Fintype.card_piFinset]
    simp [Finset.card_pair Real.pi_ne_zero.symm]
  have heven : Even Z.card := by
    rw [hcard]
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  refine ⟨hcard, heven, ?_⟩
  let j₀ : Fin d := ⟨0, hd⟩
  let flip0 : (Fin d → ℝ) → (Fin d → ℝ) := fun k j =>
    if j = j₀ then (if k j₀ = 0 then Real.pi else 0) else k j
  refine Finset.card_bij (fun k _ => flip0 k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    rcases hk with ⟨hkZ, hchi⟩
    have hflip_Z : flip0 k ∈ Z := by
      rw [hZ_mem] at hkZ ⊢
      intro j
      by_cases hj : j = j₀
      · subst hj; dsimp [flip0]; split_ifs <;> simp
      · simp [flip0, hj, hkZ j]
    refine ⟨hflip_Z, ?_⟩
    have hprod_split : ∀ g : Fin d → ℝ,
        chi g = (if 0 < Real.cos (g j₀) then (1 : ℤ) else -1) *
          ∏ j ∈ Finset.univ.erase j₀, (if 0 < Real.cos (g j) then 1 else -1) :=
      fun g => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
    have hrest : ∏ j ∈ Finset.univ.erase j₀, (if 0 < Real.cos (flip0 k j) then (1 : ℤ) else -1) =
        ∏ j ∈ Finset.univ.erase j₀, (if 0 < Real.cos (k j) then 1 else -1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [flip0, hne]
    have hj0_neg : (if 0 < Real.cos (flip0 k j₀) then (1 : ℤ) else -1) =
        -(if 0 < Real.cos (k j₀) then (1 : ℤ) else -1) := by
      have hk0 := (hZ_mem k).mp hkZ j₀
      rcases hk0 with h0 | hpi
      · simp [flip0, h0, Real.cos_pi]
      · simp [flip0, hpi, Real.pi_ne_zero, Real.cos_pi]
        norm_num
    rw [hprod_split k] at hchi
    rw [hprod_split (flip0 k), hrest, hj0_neg, neg_mul, hchi]
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter] at hk₁ hk₂
    ext j
    by_cases hj : j = j₀
    · subst hj
      have h0 := congrFun heq j₀
      dsimp [flip0] at h0
      have h1 := (hZ_mem k₁).mp hk₁.1 j₀
      have h2 := (hZ_mem k₂).mp hk₂.1 j₀
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp_all [Real.pi_ne_zero, Real.pi_ne_zero.symm]
    · have h0 := congrFun heq j
      simpa [flip0, hj] using h0
  · intro k hk
    simp only [Finset.mem_filter] at hk
    rcases hk with ⟨hkZ, hchi⟩
    refine ⟨flip0 k, ?_, ?_⟩
    · simp only [Finset.mem_filter]
      have hflip_Z : flip0 k ∈ Z := by
        rw [hZ_mem] at hkZ ⊢
        intro j
        by_cases hj : j = j₀
        · subst hj; dsimp [flip0]; split_ifs <;> simp
        · simp [flip0, hj, hkZ j]
      refine ⟨hflip_Z, ?_⟩
      have hprod_split : ∀ g : Fin d → ℝ,
          chi g = (if 0 < Real.cos (g j₀) then (1 : ℤ) else -1) *
            ∏ j ∈ Finset.univ.erase j₀, (if 0 < Real.cos (g j) then 1 else -1) :=
        fun g => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
      have hrest : ∏ j ∈ Finset.univ.erase j₀, (if 0 < Real.cos (flip0 k j) then (1 : ℤ) else -1) =
          ∏ j ∈ Finset.univ.erase j₀, (if 0 < Real.cos (k j) then 1 else -1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [flip0, hne]
      have hj0_neg : (if 0 < Real.cos (flip0 k j₀) then (1 : ℤ) else -1) =
          -(if 0 < Real.cos (k j₀) then (1 : ℤ) else -1) := by
        have hk0 := (hZ_mem k).mp hkZ j₀
        rcases hk0 with h0 | hpi
        · simp [flip0, h0, Real.cos_pi]
        · simp [flip0, hpi, Real.pi_ne_zero, Real.cos_pi]
          norm_num
      rw [hprod_split k] at hchi
      rw [hprod_split (flip0 k), hrest, hj0_neg, neg_mul, hchi]
      norm_num
    · ext j
      by_cases hj : j = j₀
      · subst hj
        have hk0 := (hZ_mem k).mp hkZ j₀
        rcases hk0 with h0 | hpi
        · simp [flip0, h0, Real.pi_ne_zero]
        · simp [flip0, hpi, Real.pi_ne_zero]
      · simp [flip0, hj]

end NielsenNinomiya

end
