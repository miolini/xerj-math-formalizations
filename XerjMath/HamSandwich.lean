module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Ham Sandwich Theorem

We prove the Ham sandwich theorem in `ℝ^n` (`n ≥ 1`):
1. **Tucker's lemma** (`tucker_lemma`) on `{-N, ..., N}^m` via a mod-2 / degree-sum
   argument on the orthant-symmetric Kuhn triangulation.
2. **Borsuk-Ulam theorem** (`borsuk_ulam`) for odd continuous maps `S^m → ℝ^m`.
3. **Ham sandwich theorem** (`ham_sandwich`): any `n` finite Borel measures on `ℝ^n`
   assigning measure `0` to every affine hyperplane can be simultaneously bisected by a
   single affine hyperplane.
4. **2D Pancake theorem** (`pancake_theorem`) as the `n = 2` corollary.
-/

namespace HamSandwich

section Tucker

open Classical

private def sgnBool (b : Bool) : ℤ := if b then 1 else -1

private lemma sgnBool_ne_zero (b : Bool) : sgnBool b ≠ 0 := by
  cases b <;> simp [sgnBool]

private lemma sgnBool_abs (b : Bool) : (sgnBool b).natAbs = 1 := by
  cases b <;> simp [sgnBool]

private def vert {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (r : ℕ) : Fin m → ℤ :=
  fun i => if ∃ t : ℕ, t < r ∧ d[t]? = some i then w₀ i + sgnBool (ε i) else w₀ i

private def stepVerts {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m)) :
    List (Fin m → ℤ) :=
  (List.range (d.length + 1)).map (vert w₀ ε d)

private lemma vert_zero {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m)) :
    vert w₀ ε d 0 = w₀ := by
  ext i; simp [vert]

private lemma vert_not_mem {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (r : ℕ) {i : Fin m} (hi : i ∉ d) : vert w₀ ε d r i = w₀ i := by
  dsimp [vert]
  rw [ite_eq_right_iff]
  rintro ⟨t, _, ht⟩
  exact absurd (List.mem_of_getElem? ht) hi

private lemma mem_stepVerts_iff {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (v : Fin m → ℤ) :
    v ∈ stepVerts w₀ ε d ↔ ∃ r : Fin (d.length + 1), vert w₀ ε d r.1 = v := by
  simp only [stepVerts, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩, fun ⟨r, h⟩ => ⟨r.1, r.2, h⟩⟩

private lemma mem_stepVerts_first {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m)) :
    w₀ ∈ stepVerts w₀ ε d :=
  (mem_stepVerts_iff w₀ ε d w₀).mpr ⟨0, vert_zero w₀ ε d⟩

private lemma vert_diff_abs_le_one {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (r₁ r₂ : ℕ) (i : Fin m) : (vert w₀ ε d r₁ i - vert w₀ ε d r₂ i).natAbs ≤ 1 := by
  dsimp [vert]
  split_ifs <;> simp [sgnBool_abs]

private lemma vert_append_of_le {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (j : Fin m) {r : ℕ} (hr : r ≤ d.length) :
    vert w₀ ε (d ++ [j]) r = vert w₀ ε d r := by
  ext i
  dsimp [vert]
  have hiff : (∃ t : ℕ, t < r ∧ (d ++ [j])[t]? = some i) ↔
      (∃ t : ℕ, t < r ∧ d[t]? = some i) := by
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [List.getElem?_append_left (lt_of_lt_of_le ht hr)]
  simp only [hiff]

private lemma vert_append_last {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (j : Fin m) (hj : j ∉ d) :
    vert w₀ ε (d ++ [j]) (d.length + 1) =
      Function.update (vert w₀ ε d d.length) j (w₀ j + sgnBool (ε j)) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    dsimp [vert]
    rw [ite_eq_left_iff]
    intro hno
    exfalso
    apply hno
    exact ⟨d.length, by omega, by simp⟩
  · simp only [Function.update_of_ne hij]
    dsimp [vert]
    have hiff : (∃ t : ℕ, t < d.length + 1 ∧ (d ++ [j])[t]? = some i) ↔
        (∃ t : ℕ, t < d.length ∧ d[t]? = some i) := by
      constructor
      · rintro ⟨t, htr, hti⟩
        by_cases htd : t < d.length
        · refine ⟨t, htd, ?_⟩
          rwa [List.getElem?_append_left htd] at hti
        · have hteq : t = d.length := by omega
          subst hteq
          simp at hti
          exact absurd hti.symm hij
      · rintro ⟨t, ht, hti⟩
        refine ⟨t, by omega, ?_⟩
        rwa [List.getElem?_append_left ht]
    simp only [hiff]

private lemma vert_cons_succ {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (j : Fin m)
    (rest : List (Fin m)) (hj : j ∉ rest) (t : ℕ) :
    vert w₀ ε (j :: rest) (t + 1) =
      vert (Function.update w₀ j (w₀ j + sgnBool (ε j))) ε rest t := by
  ext i
  by_cases hij : i = j
  · subst hij
    dsimp [vert]
    have hL : ∃ s : ℕ, s < t + 1 ∧ (i :: rest)[s]? = some i :=
      ⟨0, Nat.zero_lt_succ t, rfl⟩
    have hR : ¬ ∃ s : ℕ, s < t ∧ rest[s]? = some i :=
      fun ⟨s, _, hs⟩ => hj (List.mem_of_getElem? hs)
    rw [ite_eq_left_iff.mpr (fun h => absurd hL h),
        ite_eq_right_iff.mpr (fun h => absurd h hR), Function.update_self]
  · dsimp [vert]
    rw [Function.update_of_ne hij]
    have hiff : (∃ s : ℕ, s < t + 1 ∧ (j :: rest)[s]? = some i) ↔
        (∃ s : ℕ, s < t ∧ rest[s]? = some i) := by
      constructor
      · rintro ⟨s, hst, hsi⟩
        cases s with
        | zero => simp at hsi; exact absurd hsi.symm hij
        | succ s' => exact ⟨s', Nat.succ_lt_succ_iff.mp hst, hsi⟩
      · rintro ⟨s', hst, hsi⟩
        exact ⟨s' + 1, Nat.succ_lt_succ hst, hsi⟩
    simp only [hiff]

private lemma vert_neg {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (r : ℕ) :
    vert (-w₀) (fun i => if i ∈ d then !ε i else true) d r = -vert w₀ ε d r := by
  ext i
  dsimp [vert]
  split_ifs with h1 h2
  · simp only [sgnBool]
    cases ε i <;> simp <;> ring
  · exfalso; obtain ⟨t, _, ht⟩ := h1; exact h2 (List.mem_of_getElem? ht)
  · simp

private lemma vert_inj {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (hd : d.Nodup) : Function.Injective (fun r : Fin (d.length + 1) => vert w₀ ε d r.1) := by
  have aux : ∀ (r₁ r₂ : Fin (d.length + 1)), r₁.1 < r₂.1 →
      vert w₀ ε d r₁.1 ≠ vert w₀ ε d r₂.1 := fun r₁ r₂ hlt heq => by
    let j : Fin m := d[r₁.1]'(by omega)
    have hj1 : vert w₀ ε d r₁.1 j = w₀ j := by
      dsimp [vert]; rw [ite_eq_right_iff]
      rintro ⟨t, ht, htj⟩
      have htd : t < d.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at htj
        simp at htj
      have h1 : d[t] = d[r₁.1]'(by omega) := (List.getElem?_eq_some_iff.mp htj).2
      have hinj := List.nodup_iff_injective_getElem.mp hd
      have hteq : t = r₁.1 := by
        have := congrArg Fin.val (@hinj ⟨t, htd⟩ ⟨r₁.1, by omega⟩ h1)
        simpa using this
      omega
    have hj2 : vert w₀ ε d r₂.1 j = w₀ j + sgnBool (ε j) := by
      dsimp [vert]
      rw [ite_eq_left_iff.mpr (fun hno =>
        absurd ⟨r₁.1, hlt, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩ hno)]
    have hcon := congrFun heq j
    rw [hj1, hj2] at hcon
    have hs := sgnBool_ne_zero (ε j)
    omega
  intro r₁ r₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact aux r₁ r₂ hlt heq
  · exact aux r₂ r₁ hlt heq.symm

/-- Swap adjacent elements at index `r - 1` and `r` in a list (for `1 ≤ r < d.length`). -/
private def swapAdj {α : Type*} (d : List α) (r : ℕ) (hr2 : r < d.length) : List α :=
  (d.set (r - 1) d[r]).set r d[r - 1]

private lemma swapAdj_length {α : Type*} (d : List α) (r : ℕ) (hr2 : r < d.length) :
    (swapAdj d r hr2).length = d.length := by
  simp [swapAdj]

private lemma swapAdj_nodup {α : Type*} (d : List α) (hd : d.Nodup) (r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r < d.length) : (swapAdj d r hr2).Nodup := by
  dsimp [swapAdj]
  rw [List.nodup_iff_injective_getElem]
  intro i₀ j₀ hij
  let f : ℕ → ℕ := fun u => if u = r then r - 1 else if u = r - 1 then r else u
  have hf_lt : ∀ u < d.length, f u < d.length := fun u hu => by
    dsimp [f]; split_ifs <;> omega
  have hf_inj : ∀ u₁ u₂, f u₁ = f u₂ → u₁ = u₂ := fun u₁ u₂ h => by
    dsimp [f] at h; split_ifs at h <;> omega
  have hget : ∀ (u : ℕ) (hu : u < d.length),
      ((d.set (r - 1) d[r]).set r d[r - 1])[u]'(by simp; exact hu) =
        d[f u]'(hf_lt u hu) := fun u hu => by
    dsimp [f]
    by_cases hur : u = r
    · simp [hur]
    · rw [List.getElem_set_ne (Ne.symm hur)]
      by_cases hur1 : u = r - 1
      · simp [hur1, show r - 1 ≠ r by omega]
      · rw [List.getElem_set_ne (Ne.symm hur1)]
        simp [hur, hur1]
  have hi_lt : i₀.1 < d.length := by simpa using i₀.2
  have hj_lt : j₀.1 < d.length := by simpa using j₀.2
  have hij' : d[f i₀.1]'(hf_lt i₀.1 hi_lt) = d[f j₀.1]'(hf_lt j₀.1 hj_lt) := by
    rw [← hget i₀.1 hi_lt, ← hget j₀.1 hj_lt]
    exact hij
  have hinj := List.nodup_iff_injective_getElem.mp hd
  have hfeq : f i₀.1 = f j₀.1 := by
    have := congrArg Fin.val (@hinj ⟨f i₀.1, hf_lt i₀.1 hi_lt⟩ ⟨f j₀.1, hf_lt j₀.1 hj_lt⟩ hij')
    simpa using this
  exact Fin.ext (hf_inj i₀.1 j₀.1 hfeq)

private lemma swapAdj_mem_iff {α : Type*} (d : List α) (r : ℕ) (hr1 : 1 ≤ r)
    (hr2 : r < d.length) (x : α) : x ∈ swapAdj d r hr2 ↔ x ∈ d := by
  dsimp [swapAdj]
  constructor
  · intro hx
    rcases List.mem_or_eq_of_mem_set hx with hx1 | rfl
    · rcases List.mem_or_eq_of_mem_set hx1 with hx2 | rfl
      · exact hx2
      · exact List.getElem_mem hr2
    · exact List.getElem_mem (by omega)
  · intro hx
    rw [List.mem_iff_getElem] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases hur : u = r
    · refine ⟨r - 1, by simp; omega, ?_⟩
      rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)]
      congr 1; exact hur.symm
    · by_cases hur1 : u = r - 1
      · refine ⟨r, by simp; exact hr2, ?_⟩
        rw [List.getElem_set_self (by simp; exact hr2)]
        congr 1; exact hur1.symm
      · refine ⟨u, by simp; exact hu, ?_⟩
        rw [List.getElem_set_ne (Ne.symm hur), List.getElem_set_ne (Ne.symm hur1)]

private lemma getElem?_swapAdj {α : Type*} (d : List α) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < d.length)
    (u : ℕ) :
    (swapAdj d r hr2)[u]? =
      if u = r then some d[r - 1]
      else if u = r - 1 then some d[r]
      else d[u]? := by
  dsimp [swapAdj]
  by_cases hur : u = r
  · subst hur; rw [List.getElem?_set_self (by simp; exact hr2)]; simp
  · rw [List.getElem?_set_ne (Ne.symm hur), ite_eq_right (fun h => absurd h hur)]
    by_cases hur1 : u = r - 1
    · subst hur1; rw [List.getElem?_set_self (by omega)]; simp
    · rw [List.getElem?_set_ne (Ne.symm hur1), ite_eq_right (fun h => absurd h hur1)]

private lemma swapAdj_swapAdj {α : Type*} (d : List α) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < d.length) :
    swapAdj (swapAdj d r hr2) r (by rw [swapAdj_length]; exact hr2) = d := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_swapAdj _ r hr1 (by rw [swapAdj_length]; exact hr2) k]
  split_ifs with hkr hkr1
  · subst hkr
    rw [← List.getElem?_eq_getElem (by rw [swapAdj_length]; omega),
      getElem?_swapAdj d k hr1 hr2 (k - 1)]
    simp [show k - 1 ≠ k by omega, List.getElem?_eq_getElem hr2]
  · subst hkr1
    rw [← List.getElem?_eq_getElem (by rw [swapAdj_length]; omega),
      getElem?_swapAdj d r hr1 hr2 r]
    simp
  · rw [getElem?_swapAdj d r hr1 hr2 k]
    simp [hkr, hkr1]

private lemma vert_swapAdj {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool) (d : List (Fin m))
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < d.length) (s : ℕ) (hs : s ≠ r) :
    vert w₀ ε (swapAdj d r hr2) s = vert w₀ ε d s := by
  ext i
  dsimp [vert]
  have hget : ∀ u : ℕ, (swapAdj d r hr2)[u]? =
      if u = r then (if r < d.length then some d[r - 1] else none)
      else if u = r - 1 then (if r - 1 < d.length then some d[r] else none)
      else d[u]? := fun u => by
    dsimp [swapAdj]
    by_cases hur : u = r
    · subst hur
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_left_iff.mpr (fun h => absurd hr2 h), List.getElem?_set_self (by simp; exact hr2)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hur), List.getElem?_set_ne (Ne.symm hur)]
      by_cases hur1 : u = r - 1
      · subst hur1
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd (by omega : r - 1 < d.length) h),
            List.getElem?_set_self (by omega)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hur1), List.getElem?_set_ne (Ne.symm hur1)]
  have hiff : (∃ u : ℕ, u < s ∧ (swapAdj d r hr2)[u]? = some i) ↔
      (∃ u : ℕ, u < s ∧ d[u]? = some i) := by
    constructor
    · rintro ⟨u, hus, hui⟩
      rw [hget u] at hui
      split_ifs at hui with hu1 hu2
      · exact ⟨r - 1, by omega, List.getElem?_eq_some_iff.mpr ⟨by omega, Option.some.inj hui⟩⟩
      · exact ⟨r, by omega, List.getElem?_eq_some_iff.mpr ⟨hr2, Option.some.inj hui⟩⟩
      · exact ⟨u, hus, hui⟩
    · rintro ⟨u, hus, hui⟩
      by_cases hu1 : u = r - 1
      · refine ⟨r, by omega, ?_⟩
        rw [hget r]
        simp only [hr2, ↓reduceIte]
        have := List.getElem?_eq_some_iff.mp hui
        exact congrArg some (by simpa [hu1] using this.2)
      · by_cases hu2 : u = r
        · refine ⟨r - 1, by omega, ?_⟩
          rw [hget (r - 1)]
          simp only [show ¬ r - 1 = r by omega, show r - 1 < d.length by omega, ↓reduceIte]
          have := List.getElem?_eq_some_iff.mp hui
          exact congrArg some (by simpa [hu2] using this.2)
        · refine ⟨u, hus, ?_⟩
          rw [hget u]
          simp only [hu2, hu1, ite_false]
          exact hui
  simp only [hiff]

/-- A node in the Freund-Todd / Prescott-Su graph for Tucker's lemma on `{-N, ..., N}^m`. -/
private structure TuckerNode (m N : ℕ) (L : (Fin m → ℤ) → ℤ) where
  w₀ : Fin m → ℤ
  d : List (Fin m)
  ε : Fin m → Bool
  nodup : d.Nodup
  bounds : ∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N
  orthant : ∀ i, i ∉ d → w₀ i = 0
  ε_default : ∀ i, i ∉ d → ε i = true
  step_orthant : ∀ i ∈ d, w₀ i ≠ 0 → ε i = decide (0 < w₀ i)
  no_comp : ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v
  cover : ∀ i ∈ d, ∃ v ∈ stepVerts w₀ ε d, (L v).natAbs = i.1 + 1
  sign_compat : ∀ i ∈ d, ∀ v ∈ stepVerts w₀ ε d,
    (L v).natAbs = i.1 + 1 → ε i = decide (0 < L v)

private lemma tuckerNode_ext {m N : ℕ} {L : (Fin m → ℤ) → ℤ} {a b : TuckerNode m N L}
    (hw : a.w₀ = b.w₀) (hd : a.d = b.d) (hε : a.ε = b.ε) : a = b := by
  cases a; cases b; simp only at hw hd hε; subst hw hd hε; rfl

private instance {m N : ℕ} {L : (Fin m → ℤ) → ℤ} : DecidableEq (TuckerNode m N L) :=
  fun a b =>
    if hw : a.w₀ = b.w₀ then
      if hd : a.d = b.d then
        if hε : a.ε = b.ε then isTrue (tuckerNode_ext hw hd hε)
        else isFalse fun h => hε (congrArg TuckerNode.ε h)
      else isFalse fun h => hd (congrArg TuckerNode.d h)
    else isFalse fun h => hw (congrArg TuckerNode.w₀ h)

private instance {m N : ℕ} {L : (Fin m → ℤ) → ℤ} : Finite (TuckerNode m N L) := by
  let f : TuckerNode m N L → (Fin m → Set.Icc (-(N : ℤ)) N) ×
      Fin (m + 1) × (Fin m → Fin m) × (Fin m → Bool) := fun a =>
    (fun i => ⟨a.w₀ i, by
      have hb := a.bounds a.w₀ (mem_stepVerts_first a.w₀ a.ε a.d) i
      exact ⟨by omega, by omega⟩⟩,
     ⟨a.d.length, Nat.lt_succ_of_le (by simpa using a.nodup.length_le_card)⟩,
     fun i => if hi : i.1 < a.d.length then a.d[i.1] else i,
     a.ε)
  refine Finite.of_injective f fun a b hab => ?_
  have hw : a.w₀ = b.w₀ := funext fun i => congrArg (fun p => (p.1 i).1) hab
  have hlen : a.d.length = b.d.length := congrArg (fun p => p.2.1.1) hab
  have hd : a.d = b.d := List.ext_getElem hlen fun i h1 h2 => by
    have h := congrArg (fun p => p.2.2.1 ⟨i, lt_of_lt_of_le h1 (by simpa using a.nodup.length_le_card)⟩) hab
    dsimp [f] at h
    simpa [h1, h2] using h
  have hε : a.ε = b.ε := congrArg (fun p => p.2.2.2) hab
  exact tuckerNode_ext hw hd hε

private noncomputable instance {m N : ℕ} {L : (Fin m → ℤ) → ℤ} : Fintype (TuckerNode m N L) :=
  Fintype.ofFinite _

private def originNode {m N : ℕ} (L : (Fin m → ℤ) → ℤ) (hL0 : L 0 ≠ 0) : TuckerNode m N L where
  w₀ := 0
  d := []
  ε := fun _ => true
  nodup := List.nodup_nil
  bounds := fun v hv i => by
    obtain ⟨r, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    simp [vert]
  orthant := fun _ _ => rfl
  ε_default := fun _ _ => rfl
  step_orthant := fun i hi => by simp at hi
  no_comp := fun u hu v hv => by
    obtain ⟨r₁, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hu
    obtain ⟨r₂, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    have hr1 : r₁ = 0 := Fin.eq_zero r₁
    have hr2 : r₂ = 0 := Fin.eq_zero r₂
    subst hr1 hr2
    change L (vert 0 (fun _ => true) [] 0) ≠ -L (vert 0 (fun _ => true) [] 0)
    rw [vert_zero]
    omega
  cover := fun i hi => by simp at hi
  sign_compat := fun i hi => by simp at hi

private lemma vert_update_of_not_mem {m : ℕ} (w₀ : Fin m → ℤ) (ε : Fin m → Bool)
    (d : List (Fin m)) (j : Fin m) (hj : j ∉ d) (b : Bool) (s : ℕ) :
    vert w₀ (Function.update ε j b) d s = vert w₀ ε d s := by
  ext k; dsimp [vert]; split_ifs with h
  · obtain ⟨t, _, htk⟩ := h
    have hne : k ≠ j := fun he => hj (he ▸ List.mem_of_getElem? htk)
    simp [Function.update_of_ne hne]
  · rfl

private lemma sign_eq_of_abs_eq {m : ℕ} (L : (Fin m → ℤ) → ℤ) {u v : Fin m → ℤ} (hne : L u ≠ -L v)
    (habs : (L u).natAbs = (L v).natAbs) (h0 : (L u).natAbs ≠ 0) :
    decide (0 < L u) = decide (0 < L v) := by
  by_cases h1 : 0 < L u <;> by_cases h2 : 0 < L v <;> simp [h1, h2] <;> omega

private def mkNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (w₀' : Fin m → ℤ) (d' : List (Fin m)) (ε' : Fin m → Bool)
    (hnodup : d'.Nodup)
    (hbounds : ∀ v ∈ stepVerts w₀' ε' d', ∀ i, (v i).natAbs ≤ N)
    (horth : ∀ i, i ∉ d' → w₀' i = 0)
    (hdef : ∀ i, i ∉ d' → ε' i = true)
    (hstep : ∀ i ∈ d', w₀' i ≠ 0 → ε' i = decide (0 < w₀' i))
    (hcov : ∀ i ∈ d', ∃ v ∈ stepVerts w₀' ε' d', (L v).natAbs = i.1 + 1)
    (hsgn : ∀ i ∈ d', ∀ v ∈ stepVerts w₀' ε' d',
      (L v).natAbs = i.1 + 1 → ε' i = decide (0 < L v)) : TuckerNode m N L :=
  { w₀ := w₀', d := d', ε := ε', nodup := hnodup, bounds := hbounds,
    orthant := horth, ε_default := hdef, step_orthant := hstep,
    no_comp := fun u hu v hv => h_no_comp_step w₀' ε' d' hbounds u hu v hv,
    cover := hcov, sign_compat := hsgn }

private def upNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (a : TuckerNode m N L) (j : Fin m) (hj : j ∉ a.d)
    (r : Fin (a.d.length + 1))
    (hr : (L (vert a.w₀ a.ε a.d r.1)).natAbs = j.1 + 1) : TuckerNode m N L :=
  let vstar := vert a.w₀ a.ε a.d r.1
  let ε' : Fin m → Bool := Function.update a.ε j (decide (0 < L vstar))
  have hbounds' : ∀ v ∈ stepVerts a.w₀ ε' (a.d ++ [j]), ∀ i, (v i).natAbs ≤ N := by
    intro v hv i
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    by_cases hlast : s.1 = a.d.length + 1
    · rw [hlast, vert_append_last a.w₀ ε' a.d j hj]
      by_cases hij : i = j
      · rw [hij, Function.update_self, a.orthant j hj, zero_add, sgnBool_abs]; exact hN
      · rw [Function.update_of_ne hij, vert_update_of_not_mem a.w₀ a.ε a.d j hj]
        exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨a.d.length, by omega⟩, rfl⟩) i
    · have hs_le' : s.1 ≤ a.d.length := by have := s.2; simp at this; omega
      rw [vert_append_of_le a.w₀ ε' a.d j hs_le', vert_update_of_not_mem a.w₀ a.ε a.d j hj]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s.1, by omega⟩, rfl⟩) i
  mkNode h_no_comp_step a.w₀ (a.d ++ [j]) ε'
    (List.nodup_append.mpr ⟨a.nodup, List.nodup_singleton j,
      fun _ h1 _ h2 hxy => by simp at h2; exact hj (h2 ▸ hxy ▸ h1)⟩)
    hbounds'
    (fun i hi => a.orthant i (fun h => hi (List.mem_append_left [j] h)))
    (fun i hi => by
      have hij : i ≠ j := fun h => hi (by simp [h])
      have hi' : i ∉ a.d := fun h => hi (List.mem_append_left [j] h)
      simp [ε', Function.update_of_ne hij, a.ε_default i hi'])
    (fun i hi hne => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [ε', Function.update_of_ne hij, a.step_orthant i hi hne]
      · exact absurd (a.orthant i hj) hne)
    (fun i hi => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · obtain ⟨v, hv, hLv⟩ := a.cover i hi
        obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
        refine ⟨vert a.w₀ ε' (a.d ++ [j]) s.1,
          (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s.1, by simp⟩, rfl⟩, ?_⟩
        rwa [vert_append_of_le a.w₀ ε' a.d j (Nat.le_of_lt_succ s.2),
          vert_update_of_not_mem a.w₀ a.ε a.d j hj]
      · refine ⟨vert a.w₀ ε' (a.d ++ [i]) r.1,
          (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨r.1, by simp⟩, rfl⟩, ?_⟩
        rw [vert_append_of_le a.w₀ ε' a.d i (Nat.le_of_lt_succ r.2),
          vert_update_of_not_mem a.w₀ a.ε a.d i hj]
        exact hr)
    (fun i hi v hv hLv => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [show ε' i = a.ε i from Function.update_of_ne hij _ _]
        obtain ⟨v₀, hv₀, hLv₀⟩ := a.cover i hi
        have hcomp := a.sign_compat i hi v₀ hv₀ hLv₀
        have hv₀' : v₀ ∈ stepVerts a.w₀ ε' (a.d ++ [j]) := by
          obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv₀
          refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s.1, by simp⟩, ?_⟩
          dsimp only
          rw [vert_append_of_le a.w₀ ε' a.d j (Nat.le_of_lt_succ s.2),
            vert_update_of_not_mem a.w₀ a.ε a.d j hj]
        have hne := h_no_comp_step a.w₀ ε' (a.d ++ [j]) hbounds' v₀ hv₀' v hv
        rw [hcomp]
        exact sign_eq_of_abs_eq L hne (by omega) (by omega)
      · have hveq : vstar ∈ stepVerts a.w₀ ε' (a.d ++ [i]) := by
          refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨r.1, by simp⟩, ?_⟩
          dsimp only
          rw [vert_append_of_le a.w₀ ε' a.d i (Nat.le_of_lt_succ r.2),
            vert_update_of_not_mem a.w₀ a.ε a.d i hj]
        have hne := h_no_comp_step a.w₀ ε' (a.d ++ [i]) hbounds' vstar hveq v hv
        simp only [ε', Function.update_self]
        have habs_eq : (L vstar).natAbs = (L v).natAbs := by dsimp [vstar]; rw [hLv, hr]
        exact sign_eq_of_abs_eq L hne habs_eq (by omega))

private def dropLastNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (a : TuckerNode m N L) (d' : List (Fin m)) (j : Fin m) (hd : a.d = d' ++ [j])
    (hw : a.w₀ j = 0)
    (hcov' : ∀ i ∈ d', ∃ s : ℕ, s ≤ d'.length ∧ (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1) :
    TuckerNode m N L :=
  have hnodup' : (d' ++ [j]).Nodup := hd ▸ a.nodup
  have hnd : d'.Nodup := (List.nodup_append.mp hnodup').1
  have hj : j ∉ d' := fun h => (List.nodup_append.mp hnodup').2.2 j h j (by simp) rfl
  let ε' : Fin m → Bool := Function.update a.ε j true
  have hvert : ∀ s ≤ d'.length, vert a.w₀ ε' d' s = vert a.w₀ a.ε a.d s := by
    intro s hs
    rw [hd, vert_append_of_le a.w₀ a.ε d' j hs, vert_update_of_not_mem a.w₀ a.ε d' j hj]
  have hbounds' : ∀ v ∈ stepVerts a.w₀ ε' d', ∀ i, (v i).natAbs ≤ N := by
    intro v hv i
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    rw [hvert s.1 (Nat.le_of_lt_succ s.2)]
    exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s.1, by rw [hd]; simp⟩, rfl⟩) i
  mkNode h_no_comp_step a.w₀ d' ε' hnd hbounds'
    (fun i hi => by
      by_cases hij : i = j
      · exact hij ▸ hw
      · exact a.orthant i (fun h => hi (by rw [hd] at h; simp [hij] at h; exact h)))
    (fun i hi => by
      by_cases hij : i = j
      · simp [ε', hij]
      · simp only [ε', Function.update_of_ne hij]
        exact a.ε_default i (fun h => hi (by rw [hd] at h; simp [hij] at h; exact h)))
    (fun i hi hne => by
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [ε', Function.update_of_ne hij]
      exact a.step_orthant i (by rw [hd]; simp [hi]) hne)
    (fun i hi => by
      obtain ⟨s, hs, hLs⟩ := hcov' i hi
      refine ⟨vert a.w₀ ε' d' s, (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩, ?_⟩
      rwa [hvert s hs])
    (fun i hi v hv hLv => by
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [show ε' i = a.ε i from Function.update_of_ne hij _ _]
      obtain ⟨s, hs, hLs⟩ := hcov' i hi
      have hv₀ : vert a.w₀ a.ε a.d s ∈ stepVerts a.w₀ ε' d' := by
        refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, ?_⟩
        exact hvert s hs
      have hcomp := a.sign_compat i (by rw [hd]; simp [hi]) _
        ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by rw [hd]; simp; omega⟩, rfl⟩) hLs
      have hne := h_no_comp_step a.w₀ ε' d' hbounds' _ hv₀ v hv
      rw [hcomp]
      exact sign_eq_of_abs_eq L hne (by rw [hLs, hLv]) (by rw [hLs]; exact Nat.succ_ne_zero _))

private def shiftBackNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (a : TuckerNode m N L) (d' : List (Fin m)) (j : Fin m) (hd : a.d = d' ++ [j])
    (hw : a.w₀ j ≠ 0)
    (hcov' : ∀ i ∈ a.d, ∃ s : ℕ, s ≤ d'.length ∧ (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1) :
    TuckerNode m N L :=
  have hnodup' : (d' ++ [j]).Nodup := hd ▸ a.nodup
  have hnd_d' : d'.Nodup := (List.nodup_append.mp hnodup').1
  have hj : j ∉ d' := fun h => (List.nodup_append.mp hnodup').2.2 j h j (by simp) rfl
  let w₀' : Fin m → ℤ := Function.update a.w₀ j (a.w₀ j - sgnBool (a.ε j))
  have hvert_succ : ∀ t ≤ d'.length, vert w₀' a.ε (j :: d') (t + 1) = vert a.w₀ a.ε a.d t := by
    intro t ht
    rw [hd, vert_append_of_le a.w₀ a.ε d' j ht]
    ext i
    simp only [vert]
    by_cases hij : i = j
    · subst hij
      have h0 : ∃ s < t + 1, (i :: d')[s]? = some i := ⟨0, Nat.zero_lt_succ t, rfl⟩
      have hnot : ¬ ∃ s < t, d'[s]? = some i := fun ⟨s, _, hsi⟩ =>
        hj (List.mem_of_getElem? hsi)
      simp only [h0, ↓reduceIte, hnot, w₀', Function.update_self]
      ring
    · simp only [w₀', Function.update_of_ne hij]
      have hiff : (∃ s < t + 1, (j :: d')[s]? = some i) ↔ (∃ s < t, d'[s]? = some i) := by
        constructor
        · rintro ⟨s, hst, hsi⟩
          rcases s with _ | s
          · simp at hsi; exact absurd hsi.symm hij
          · exact ⟨s, Nat.lt_of_succ_lt_succ hst, hsi⟩
        · rintro ⟨s, hst, hsi⟩
          exact ⟨s + 1, Nat.succ_lt_succ hst, hsi⟩
      simp only [hiff]
  have h_w₀j_abs : (w₀' j).natAbs ≤ N := by
    have hstep_j := a.step_orthant j (by rw [hd]; simp) hw
    have ha_le : (a.w₀ j).natAbs ≤ N :=
      a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩) j
    dsimp [w₀', sgnBool]
    rw [Function.update_self, hstep_j]
    by_cases hpos : 0 < a.w₀ j <;> simp [hpos] at ha_le ⊢ <;> omega
  have hbounds' : ∀ v ∈ stepVerts w₀' a.ε (j :: d'), ∀ i, (v i).natAbs ≤ N := by
    intro v hv i
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    rcases s with ⟨_ | t, hs⟩
    · rw [vert_zero]
      by_cases hij : i = j
      · exact hij ▸ h_w₀j_abs
      · simp only [w₀', Function.update_of_ne hij]
        exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩) i
    · have ht : t ≤ d'.length := by simp at hs; omega
      rw [hvert_succ t ht]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨t, by rw [hd]; simp; omega⟩, rfl⟩) i
  mkNode h_no_comp_step w₀' (j :: d') a.ε (List.nodup_cons.mpr ⟨hj, hnd_d'⟩) hbounds'
    (fun i hi => by
      simp only [List.mem_cons, not_or] at hi
      simp only [w₀', Function.update_of_ne hi.1]
      exact a.orthant i (fun h => by rw [hd] at h; simp [hi.1, hi.2] at h))
    (fun i hi => by
      simp only [List.mem_cons, not_or] at hi
      exact a.ε_default i (fun h => by rw [hd] at h; simp [hi.1, hi.2] at h))
    (fun i hi hne => by
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · have hw₀'i : w₀' i = a.w₀ i - sgnBool (a.ε i) := Function.update_self _ _ _
        have hstep_i := a.step_orthant i (by rw [hd]; simp) hw
        dsimp [sgnBool] at hw₀'i
        rw [hw₀'i] at hne ⊢
        rw [hstep_i] at hne ⊢
        by_cases hpos : 0 < a.w₀ i <;> simp [hpos] at hne ⊢ <;> omega
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [w₀', Function.update_of_ne hij] at hne ⊢
        exact a.step_orthant i (by rw [hd]; simp [hi]) hne)
    (fun i hi => by
      have hi_a : i ∈ a.d := by rw [hd]; simp at hi ⊢; tauto
      obtain ⟨s, hs, hLs⟩ := hcov' i hi_a
      refine ⟨vert w₀' a.ε (j :: d') (s + 1),
        (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s + 1, by simp; omega⟩, rfl⟩, ?_⟩
      rwa [hvert_succ s hs])
    (fun i hi v hv hLv => by
      have hi_a : i ∈ a.d := by rw [hd]; simp at hi ⊢; tauto
      obtain ⟨s, hs, hLs⟩ := hcov' i hi_a
      have hv₀ : vert a.w₀ a.ε a.d s ∈ stepVerts w₀' a.ε (j :: d') := by
        refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s + 1, by simp; omega⟩, ?_⟩
        exact hvert_succ s hs
      have hcomp := a.sign_compat i hi_a _
        ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by rw [hd]; simp; omega⟩, rfl⟩) hLs
      have hne := h_no_comp_step w₀' a.ε (j :: d') hbounds' _ hv₀ v hv
      rw [hcomp]
      exact sign_eq_of_abs_eq L hne (by rw [hLs, hLv]) (by rw [hLs]; exact Nat.succ_ne_zero _))

private def shiftFwdNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (a : TuckerNode m N L) (j₀ : Fin m) (d' : List (Fin m)) (hd : a.d = j₀ :: d')
    (hlt : ((vert a.w₀ a.ε a.d 1) j₀).natAbs < N)
    (hcov' : ∀ i ∈ a.d, ∃ s : ℕ, 1 ≤ s ∧ s ≤ a.d.length ∧ (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1) :
    TuckerNode m N L :=
  have hnodup' : (j₀ :: d').Nodup := hd ▸ a.nodup
  have hnd_d' : d'.Nodup := (List.nodup_cons.mp hnodup').2
  have hj₀ : j₀ ∉ d' := (List.nodup_cons.mp hnodup').1
  let w₁j₀ : ℤ := a.w₀ j₀ + sgnBool (a.ε j₀)
  have hw₁_eq : (vert a.w₀ a.ε a.d 1) j₀ = w₁j₀ := by
    rw [hd]; simp [vert, w₁j₀]
  let w₀' : Fin m → ℤ := Function.update a.w₀ j₀ w₁j₀
  have hvert_le : ∀ t ≤ d'.length, vert w₀' a.ε (d' ++ [j₀]) t = vert a.w₀ a.ε a.d (t + 1) := by
    intro t ht
    rw [vert_append_of_le w₀' a.ε d' j₀ ht, hd]
    ext i
    simp only [vert]
    by_cases hij : i = j₀
    · subst hij
      have h0 : ∃ s < t + 1, (i :: d')[s]? = some i := ⟨0, Nat.zero_lt_succ t, rfl⟩
      have hnot : ¬ ∃ s < t, d'[s]? = some i := fun ⟨s, _, hsi⟩ =>
        hj₀ (List.mem_of_getElem? hsi)
      simp only [hnot, ↓reduceIte, h0, w₀', Function.update_self, w₁j₀]
    · simp only [w₀', Function.update_of_ne hij]
      have hiff : (∃ s < t, d'[s]? = some i) ↔ (∃ s < t + 1, (j₀ :: d')[s]? = some i) := by
        constructor
        · rintro ⟨s, hst, hsi⟩
          exact ⟨s + 1, Nat.succ_lt_succ hst, hsi⟩
        · rintro ⟨s, hst, hsi⟩
          rcases s with _ | s
          · simp at hsi; exact absurd hsi.symm hij
          · exact ⟨s, Nat.lt_of_succ_lt_succ hst, hsi⟩
      simp only [hiff]
  have h_last : ∀ i, (vert w₀' a.ε (d' ++ [j₀]) (d'.length + 1) i).natAbs ≤ N := by
    intro i
    rw [vert_append_last w₀' a.ε d' j₀ hj₀]
    by_cases hij : i = j₀
    · subst hij
      simp only [w₀', Function.update_self]
      rw [hw₁_eq] at hlt
      have := sgnBool_abs (a.ε i)
      omega
    · simp only [w₀', Function.update_of_ne hij]
      have heq_len : d'.length + 1 = a.d.length := by rw [hd]; simp
      have h_i : vert w₀' a.ε d' d'.length i = vert a.w₀ a.ε a.d a.d.length i := by
        have hv := congrFun (hvert_le d'.length (le_refl _)) i
        rw [vert_append_of_le w₀' a.ε d' j₀ (le_refl _)] at hv
        rw [hv, heq_len]
      rw [h_i]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨a.d.length, Nat.lt_succ_self _⟩, rfl⟩) i
  have hbounds' : ∀ v ∈ stepVerts w₀' a.ε (d' ++ [j₀]), ∀ i, (v i).natAbs ≤ N := by
    intro v hv i
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    by_cases hlast : s.1 = d'.length + 1
    · rw [hlast]; exact h_last i
    · have hs_le : s.1 ≤ d'.length := by have := s.2; simp at this; omega
      rw [hvert_le s.1 hs_le]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s.1 + 1, by rw [hd]; simp; omega⟩, rfl⟩) i
  mkNode h_no_comp_step w₀' (d' ++ [j₀]) a.ε
    (List.nodup_append.mpr ⟨hnd_d', List.nodup_singleton j₀,
      fun _ h1 _ h2 hxy => by simp at h2; exact hj₀ (h2 ▸ hxy ▸ h1)⟩)
    hbounds'
    (fun i hi => by
      have hij : i ≠ j₀ := fun h => hi (by simp [h])
      simp only [w₀', Function.update_of_ne hij]
      exact a.orthant i (fun h => hi (by rw [hd] at h; simp at h ⊢; tauto)))
    (fun i hi => a.ε_default i (fun h => hi (by rw [hd] at h; simp at h ⊢; tauto)))
    (fun i hi hne => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have hij : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
        simp only [w₀', Function.update_of_ne hij] at hne ⊢
        exact a.step_orthant i (by rw [hd]; simp [hi]) hne
      · dsimp [w₀', w₁j₀] at hne ⊢
        simp only [Function.update_self] at hne ⊢
        by_cases hw0 : a.w₀ i = 0
        · simp only [sgnBool, hw0, zero_add]; cases a.ε i <;> simp
        · have hstep := a.step_orthant i (by rw [hd]; simp) hw0
          dsimp [sgnBool]; rw [hstep]
          by_cases hpos : 0 < a.w₀ i <;> simp [hpos] <;> omega)
    (fun i hi => by
      have hi_a : i ∈ a.d := by rw [hd]; simp at hi ⊢; tauto
      obtain ⟨s, hs1, hs2, hLs⟩ := hcov' i hi_a
      have hs_le : s - 1 ≤ d'.length := by rw [hd] at hs2; simp at hs2; omega
      refine ⟨vert w₀' a.ε (d' ++ [j₀]) (s - 1),
        (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s - 1, by simp; omega⟩, rfl⟩, ?_⟩
      rw [hvert_le (s - 1) hs_le, show s - 1 + 1 = s by omega]
      exact hLs)
    (fun i hi v hv hLv => by
      have hi_a : i ∈ a.d := by rw [hd]; simp at hi ⊢; tauto
      obtain ⟨s, hs1, hs2, hLs⟩ := hcov' i hi_a
      have hs_le : s - 1 ≤ d'.length := by rw [hd] at hs2; simp at hs2; omega
      have hv₀ : vert a.w₀ a.ε a.d s ∈ stepVerts w₀' a.ε (d' ++ [j₀]) := by
        refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s - 1, by simp; omega⟩, ?_⟩
        rw [hvert_le (s - 1) hs_le, show s - 1 + 1 = s by omega]
      have hcomp := a.sign_compat i hi_a _
        ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩) hLs
      have hne := h_no_comp_step w₀' a.ε (d' ++ [j₀]) hbounds' _ hv₀ v hv
      rw [hcomp]
      exact sign_eq_of_abs_eq L hne (by rw [hLs, hLv]) (by rw [hLs]; exact Nat.succ_ne_zero _))

private def negNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (j₀ : Fin m) (d' : List (Fin m)) (hd : a.d = j₀ :: d')
    (heq : ((vert a.w₀ a.ε a.d 1) j₀).natAbs = N)
    (hcov' : ∀ i ∈ a.d, ∃ s : ℕ, 1 ≤ s ∧ s ≤ a.d.length ∧ (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1) :
    TuckerNode m N L :=
  let ε' : Fin m → Bool := fun i => if i ∈ a.d then !a.ε i else true
  have hvert_pos : ∀ s, 1 ≤ s → vert (-a.w₀) ε' a.d s = -vert a.w₀ a.ε a.d s := by
    intro s hs
    ext i
    simp only [vert, Pi.neg_apply]
    by_cases hmem : ∃ t < s, a.d[t]? = some i
    · have hi_d : i ∈ a.d := by obtain ⟨t, _, ht⟩ := hmem; exact List.mem_of_getElem? ht
      simp only [hmem, ↓reduceIte, ε', hi_d]
      cases a.ε i <;> simp [sgnBool] <;> ring
    · simp only [hmem, ↓reduceIte]
  have hbounds' : ∀ v ∈ stepVerts (-a.w₀) ε' a.d, ∀ i, (v i).natAbs ≤ N := by
    intro v hv i
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    rcases s with ⟨_ | t, hs⟩
    · rw [vert_zero, Pi.neg_apply, Int.natAbs_neg]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩) i
    · rw [hvert_pos (t + 1) (Nat.succ_pos t), Pi.neg_apply, Int.natAbs_neg]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨t + 1, hs⟩, rfl⟩) i
  have hbdry : ∀ s, 1 ≤ s → s ≤ a.d.length → ((vert a.w₀ a.ε a.d s) j₀).natAbs = N := by
    intro s hs1 _
    have h1 : (vert a.w₀ a.ε a.d 1) j₀ = vert a.w₀ a.ε a.d s j₀ := by
      rw [hd]
      simp only [vert]
      have h0_1 : ∃ t < 1, (j₀ :: d')[t]? = some j₀ := ⟨0, Nat.one_pos, rfl⟩
      have h0_s : ∃ t < s, (j₀ :: d')[t]? = some j₀ := ⟨0, hs1, rfl⟩
      simp [h0_s]
    rwa [← h1]
  mkNode h_no_comp_step (-a.w₀) a.d ε' a.nodup hbounds'
    (fun i hi => by simp [a.orthant i hi])
    (fun i hi => by simp [ε', hi])
    (fun i hi hne => by
      simp only [Pi.neg_apply, neg_ne_zero] at hne
      simp only [ε', hi, ↓reduceIte, a.step_orthant i hi hne]
      have hne' : a.w₀ i ≠ 0 := hne
      by_cases hpos : 0 < a.w₀ i <;> simp [hpos] <;> omega)
    (fun i hi => by
      obtain ⟨s, hs1, hs2, hLs⟩ := hcov' i hi
      refine ⟨vert (-a.w₀) ε' a.d s, (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩, ?_⟩
      rw [hvert_pos s hs1]
      have ha_b := a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩)
      rw [hL_odd _ ha_b ⟨j₀, hbdry s hs1 hs2⟩, Int.natAbs_neg, hLs])
    (fun i hi v hv hLv => by
      obtain ⟨s, hs1, hs2, hLs⟩ := hcov' i hi
      have ha_b := a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩)
      have hL_neg := hL_odd _ ha_b ⟨j₀, hbdry s hs1 hs2⟩
      have hv₀ : -vert a.w₀ a.ε a.d s ∈ stepVerts (-a.w₀) ε' a.d := by
        refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, ?_⟩
        exact hvert_pos s hs1
      have hcomp := a.sign_compat i hi _
        ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩) hLs
      have hne := h_no_comp_step (-a.w₀) ε' a.d hbounds' _ hv₀ v hv
      have hε : ε' i = decide (0 < L (-vert a.w₀ a.ε a.d s)) := by
        simp only [ε', hi, ↓reduceIte, hcomp, hL_neg]
        have hL0 : L (vert a.w₀ a.ε a.d s) ≠ 0 := by omega
        by_cases hpos : 0 < L (vert a.w₀ a.ε a.d s) <;> simp [hpos] <;> omega
      rw [hε]
      exact sign_eq_of_abs_eq L hne (by rw [hL_neg, Int.natAbs_neg, hLs, hLv]) (by
        rw [hL_neg, Int.natAbs_neg, hLs]; exact Nat.succ_ne_zero _))

private def swapNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (a : TuckerNode m N L) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < a.d.length)
    (hcov' : ∀ i ∈ a.d, ∃ s : ℕ, s ≤ a.d.length ∧ s ≠ r ∧ (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1) :
    TuckerNode m N L :=
  let d' := swapAdj a.d r hr2
  have hlen : d'.length = a.d.length := swapAdj_length a.d r hr2
  have hmem : ∀ i, i ∈ d' ↔ i ∈ a.d := swapAdj_mem_iff a.d r hr1 hr2
  have hbounds' : ∀ v ∈ stepVerts a.w₀ a.ε d', ∀ i, (v i).natAbs ≤ N := by
    intro v hv i
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    by_cases hsr : s.1 = r
    · rw [hsr]
      -- Wait: at s = r, `vert a.w₀ a.ε d' r` differs from `vert a.w₀ a.ε a.d r` at coords `a.d[r-1]` and `a.d[r]`,
      -- both of which are stepped in `a.d` (so in `[-N, N]` by `a.bounds` at `a.d.length` and `0`)!
      have h0 := a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩) i
      have hL := a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨a.d.length, Nat.lt_succ_self _⟩, rfl⟩) i
      by_cases h_ex : ∃ t < r, d'[t]? = some i
      · by_cases h_ex_a : ∃ t < a.d.length, a.d[t]? = some i
        · simp only [vert, h_ex, h_ex_a, ↓reduceIte] at hL ⊢; exact hL
        · exfalso; apply h_ex_a
          obtain ⟨t, _, ht⟩ := h_ex
          have hi_d : i ∈ a.d := (hmem i).mp (List.mem_of_getElem? ht)
          obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hi_d
          exact ⟨u, hu, List.getElem?_eq_getElem hu⟩
      · simp only [vert, h_ex, ↓reduceIte] at h0 ⊢; exact h0
    · rw [vert_swapAdj a.w₀ a.ε a.d r hr1 hr2 s.1 hsr]
      exact a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s.1, by omega⟩, rfl⟩) i
  mkNode h_no_comp_step a.w₀ d' a.ε (swapAdj_nodup a.d a.nodup r hr1 hr2) hbounds'
    (fun i hi => a.orthant i (fun h => hi ((hmem i).mpr h)))
    (fun i hi => a.ε_default i (fun h => hi ((hmem i).mpr h)))
    (fun i hi => a.step_orthant i ((hmem i).mp hi))
    (fun i hi => by
      obtain ⟨s, hs, hne, hLs⟩ := hcov' i ((hmem i).mp hi)
      refine ⟨vert a.w₀ a.ε d' s, (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩, ?_⟩
      rwa [vert_swapAdj a.w₀ a.ε a.d r hr1 hr2 s hne])
    (fun i hi v hv hLv => by
      have hi_a := (hmem i).mp hi
      obtain ⟨s, hs, hne_r, hLs⟩ := hcov' i hi_a
      have hv₀ : vert a.w₀ a.ε a.d s ∈ stepVerts a.w₀ a.ε d' := by
        refine (mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, ?_⟩
        exact vert_swapAdj a.w₀ a.ε a.d r hr1 hr2 s hne_r
      have hcomp := a.sign_compat i hi_a _
        ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨s, by omega⟩, rfl⟩) hLs
      have hne := h_no_comp_step a.w₀ a.ε d' hbounds' _ hv₀ v hv
      rw [hcomp]
      exact sign_eq_of_abs_eq L hne (by rw [hLs, hLv]) (by rw [hLs]; exact Nat.succ_ne_zero _))

private def isSide {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (a : TuckerNode m N L)
    (r : Fin (a.d.length + 1)) : Prop :=
  ∀ i ∈ a.d, ∃ s : Fin (a.d.length + 1), s ≠ r ∧ (L (vert a.w₀ a.ε a.d s.1)).natAbs = i.1 + 1

private instance {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (a : TuckerNode m N L) :
    DecidablePred (isSide a) :=
  fun r => inferInstanceAs (Decidable (∀ i ∈ a.d, ∃ s : Fin (a.d.length + 1),
    s ≠ r ∧ (L (vert a.w₀ a.ε a.d s.1)).natAbs = i.1 + 1))

private def isExtra {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (a : TuckerNode m N L)
    (r : Fin (a.d.length + 1)) : Prop :=
  ∀ i ∈ a.d, (L (vert a.w₀ a.ε a.d r.1)).natAbs ≠ i.1 + 1

private instance {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (a : TuckerNode m N L) :
    DecidablePred (isExtra a) :=
  fun r => inferInstanceAs (Decidable (∀ i ∈ a.d, (L (vert a.w₀ a.ε a.d r.1)).natAbs ≠ i.1 + 1))

private noncomputable def sideNode {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (hne : a.d ≠ []) (r : Fin (a.d.length + 1)) (hr : isSide a r) :
    TuckerNode m N L :=
  if hlast : r.1 = a.d.length then
    let d' := a.d.dropLast
    let j := a.d.getLast hne
    have hd : a.d = d' ++ [j] := (List.dropLast_append_getLast hne).symm
    have hlen : d'.length + 1 = a.d.length := by
      have := congrArg List.length hd; simp at this; omega
    have hcov_all : ∀ i ∈ a.d, ∃ s : ℕ, s ≤ d'.length ∧
        (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
      intro i hi
      obtain ⟨s, hs_ne, hLs⟩ := hr i hi
      have hs_lt : s.1 ≠ r.1 := fun h => hs_ne (Fin.ext h)
      exact ⟨s.1, by have := s.2; omega, hLs⟩
    if hw : a.w₀ j = 0 then
      dropLastNode h_no_comp_step a d' j hd hw (fun i hi => hcov_all i (by rw [hd]; simp [hi]))
    else
      shiftBackNode h_no_comp_step a d' j hd hw hcov_all
  else if hzero : r.1 = 0 then
    let j₀ := a.d.head hne
    let d' := a.d.tail
    have hd : a.d = j₀ :: d' := (List.cons_head_tail hne).symm
    have hcov_all : ∀ i ∈ a.d, ∃ s : ℕ, 1 ≤ s ∧ s ≤ a.d.length ∧
        (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
      intro i hi
      obtain ⟨s, hs_ne, hLs⟩ := hr i hi
      have hs_ne0 : s.1 ≠ 0 := fun h => hs_ne (Fin.ext (by omega))
      exact ⟨s.1, by omega, Nat.le_of_lt_succ s.2, hLs⟩
    if hlt : ((vert a.w₀ a.ε a.d 1) j₀).natAbs < N then
      shiftFwdNode h_no_comp_step a j₀ d' hd hlt hcov_all
    else
      have hle : ((vert a.w₀ a.ε a.d 1) j₀).natAbs ≤ N :=
        a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨1, by
          have := List.length_pos_of_ne_nil hne; omega⟩, rfl⟩) j₀
      negNode h_no_comp_step hL_odd a j₀ d' hd (by omega) hcov_all
  else
    have hcov_all : ∀ i ∈ a.d, ∃ s : ℕ, s ≤ a.d.length ∧ s ≠ r.1 ∧
        (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
      intro i hi
      obtain ⟨s, hs_ne, hLs⟩ := hr i hi
      exact ⟨s.1, Nat.le_of_lt_succ s.2, fun h => hs_ne (Fin.ext h), hLs⟩
    swapNode h_no_comp_step a r.1 (by omega) (by have := r.2; omega) hcov_all

private lemma sideNode_ne_self {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (hne : a.d ≠ []) (r : Fin (a.d.length + 1)) (hr : isSide a r) :
    sideNode h_no_comp_step hL_odd a hne r hr ≠ a := by
  intro heq
  dsimp [sideNode] at heq
  split_ifs at heq with hlast hw hzero hlt
  · have hlen := congrArg (fun x => x.d.length) heq
    simp [dropLastNode, mkNode, List.length_dropLast] at hlen
    have := List.length_pos_of_ne_nil hne; omega
  · have hw0 := congrArg (fun x => x.w₀ (a.d.getLast hne)) heq
    simp [shiftBackNode, mkNode, sgnBool] at hw0
    split_ifs at hw0; simp at hw0
  · have hw0 := congrArg (fun x => x.w₀ (a.d.head hne)) heq
    simp [shiftFwdNode, mkNode, sgnBool] at hw0
    split_ifs at hw0; simp at hw0
  · have hε := congrArg (fun x => x.ε (a.d.head hne)) heq
    simp [negNode, mkNode, List.head_mem hne] at hε
  · have hr1 : 1 ≤ r.1 := by omega
    have hr2 : r.1 < a.d.length := by have := r.2; omega
    have hd_eq := congrArg (fun x => x.d) heq
    simp only [swapNode, mkNode] at hd_eq
    have hget := congrArg (fun l => l[r.1 - 1]?) hd_eq
    dsimp [swapAdj] at hget
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)] at hget
    have hinj := List.nodup_iff_injective_getElem.mp a.nodup
    have hidx := congrArg Fin.val (@hinj ⟨r.1, hr2⟩ ⟨r.1 - 1, by omega⟩ (Option.some.inj hget))
    simp at hidx; omega

private lemma sideNode_inj_aux {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (hne : a.d ≠ []) (r₁ r₂ : Fin (a.d.length + 1))
    (hr₁ : isSide a r₁) (hr₂ : isSide a r₂) (hlt_r : r₁.1 < r₂.1) :
    sideNode h_no_comp_step hL_odd a hne r₁ hr₁ ≠ sideNode h_no_comp_step hL_odd a hne r₂ hr₂ := by
  intro heq
  dsimp [sideNode] at heq
  have hr₁_ne_last : r₁.1 ≠ a.d.length := by have := r₂.2; omega
  have hr₂_ne_zero : r₂.1 ≠ 0 := by omega
  simp only [hr₁_ne_last, hr₂_ne_zero, ↓reduceDIte] at heq
  split_ifs at heq with hzero₁ hlt₁ hlast₂ hw₂ hlt₂
  · -- r₁ = 0 (shiftFwd), r₂ = length (dropLast)
    have hlen := congrArg (fun x => x.d.length) heq
    simp [shiftFwdNode, dropLastNode, mkNode, List.length_dropLast] at hlen
  · -- r₁ = 0 (shiftFwd), r₂ = length (shiftBack)
    have hw_j0 := congrArg (fun x => x.w₀ (a.d.head hne)) heq
    by_cases hlen1 : a.d.length = 1
    · have hget_eq : a.d.head hne = a.d.getLast hne := by
        rw [List.head_eq_getElem hne, List.getLast_eq_getElem hne]
        congr 1; omega
      simp only [shiftFwdNode, shiftBackNode, mkNode, hget_eq, Function.update_self] at hw_j0
      dsimp [sgnBool] at hw_j0
      split_ifs at hw_j0 <;> omega
    · have hne_hj : a.d.head hne ≠ a.d.getLast hne := by
        have hlen2 : 2 ≤ a.d.length := by have := List.length_pos_of_ne_nil hne; omega
        rw [List.head_eq_getElem hne, List.getLast_eq_getElem hne]
        intro h
        have hinj := List.nodup_iff_injective_getElem.mp a.nodup
        have hidx := congrArg Fin.val (@hinj ⟨0, by omega⟩ ⟨a.d.length - 1, by omega⟩ h)
        simp at hidx; omega
      simp only [shiftFwdNode, shiftBackNode, mkNode, Function.update_self,
        Function.update_of_ne hne_hj] at hw_j0
      dsimp [sgnBool] at hw_j0
      split_ifs at hw_j0 <;> omega
  · -- r₁ = 0 (shiftFwd), 1 ≤ r₂ < length (swapNode)
    have hw_j0 := congrArg (fun x => x.w₀ (a.d.head hne)) heq
    simp [shiftFwdNode, swapNode, mkNode, sgnBool] at hw_j0
    split_ifs at hw_j0; omega
  · -- r₁ = 0 (negNode), r₂ = length (dropLast)
    have hlen := congrArg (fun x => x.d.length) heq
    simp [negNode, dropLastNode, mkNode, List.length_dropLast] at hlen
    have := List.length_pos_of_ne_nil hne; omega
  · -- r₁ = 0 (negNode), r₂ = length (shiftBack)
    have hε := congrArg (fun x => x.ε (a.d.head hne)) heq
    simp [negNode, shiftBackNode, mkNode, List.head_mem hne] at hε
  · -- r₁ = 0 (negNode), 1 ≤ r₂ < length (swapNode)
    have hε := congrArg (fun x => x.ε (a.d.head hne)) heq
    simp [negNode, swapNode, mkNode, List.head_mem hne] at hε
  · -- 1 ≤ r₁ < length (swapNode), r₂ = length (dropLast)
    have hlen := congrArg (fun x => x.d.length) heq
    simp [swapNode, dropLastNode, mkNode, swapAdj_length] at hlen
    have := List.length_pos_of_ne_nil hne; omega
  · -- 1 ≤ r₁ < length (swapNode), r₂ = length (shiftBack)
    have hw0 := congrArg (fun x => x.w₀ (a.d.getLast hne)) heq
    simp [swapNode, shiftBackNode, mkNode, sgnBool] at hw0
    split_ifs at hw0; omega; omega
  · -- both swapNode with 1 ≤ r₁ < r₂ < length
    have hr1 : 1 ≤ r₁.1 := by omega
    have hr2 : r₂.1 < a.d.length := by have := r₂.2; omega
    have hd_eq := congrArg (fun x => x.d) heq
    simp only [swapNode, mkNode] at hd_eq
    have hget := congrArg (fun l => l[r₁.1 - 1]?) hd_eq
    dsimp [swapAdj] at hget
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)] at hget
    have hinj := List.nodup_iff_injective_getElem.mp a.nodup
    have hidx := congrArg Fin.val (@hinj ⟨r₁.1, by omega⟩ ⟨r₁.1 - 1, by omega⟩ (Option.some.inj hget))
    simp at hidx; omega

private lemma sideNode_inj {m N : ℕ} {L : (Fin m → ℤ) → ℤ}
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (hne : a.d ≠ []) (r₁ r₂ : Fin (a.d.length + 1))
    (hr₁ : isSide a r₁) (hr₂ : isSide a r₂) (hneq : r₁ ≠ r₂) :
    sideNode h_no_comp_step hL_odd a hne r₁ hr₁ ≠ sideNode h_no_comp_step hL_odd a hne r₂ hr₂ := by
  rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
  · exact sideNode_inj_aux h_no_comp_step hL_odd a hne r₁ r₂ hr₁ hr₂ hlt
  · exact absurd (Fin.ext heq) hneq
  · exact (sideNode_inj_aux h_no_comp_step hL_odd a hne r₂ r₁ hr₂ hr₁ hgt).symm

private noncomputable def upNodeOfExtra {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (a : TuckerNode m N L) (r : Fin (a.d.length + 1)) (hex : isExtra a r) : TuckerNode m N L :=
  let v := vert a.w₀ a.ε a.d r.1
  have hv_mem : v ∈ stepVerts a.w₀ a.ε a.d := (mem_stepVerts_iff _ _ _ _).mpr ⟨r, rfl⟩
  have hLv := hL_range v (a.bounds v hv_mem)
  let j : Fin m := ⟨(L v).natAbs - 1, by
    have hpos : 0 < (L v).natAbs := Int.natAbs_pos.mpr hLv.1
    omega⟩
  have hj_val : (L v).natAbs = j.1 + 1 := by
    dsimp [j]; have hpos : 0 < (L v).natAbs := Int.natAbs_pos.mpr hLv.1; omega
  have hj_nmem : j ∉ a.d := fun hj => hex j hj hj_val
  upNode hN h_no_comp_step a j hj_nmem r hj_val

private noncomputable def nextNodes {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) : Finset (TuckerNode m N L) :=
  let sideSet : Finset (TuckerNode m N L) :=
    if hne : a.d = [] then ∅
    else (Finset.univ.filter (isSide a)).attach.image
      (fun r => sideNode h_no_comp_step hL_odd a hne r.1 (Finset.mem_filter.mp r.2).2)
  let upSet : Finset (TuckerNode m N L) :=
    (Finset.univ.filter (isExtra a)).attach.image
      (fun r => upNodeOfExtra hN hL_range h_no_comp_step a r.1 (Finset.mem_filter.mp r.2).2)
  sideSet ∪ upSet

private lemma mem_nextNodes_up {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (j : Fin m) (hj : j ∉ a.d) (r : Fin (a.d.length + 1))
    (hr : (L (vert a.w₀ a.ε a.d r.1)).natAbs = j.1 + 1) :
    upNode hN h_no_comp_step a j hj r hr ∈ nextNodes hN hL_range h_no_comp_step hL_odd a := by
  have hex : isExtra a r := by
    intro i hi hLi
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    have h1 : i.1 = j.1 := by omega
    exact hne (Fin.ext h1)
  dsimp only [nextNodes]
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
  refine ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩⟩, Finset.mem_attach _ _, ?_⟩
  have hj_eq : (⟨(L (vert a.w₀ a.ε a.d r.1)).natAbs - 1, by
      have hpos : 0 < (L (vert a.w₀ a.ε a.d r.1)).natAbs :=
        Int.natAbs_pos.mpr (hL_range _ (a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨r, rfl⟩))).1
      omega⟩ : Fin m) = j := Fin.ext (by simp [hr])
  apply tuckerNode_ext <;> simp only [upNodeOfExtra, upNode, mkNode] <;> rw [hj_eq]

private lemma mem_nextNodes_side {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) (hne : a.d ≠ []) (r : Fin (a.d.length + 1)) (hr : isSide a r) :
    sideNode h_no_comp_step hL_odd a hne r hr ∈ nextNodes hN hL_range h_no_comp_step hL_odd a := by
  refine Finset.mem_union_left _ ?_
  rw [dite_eq_right (fun h => absurd h hne)]
  exact Finset.mem_image.mpr ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩,
    Finset.mem_attach _ _, rfl⟩

private lemma nextNodes_ne_self {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) :
    a ∉ nextNodes hN hL_range h_no_comp_step hL_odd a := by
  intro hmem
  dsimp only [nextNodes] at hmem
  rcases Finset.mem_union.mp hmem with hside | hup
  · split_ifs at hside with hne
    · exact absurd hside (Finset.notMem_empty _)
    · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hside
      exact sideNode_ne_self h_no_comp_step hL_odd a hne r.1 (Finset.mem_filter.mp r.2).2 heq
  · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hup
    have hlen := congrArg (fun x => x.d.length) heq
    simp [upNodeOfExtra, upNode, mkNode] at hlen

private lemma nextNodes_card {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    (a : TuckerNode m N L) :
    (nextNodes hN hL_range h_no_comp_step hL_odd a).card = if a.d = [] then 1 else 2 := by
  let S : Fin m → Finset (Fin (a.d.length + 1)) := fun i =>
    Finset.univ.filter (fun s => (L (vert a.w₀ a.ε a.d s.1)).natAbs = i.1 + 1)
  have hS_ne : ∀ i ∈ a.d.toFinset, (S i).Nonempty := by
    intro i hi
    obtain ⟨v, hv, hLv⟩ := a.cover i (List.mem_toFinset.mp hi)
    obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLv⟩⟩
  have hS_disj : Set.Pairwise (↑a.d.toFinset) (fun i₁ i₂ => Disjoint (S i₁) (S i₂)) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [S, Finset.mem_filter] at hs₁ hs₂
    exact hne (Fin.ext (by omega))
  let U : Finset (Fin (a.d.length + 1)) := a.d.toFinset.biUnion S
  have hU_card : U.card = ∑ i ∈ a.d.toFinset, (S i).card := Finset.card_biUnion hS_disj
  have h_ge : a.d.length ≤ U.card := by
    calc a.d.length = a.d.toFinset.card := (List.toFinset_card_of_nodup a.nodup).symm
      _ = ∑ _i ∈ a.d.toFinset, 1 := by simp
      _ ≤ ∑ i ∈ a.d.toFinset, (S i).card := Finset.sum_le_sum (fun i hi =>
        Finset.Nonempty.card_pos (hS_ne i hi))
      _ = U.card := hU_card.symm
  have h_le : U.card ≤ a.d.length + 1 := by
    calc U.card ≤ (Finset.univ : Finset (Fin (a.d.length + 1))).card := Finset.card_le_univ U
      _ = a.d.length + 1 := Finset.card_fin _
  have h_extra_iff : ∀ r, isExtra a r ↔ r ∉ U := by
    intro r
    simp only [isExtra, U, Finset.mem_biUnion, List.mem_toFinset, S, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
  have h_side_iff : ∀ r, isSide a r ↔ ∀ i ∈ a.d.toFinset, ∃ s ∈ S i, s ≠ r := by
    intro r
    simp only [isSide, List.mem_toFinset, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi; obtain ⟨s, hs1, hs2⟩ := h i hi; exact ⟨s, hs2, hs1⟩
    · intro h i hi; obtain ⟨s, hs1, hs2⟩ := h i hi; exact ⟨s, hs2, hs1⟩
  have h_disj_sets : ∀ hne : a.d ≠ [], Disjoint
      ((Finset.univ.filter (isSide a)).attach.image
        (fun r => sideNode h_no_comp_step hL_odd a hne r.1 (Finset.mem_filter.mp r.2).2))
      ((Finset.univ.filter (isExtra a)).attach.image
        (fun r => upNodeOfExtra hN hL_range h_no_comp_step a r.1 (Finset.mem_filter.mp r.2).2)) := by
    intro hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hx2
    have hlen := congrArg (fun z => z.d.length) heq
    have hlen1 : (sideNode h_no_comp_step hL_odd a hne r₁.1 (Finset.mem_filter.mp r₁.2).2).d.length ≤
        a.d.length := by
      unfold sideNode
      by_cases hlast : r₁.1.1 = a.d.length
      · simp only [hlast, ↓reduceDIte]
        by_cases hw : a.w₀ (a.d.getLast hne) = 0
        · simp [hw, dropLastNode, mkNode]
        · simp [hw, shiftBackNode, mkNode]
          have := List.length_pos_of_ne_nil hne; omega
      · simp only [hlast, ↓reduceDIte]
        by_cases hzero : r₁.1.1 = 0
        · simp only [hzero, ↓reduceDIte]
          by_cases hlt : ((vert a.w₀ a.ε a.d 1) (a.d.head hne)).natAbs < N
          · simp [hlt, shiftFwdNode, mkNode]
            have := List.length_pos_of_ne_nil hne; omega
          · simp [hlt, negNode, mkNode]
        · simp [hzero, swapNode, mkNode, swapAdj_length]
    have hlen2 : (upNodeOfExtra hN hL_range h_no_comp_step a r₂.1
        (Finset.mem_filter.mp r₂.2).2).d.length = a.d.length + 1 := by
      simp [upNodeOfExtra, upNode, mkNode]
    omega
  have h_up_injOn_aux : ∀ (hcard : (Finset.univ.filter (isExtra a)).card = 1), Set.InjOn
      (fun r : {x // x ∈ Finset.univ.filter (isExtra a)} =>
        upNodeOfExtra hN hL_range h_no_comp_step a r.1 (Finset.mem_filter.mp r.2).2)
      (Finset.univ.filter (isExtra a)).attach := by
    intro hcard r₁ _ r₂ _ _
    rw [Finset.card_eq_one] at hcard
    obtain ⟨x, hx⟩ := hcard
    apply Subtype.ext
    have hr1 := r₁.2; have hr2 := r₂.2
    simp only [hx, Finset.mem_singleton] at hr1 hr2
    exact hr1.trans hr2.symm
  rcases Nat.le_or_eq_of_le_succ (by omega : U.card ≤ a.d.length + 1) with hU_le | hU_eq
  · have hU_exact : U.card = a.d.length := by omega
    have hS_one : ∀ i ∈ a.d.toFinset, (S i).card = 1 := by
      have hsum_eq : ∑ i ∈ a.d.toFinset, (S i).card = ∑ _i ∈ a.d.toFinset, 1 := by
        rw [← hU_card, hU_exact, Finset.sum_const, smul_eq_mul, mul_one,
          List.toFinset_card_of_nodup a.nodup]
      intro i hi
      exact (Finset.sum_eq_sum_iff_of_le (fun j hj => Finset.Nonempty.card_pos (hS_ne j hj))).mp
        hsum_eq.symm i hi |>.symm
    have h_ex_card : (Finset.univ.filter (isExtra a)).card = 1 := by
      have : Finset.univ.filter (isExtra a) = Finset.univ \ U := by
        ext r; simp [h_extra_iff]
      rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin, hU_exact]
      omega
    have h_side_eq : Finset.univ.filter (isSide a) = Finset.univ.filter (isExtra a) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_side_iff, h_extra_iff]
      constructor
      · intro h hrU
        obtain ⟨i, hi, hrS⟩ := Finset.mem_biUnion.mp hrU
        obtain ⟨s, hs, hne⟩ := h i hi
        have h1 := hS_one i hi
        rw [Finset.card_eq_one] at h1
        obtain ⟨x, hx⟩ := h1
        rw [hx, Finset.mem_singleton] at hrS hs
        exact hne (hs.trans hrS.symm)
      · intro hrU i hi
        obtain ⟨s, hs⟩ := hS_ne i hi
        refine ⟨s, hs, fun hsr => hrU (Finset.mem_biUnion.mpr ⟨i, hi, hsr ▸ hs⟩)⟩
    dsimp only [nextNodes]
    split_ifs with hne
    · simp only [Finset.empty_union]
      rw [Finset.card_image_of_injOn (h_up_injOn_aux h_ex_card), Finset.card_attach, h_ex_card]
    · rw [Finset.card_union_of_disjoint (h_disj_sets hne)]
      rw [Finset.card_image_of_injOn (h_up_injOn_aux h_ex_card), Finset.card_image_of_injOn]
      · rw [Finset.card_attach, Finset.card_attach, h_side_eq, h_ex_card]
      · intro r₁ _ r₂ _ heq
        by_contra hneq
        have hneq' : r₁.1 ≠ r₂.1 := fun h => hneq (Subtype.ext h)
        exact sideNode_inj h_no_comp_step hL_odd a hne r₁.1 r₂.1
          (Finset.mem_filter.mp r₁.2).2 (Finset.mem_filter.mp r₂.2).2 hneq' heq
  · have hU_univ : U = Finset.univ :=
      Finset.eq_univ_of_card U (by rw [hU_eq, Fintype.card_fin])
    have hne : a.d ≠ [] := by
      intro hemp
      have hU_empty : U = ∅ := by simp [U, hemp]
      rw [hU_empty, Finset.card_empty] at hU_eq
      rw [hemp, List.length_nil] at hU_eq
      simp at hU_eq
    have h_ex_empty : Finset.univ.filter (isExtra a) = ∅ := by
      ext r; simp [h_extra_iff, hU_univ]
    have h_sum_sub : ∑ i ∈ a.d.toFinset, ((S i).card - 1) = 1 := by
      have h_add : ∑ i ∈ a.d.toFinset, ((S i).card - 1) + a.d.length =
          ∑ i ∈ a.d.toFinset, (S i).card := by
        calc ∑ i ∈ a.d.toFinset, ((S i).card - 1) + a.d.length
            = ∑ i ∈ a.d.toFinset, ((S i).card - 1) + ∑ _i ∈ a.d.toFinset, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup a.nodup]
          _ = ∑ i ∈ a.d.toFinset, (((S i).card - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i ∈ a.d.toFinset, (S i).card := Finset.sum_congr rfl (fun i hi =>
              Nat.sub_add_cancel (Finset.Nonempty.card_pos (hS_ne i hi)))
      have hsum : ∑ i ∈ a.d.toFinset, (S i).card = a.d.length + 1 := hU_card.symm.trans hU_eq
      omega
    obtain ⟨i₀, hi₀, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ i ∈ a.d.toFinset, ((S i).card - 1) ≠ 0)
    have hi₀_le : (S i₀).card - 1 ≤ 1 := by
      calc (S i₀).card - 1 ≤ ∑ i ∈ a.d.toFinset, ((S i).card - 1) :=
            Finset.single_le_sum (f := fun i => (S i).card - 1) (fun _ _ => Nat.zero_le _) hi₀
        _ = 1 := h_sum_sub
    have hi₀_val : (S i₀).card - 1 = 1 := by omega
    have hi₀_uniq : ∀ i ∈ a.d.toFinset, i ≠ i₀ → (S i).card - 1 = 0 := by
      intro i hi hne_i
      have hsum_er := Finset.add_sum_erase a.d.toFinset (fun j => (S j).card - 1) hi₀
      have hle_er : (S i).card - 1 ≤ ∑ j ∈ a.d.toFinset.erase i₀, ((S j).card - 1) :=
        Finset.single_le_sum (f := fun i => (S i).card - 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hne_i, hi⟩)
      have hsum : ∑ i ∈ a.d.toFinset, (S i).card = a.d.length + 1 := hU_card.symm.trans hU_eq
      omega
    have hS_i₀ : (S i₀).card = 2 := by
      have := Finset.Nonempty.card_pos (hS_ne i₀ hi₀); omega
    have h_side_eq : Finset.univ.filter (isSide a) = S i₀ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_side_iff]
      constructor
      · intro h
        by_contra hr0
        have hrU : r ∈ U := hU_univ ▸ Finset.mem_univ r
        obtain ⟨i, hi, hrS⟩ := Finset.mem_biUnion.mp hrU
        have hne_i : i ≠ i₀ := fun he => hr0 (he ▸ hrS)
        have h1 : (S i).card = 1 := by
          have := hi₀_uniq i hi hne_i
          have := Finset.Nonempty.card_pos (hS_ne i hi)
          omega
        rw [Finset.card_eq_one] at h1
        obtain ⟨x, hx⟩ := h1
        obtain ⟨s, hs, hne_sr⟩ := h i hi
        rw [hx, Finset.mem_singleton] at hrS hs
        exact hne_sr (hs.trans hrS.symm)
      · intro hr0 i hi
        by_cases hii₀ : i = i₀
        · subst hii₀
          have hlt : 1 < (S i).card := by omega
          obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp hlt
          by_cases hsr : s = r
          · exact ⟨t, ht, fun htr => hst (hsr.trans htr.symm)⟩
          · exact ⟨s, hs, hsr⟩
        · obtain ⟨s, hs⟩ := hS_ne i hi
          refine ⟨s, hs, fun hsr => ?_⟩
          exact Finset.disjoint_left.mp (hS_disj hi hi₀ hii₀) hs (hsr ▸ hr0)
    dsimp only [nextNodes]
    have h_up_empty : (Finset.filter (isExtra a) Finset.univ).attach = ∅ :=
      Finset.attach_eq_empty_iff.mpr h_ex_empty
    rw [dite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h hne),
      h_up_empty, Finset.image_empty, Finset.union_empty]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_attach, h_side_eq, hS_i₀]
    · intro r₁ _ r₂ _ heq
      by_contra hneq
      have hneq' : r₁.1 ≠ r₂.1 := fun h => hneq (Subtype.ext h)
      exact sideNode_inj h_no_comp_step hL_odd a hne r₁.1 r₂.1
        (Finset.mem_filter.mp r₁.2).2 (Finset.mem_filter.mp r₂.2).2 hneq' heq

private lemma nextNodes_symm {m N : ℕ} {L : (Fin m → ℤ) → ℤ} (hN : 1 ≤ N)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v)
    {a b : TuckerNode m N L}
    (hab : b ∈ nextNodes hN hL_range h_no_comp_step hL_odd a) :
    a ∈ nextNodes hN hL_range h_no_comp_step hL_odd b := by
  dsimp only [nextNodes] at hab
  rcases Finset.mem_union.mp hab with hside | hup
  · split_ifs at hside with hne
    · exact absurd hside (Finset.notMem_empty _)
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hside
      have hr : isSide a r.1 := (Finset.mem_filter.mp r.2).2
      dsimp only [sideNode]
      split_ifs with hlast hw hzero hlt
      · -- dropLastNode -> upNode
        let d' := a.d.dropLast
        let j := a.d.getLast hne
        have hd : a.d = d' ++ [j] := (List.dropLast_append_getLast hne).symm
        have hnd : (d' ++ [j]).Nodup := hd ▸ a.nodup
        have hj_nmem : j ∉ d' := fun h => (List.nodup_append.mp hnd).2.2 j h j (by simp) rfl
        obtain ⟨s, hs_ne, hLs⟩ := hr j (by rw [hd]; simp)
        have hs_lt : s.1 ≤ d'.length := by
          have := congrArg List.length hd; simp at this
          have hs_ne' : s.1 ≠ a.d.length := fun h => hs_ne (Fin.ext (by omega))
          have := s.2; omega
        let s' : Fin (d'.length + 1) := ⟨s.1, by omega⟩
        have hvert_eq : vert a.w₀ (Function.update a.ε j true) d' s'.1 = vert a.w₀ a.ε a.d s.1 := by
          dsimp only [s']
          have h1 := vert_append_of_le a.w₀ a.ε d' j hs_lt
          rw [← hd] at h1
          rw [h1, vert_update_of_not_mem a.w₀ a.ε d' j hj_nmem]
        have hs'_val : (L (vert a.w₀ (Function.update a.ε j true) d' s'.1)).natAbs = j.1 + 1 := by
          rw [hvert_eq]; exact hLs
        have hcov' : ∀ i ∈ d', ∃ s ≤ d'.length, (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
          intro i hi
          obtain ⟨t, ht_ne, hLt⟩ := hr i (by rw [hd]; simp [hi])
          have ht_lt : t.1 ≤ d'.length := by
            have := congrArg List.length hd; simp at this
            have ht_ne' : t.1 ≠ a.d.length := fun h => ht_ne (Fin.ext (by omega))
            have := t.2; omega
          exact ⟨t.1, ht_lt, hLt⟩
        have h_eq : upNode hN h_no_comp_step
            (dropLastNode h_no_comp_step a d' j hd hw hcov') j hj_nmem s' hs'_val = a := by
          apply tuckerNode_ext
          · rfl
          · simp [upNode, dropLastNode, mkNode, ← hd]
          · ext i
            by_cases hij : i = j
            · subst hij
              simp only [upNode, dropLastNode, mkNode, Function.update_self, hvert_eq]
              exact (a.sign_compat j (by rw [hd]; simp) _
                ((mem_stepVerts_iff _ _ _ _).mpr ⟨s, rfl⟩) hLs).symm
            · simp [upNode, dropLastNode, mkNode, Function.update_of_ne hij]
        have hmem := mem_nextNodes_up hN hL_range h_no_comp_step hL_odd
          (dropLastNode h_no_comp_step a d' j hd hw hcov') j hj_nmem s' hs'_val
        rw [h_eq] at hmem
        exact hmem
      · -- shiftBackNode -> shiftFwdNode
        let d' := a.d.dropLast
        let j := a.d.getLast hne
        have hd : a.d = d' ++ [j] := (List.dropLast_append_getLast hne).symm
        have hcov' : ∀ i ∈ a.d, ∃ s ≤ d'.length, (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
          intro i hi
          obtain ⟨t, ht_ne, hLt⟩ := hr i hi
          have ht_lt : t.1 ≤ d'.length := by
            have := congrArg List.length hd; simp at this
            have ht_ne' : t.1 ≠ a.d.length := fun h => ht_ne (Fin.ext (by omega))
            have := t.2; omega
          exact ⟨t.1, ht_lt, hLt⟩
        let b' := shiftBackNode h_no_comp_step a d' j hd hw hcov'
        have hb'_ne : b'.d ≠ [] := by simp [b', shiftBackNode, mkNode]
        let r' : Fin (b'.d.length + 1) := ⟨0, Nat.zero_lt_succ _⟩
        have hvert_succ : ∀ t ≤ d'.length, vert b'.w₀ b'.ε b'.d (t + 1) = vert a.w₀ a.ε a.d t := by
          intro t ht
          dsimp [b', shiftBackNode, mkNode]
          rw [hd, vert_append_of_le a.w₀ a.ε d' j ht]
          have hnd : (d' ++ [j]).Nodup := hd ▸ a.nodup
          have hj_nmem : j ∉ d' := fun h => (List.nodup_append.mp hnd).2.2 j h j (by simp) rfl
          ext i
          simp only [vert]
          by_cases hij : i = j
          · subst hij
            have h0 : ∃ s < t + 1, (j :: d')[s]? = some j := ⟨0, Nat.zero_lt_succ t, rfl⟩
            have hnot : ¬ ∃ s < t, d'[s]? = some j := fun ⟨s, _, hsi⟩ =>
              hj_nmem (List.mem_of_getElem? hsi)
            simp only [h0, ↓reduceIte, hnot, Function.update_self]
            ring
          · simp only [Function.update_of_ne hij]
            have hiff : (∃ s < t + 1, (j :: d')[s]? = some i) ↔ (∃ s < t, d'[s]? = some i) := by
              constructor
              · rintro ⟨s, hst, hsi⟩
                rcases s with _ | s
                · simp at hsi; exact absurd hsi.symm hij
                · exact ⟨s, Nat.lt_of_succ_lt_succ hst, hsi⟩
              · rintro ⟨s, hst, hsi⟩
                exact ⟨s + 1, Nat.succ_lt_succ hst, hsi⟩
            simp only [hiff]
        have hr' : isSide b' r' := by
          intro i hi
          have hi_a : i ∈ a.d := by
            simp only [b', shiftBackNode, mkNode, List.mem_cons] at hi
            rw [hd]; simp at hi ⊢; tauto
          obtain ⟨s, hs_ne, hLs⟩ := hr i hi_a
          have hs_le : s.1 ≤ d'.length := by
            have := congrArg List.length hd; simp at this
            have hs_ne' : s.1 ≠ a.d.length := fun h => hs_ne (Fin.ext (by omega))
            have := s.2; omega
          refine ⟨⟨s.1 + 1, by simp [b', shiftBackNode, mkNode]; omega⟩,
            fun h => by simp [r'] at h, ?_⟩
          rw [hvert_succ s.1 hs_le]; exact hLs
        have hlt_b' : ((vert b'.w₀ b'.ε b'.d 1) (b'.d.head hb'_ne)).natAbs < N := by
          have hhead : b'.d.head hb'_ne = j := rfl
          rw [hhead, hvert_succ 0 (Nat.zero_le _), vert_zero]
          have h_last := a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr
            ⟨⟨a.d.length, Nat.lt_succ_self _⟩, rfl⟩) j
          have hvert_last_j : vert a.w₀ a.ε a.d a.d.length j = a.w₀ j + sgnBool (a.ε j) := by
            simp only [vert]
            have hmem : ∃ t < a.d.length, a.d[t]? = some j := by
              rw [hd]; exact ⟨d'.length, by simp, by simp⟩
            simp [hmem]
          rw [hvert_last_j] at h_last
          have hstep := a.step_orthant j (by rw [hd]; simp) hw
          dsimp [sgnBool] at h_last
          rw [hstep] at h_last
          by_cases hpos : 0 < a.w₀ j <;> simp [hpos] at h_last ⊢ <;> omega
        have h_eq : sideNode h_no_comp_step hL_odd b' hb'_ne r' hr' = a := by
          dsimp only [sideNode]
          have hlast' : ¬ r'.1 = b'.d.length := by simp [r', b', shiftBackNode, mkNode]
          have hzero' : r'.1 = 0 := rfl
          simp only [↓reduceDIte, hzero', hlt_b']
          apply tuckerNode_ext
          · ext i
            by_cases hij : i = j
            · subst hij
              simp [shiftFwdNode, mkNode, b', shiftBackNode]
            · simp [shiftFwdNode, mkNode, b', shiftBackNode]
          · simp [shiftFwdNode, mkNode, b', shiftBackNode, ← hd]
          · rfl
        have hmem := mem_nextNodes_side hN hL_range h_no_comp_step hL_odd b' hb'_ne r' hr'
        rw [h_eq] at hmem
        exact hmem
      · -- shiftFwdNode -> shiftBackNode
        let j₀ := a.d.head hne
        let d' := a.d.tail
        have hd : a.d = j₀ :: d' := (List.cons_head_tail hne).symm
        have hcov' : ∀ i ∈ a.d, ∃ s, 1 ≤ s ∧ s ≤ a.d.length ∧
            (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
          intro i hi
          obtain ⟨t, ht_ne, hLt⟩ := hr i hi
          have ht_ne0 : t.1 ≠ 0 := fun h => ht_ne (Fin.ext (by omega))
          exact ⟨t.1, by omega, Nat.le_of_lt_succ t.2, hLt⟩
        let b' := shiftFwdNode h_no_comp_step a j₀ d' hd hlt hcov'
        have hb'_ne : b'.d ≠ [] := by simp [b', shiftFwdNode, mkNode]
        let r' : Fin (b'.d.length + 1) := ⟨b'.d.length, Nat.lt_succ_self _⟩
        have hnd : (j₀ :: d').Nodup := hd ▸ a.nodup
        have hj₀_nmem : j₀ ∉ d' := (List.nodup_cons.mp hnd).1
        have hvert_le : ∀ t ≤ d'.length, vert b'.w₀ b'.ε b'.d t = vert a.w₀ a.ε a.d (t + 1) := by
          intro t ht
          dsimp [b', shiftFwdNode, mkNode]
          rw [vert_append_of_le _ a.ε d' j₀ ht, hd]
          ext i
          simp only [vert]
          by_cases hij : i = j₀
          · subst hij
            have h0 : ∃ s < t + 1, (j₀ :: d')[s]? = some j₀ := ⟨0, Nat.zero_lt_succ t, rfl⟩
            have hnot : ¬ ∃ s < t, d'[s]? = some j₀ := fun ⟨s, _, hsi⟩ =>
              hj₀_nmem (List.mem_of_getElem? hsi)
            simp only [hnot, ↓reduceIte, h0, Function.update_self]
          · simp only [Function.update_of_ne hij]
            have hiff : (∃ s < t, d'[s]? = some i) ↔ (∃ s < t + 1, (j₀ :: d')[s]? = some i) := by
              constructor
              · rintro ⟨s, hst, hsi⟩; exact ⟨s + 1, Nat.succ_lt_succ hst, hsi⟩
              · rintro ⟨s, hst, hsi⟩
                rcases s with _ | s
                · simp at hsi; exact absurd hsi.symm hij
                · exact ⟨s, Nat.lt_of_succ_lt_succ hst, hsi⟩
            simp only [hiff]
        have hr' : isSide b' r' := by
          intro i hi
          have hi_a : i ∈ a.d := by
            simp only [b', shiftFwdNode, mkNode, List.mem_append, List.mem_singleton] at hi
            rw [hd]; simp at hi ⊢; tauto
          obtain ⟨s, hs_ne, hLs⟩ := hr i hi_a
          have hs_ne0 : s.1 ≠ 0 := fun h => hs_ne (Fin.ext (by omega))
          have hs_le : s.1 - 1 ≤ d'.length := by
            have := congrArg List.length hd; simp at this
            have := s.2; omega
          refine ⟨⟨s.1 - 1, by simp [b', shiftFwdNode, mkNode]; omega⟩,
            fun h => by
              have hval := congrArg Fin.val h
              simp [r', b', shiftFwdNode, mkNode] at hval
              omega, ?_⟩
          rw [hvert_le (s.1 - 1) hs_le, show s.1 - 1 + 1 = s.1 by omega]; exact hLs
        have hlast_b' : b'.d.getLast hb'_ne = j₀ := by
          rw [List.getLast_eq_getElem]
          have hget_b : b'.d[b'.d.length - 1]'(by
              have := List.length_pos_of_ne_nil hb'_ne; omega) =
              (d' ++ [j₀])[d'.length]'(by simp) := by
            dsimp [b', shiftFwdNode, mkNode]; simp
          rw [hget_b]; simp
        have hw_b' : b'.w₀ (b'.d.getLast hb'_ne) ≠ 0 := by
          rw [hlast_b']
          dsimp [b', shiftFwdNode, mkNode]
          rw [Function.update_self]
          by_cases hw0 : a.w₀ j₀ = 0
          · rw [hw0, zero_add]; cases a.ε j₀ <;> simp [sgnBool]
          · have hstep := a.step_orthant j₀ (by rw [hd]; simp) hw0
            dsimp [sgnBool]; rw [hstep]
            by_cases hpos : 0 < a.w₀ j₀ <;> simp [hpos] <;> omega
        have h_eq : sideNode h_no_comp_step hL_odd b' hb'_ne r' hr' = a := by
          dsimp only [sideNode]
          have hr'_last : r'.1 = b'.d.length := rfl
          simp only [hr'_last, ↓reduceDIte, hw_b']
          have hdrop : b'.d.dropLast = d' := by
            dsimp [b', shiftFwdNode, mkNode]; simp
          apply tuckerNode_ext
          · ext i
            by_cases hij : i = j₀
            · subst hij
              simp [shiftBackNode, mkNode, b', shiftFwdNode]
            · simp [shiftBackNode, mkNode, b', shiftFwdNode]
          · simp [shiftBackNode, mkNode, hlast_b', hdrop, ← hd]
          · rfl
        have hmem := mem_nextNodes_side hN hL_range h_no_comp_step hL_odd b' hb'_ne r' hr'
        rw [h_eq] at hmem
        exact hmem
      · -- negNode -> negNode
        let j₀ := a.d.head hne
        let d' := a.d.tail
        have hd : a.d = j₀ :: d' := (List.cons_head_tail hne).symm
        have hle : ((vert a.w₀ a.ε a.d 1) j₀).natAbs ≤ N :=
          a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨⟨1, by
            have := List.length_pos_of_ne_nil hne; omega⟩, rfl⟩) j₀
        have hcov' : ∀ i ∈ a.d, ∃ s, 1 ≤ s ∧ s ≤ a.d.length ∧
            (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
          intro i hi
          obtain ⟨t, ht_ne, hLt⟩ := hr i hi
          have ht_ne0 : t.1 ≠ 0 := fun h => ht_ne (Fin.ext (by omega))
          exact ⟨t.1, by omega, Nat.le_of_lt_succ t.2, hLt⟩
        let b' := negNode h_no_comp_step hL_odd a j₀ d' hd (by dsimp only [j₀] at hle ⊢; omega) hcov'
        have hb'_ne : b'.d ≠ [] := hne
        let r' : Fin (b'.d.length + 1) := ⟨0, Nat.zero_lt_succ _⟩
        have hvert_pos : ∀ s, 1 ≤ s → vert b'.w₀ b'.ε b'.d s = -vert a.w₀ a.ε a.d s := by
          intro s hs
          ext i
          dsimp [b', negNode, mkNode]
          simp only [vert, Pi.neg_apply]
          by_cases hmem : ∃ t < s, a.d[t]? = some i
          · have hi_d : i ∈ a.d := by obtain ⟨t, _, ht⟩ := hmem; exact List.mem_of_getElem? ht
            simp only [hmem, ↓reduceIte, hi_d]
            cases a.ε i <;> simp [sgnBool] <;> ring
          · simp only [hmem, ↓reduceIte]
        have hr' : isSide b' r' := by
          intro i hi
          have hi_a : i ∈ a.d := hi
          obtain ⟨s, hs_ne, hLs⟩ := hr i hi_a
          have hs1 : 1 ≤ s.1 := by
            have : s.1 ≠ 0 := fun h => hs_ne (Fin.ext (by omega)); omega
          refine ⟨⟨s.1, s.2⟩, fun h => by
            have hval : s.1 = r.1.1 := (congrArg Fin.val h).trans hzero.symm
            exact hs_ne (Fin.ext hval), ?_⟩
          rw [hvert_pos s.1 hs1]
          have ha_b := a.bounds _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨s, rfl⟩)
          have hbdry : ((vert a.w₀ a.ε a.d s.1) j₀).natAbs = N := by
            have h1 : vert a.w₀ a.ε a.d 1 j₀ = vert a.w₀ a.ε a.d s.1 j₀ := by
              generalize hs_val : s.1 = s_nat at hs1 ⊢
              rw [hd]; simp only [vert]
              have h0_1 : ∃ t < 1, (j₀ :: d')[t]? = some j₀ := ⟨0, Nat.one_pos, rfl⟩
              have h0_s : ∃ t < s_nat, (j₀ :: d')[t]? = some j₀ := ⟨0, hs1, rfl⟩
              simp [h0_s]
            rw [← h1]; dsimp only [j₀] at hle hlt ⊢; omega
          rw [hL_odd _ ha_b ⟨j₀, hbdry⟩, Int.natAbs_neg, hLs]
        have h_not_lt : ¬ ((vert b'.w₀ b'.ε b'.d 1) (b'.d.head hb'_ne)).natAbs < N := by
          have hhead : b'.d.head hb'_ne = j₀ := rfl
          rw [hhead, hvert_pos 1 (le_refl _), Pi.neg_apply, Int.natAbs_neg]
          dsimp only [j₀] at hlt ⊢
          omega
        have h_eq : sideNode h_no_comp_step hL_odd b' hb'_ne r' hr' = a := by
          dsimp only [sideNode]
          have hlast' : ¬ (0 : ℕ) = b'.d.length := by
            simp [b', negNode, mkNode]; have := List.length_pos_of_ne_nil hne; omega
          have hzero' : (0 : ℕ) = 0 := rfl
          dsimp only [r']
          simp only [hlast', ↓reduceDIte, h_not_lt]
          apply tuckerNode_ext
          · simp [negNode, mkNode, b']
          · simp [negNode, mkNode, b']
          · ext i
            by_cases hi : i ∈ a.d
            · simp [negNode, mkNode, b', hi]
            · simp [negNode, mkNode, b', hi, a.ε_default i hi]
        have hmem := mem_nextNodes_side hN hL_range h_no_comp_step hL_odd b' hb'_ne r' hr'
        rw [h_eq] at hmem
        exact hmem
      · -- swapNode -> swapNode
        have hr1 : 1 ≤ r.1.1 := by omega
        have hr2 : r.1.1 < a.d.length := by have := r.1.2; omega
        have hcov' : ∀ i ∈ a.d, ∃ s ≤ a.d.length, s ≠ r.1.1 ∧
            (L (vert a.w₀ a.ε a.d s)).natAbs = i.1 + 1 := by
          intro i hi
          obtain ⟨t, ht_ne, hLt⟩ := hr i hi
          exact ⟨t.1, Nat.le_of_lt_succ t.2, fun h => ht_ne (Fin.ext h), hLt⟩
        let b' := swapNode h_no_comp_step a r.1.1 hr1 hr2 hcov'
        have hb'_ne : b'.d ≠ [] := by
          intro h
          have hlen : b'.d.length = a.d.length := swapAdj_length _ _ _
          rw [h, List.length_nil] at hlen
          have := List.length_pos_of_ne_nil hne; omega
        let r' : Fin (b'.d.length + 1) := ⟨r.1.1, by
          rw [show b'.d.length = a.d.length from swapAdj_length _ _ _]; exact r.1.2⟩
        have hr' : isSide b' r' := by
          intro i hi
          have hi_a : i ∈ a.d := (swapAdj_mem_iff a.d r.1.1 hr1 hr2 i).mp hi
          obtain ⟨s, hs_ne, hLs⟩ := hr i hi_a
          have hsr : s.1 ≠ r.1.1 := fun h => hs_ne (Fin.ext h)
          refine ⟨⟨s.1, by rw [show b'.d.length = a.d.length from swapAdj_length _ _ _]; exact s.2⟩,
            fun h => hsr (by simpa [r'] using congrArg Fin.val h), ?_⟩
          dsimp [b', swapNode, mkNode]
          rw [vert_swapAdj a.w₀ a.ε a.d r.1.1 hr1 hr2 s.1 hsr]; exact hLs
        have h_eq : sideNode h_no_comp_step hL_odd b' hb'_ne r' hr' = a := by
          dsimp only [sideNode]
          have hlast' : ¬ r'.1 = b'.d.length := by
            dsimp only [r']
            rw [show b'.d.length = a.d.length from swapAdj_length _ _ _]
            omega
          have hzero' : ¬ r'.1 = 0 := by dsimp only [r']; omega
          simp only [hlast', ↓reduceDIte, hzero']
          apply tuckerNode_ext
          · rfl
          · dsimp [swapNode, mkNode, b']
            exact swapAdj_swapAdj a.d r.1.1 hr1 hr2
          · rfl
        have hmem := mem_nextNodes_side hN hL_range h_no_comp_step hL_odd b' hb'_ne r' hr'
        rw [h_eq] at hmem
        exact hmem
  · -- upNode -> dropLastNode
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hup
    let v := vert a.w₀ a.ε a.d r.1.1
    have hv_mem : v ∈ stepVerts a.w₀ a.ε a.d := (mem_stepVerts_iff _ _ _ _).mpr ⟨r.1, rfl⟩
    have hLv := hL_range v (a.bounds v hv_mem)
    let j : Fin m := ⟨(L v).natAbs - 1, by
      have hpos : 0 < (L v).natAbs := Int.natAbs_pos.mpr hLv.1; omega⟩
    have hj_val : (L v).natAbs = j.1 + 1 := by
      dsimp [j]; have hpos : 0 < (L v).natAbs := Int.natAbs_pos.mpr hLv.1; omega
    have hex : isExtra a r.1 := (Finset.mem_filter.mp r.2).2
    have hj_nmem : j ∉ a.d := fun hj => hex j hj hj_val
    let b' := upNode hN h_no_comp_step a j hj_nmem r.1 hj_val
    have hb'_eq : upNodeOfExtra hN hL_range h_no_comp_step a r.1 hex = b' := rfl
    have hb'_ne : b'.d ≠ [] := by simp [b', upNode, mkNode]
    let r' : Fin (b'.d.length + 1) := ⟨b'.d.length, Nat.lt_succ_self _⟩
    have hr' : isSide b' r' := by
      intro i hi
      simp only [b', upNode, mkNode, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · obtain ⟨w, hw, hLw⟩ := a.cover i hi
        obtain ⟨s, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hw
        refine ⟨⟨s.1, by simp [b', upNode, mkNode]⟩,
          fun h => by have hv := congrArg Fin.val h; simp [r', b', upNode, mkNode] at hv; omega, ?_⟩
        dsimp [b', upNode, mkNode]
        rw [vert_append_of_le _ _ a.d j (Nat.le_of_lt_succ s.2),
          vert_update_of_not_mem a.w₀ a.ε a.d j hj_nmem]
        exact hLw
      · refine ⟨⟨r.1.1, by simp [b', upNode, mkNode]⟩,
          fun h => by have hv := congrArg Fin.val h; simp [r', b', upNode, mkNode] at hv; omega, ?_⟩
        dsimp [b', upNode, mkNode]
        rw [vert_append_of_le _ _ a.d j (Nat.le_of_lt_succ r.1.2),
          vert_update_of_not_mem a.w₀ a.ε a.d j hj_nmem]
        exact hj_val
    have hw_b' : b'.w₀ (b'.d.getLast hb'_ne) = 0 := by
      have hlast : b'.d.getLast hb'_ne = j := by simp [b', upNode, mkNode]
      rw [hlast]
      exact a.orthant j hj_nmem
    have h_eq : sideNode h_no_comp_step hL_odd b' hb'_ne r' hr' = a := by
      dsimp only [sideNode]
      have hr'_last : r'.1 = b'.d.length := rfl
      simp only [hr'_last, ↓reduceDIte, hw_b']
      have hlast : b'.d.getLast hb'_ne = j := by simp [b', upNode, mkNode]
      have hdrop : b'.d.dropLast = a.d := by simp [b', upNode, mkNode]
      apply tuckerNode_ext
      · rfl
      · simp [dropLastNode, mkNode, hdrop]
      · ext i
        by_cases hij : i = j
        · subst hij
          simp [dropLastNode, mkNode, hlast, a.ε_default j hj_nmem]
        · simp [dropLastNode, mkNode, Function.update_of_ne hij, b', upNode]
    rw [hb'_eq, ← h_eq]
    exact mem_nextNodes_side hN hL_range h_no_comp_step hL_odd b' hb'_ne r' hr'

/-- **Tucker's Lemma** on `{-N, ..., N}^m`: if `L : (Fin m → ℤ) → ℤ` labels every grid point in
`[-N, N]^m` with `{±1, ..., ±m}` and satisfies `L(-v) = -L(v)` on the boundary `max_i |v i| = N`,
then there exist two adjacent grid points `u, v` (`∀ i, |u i - v i| ≤ 1`) with `L u = -L v`. -/
private theorem tucker_lemma (m N : ℕ) (_hm : 1 ≤ m) (hN : 1 ≤ N)
    (L : (Fin m → ℤ) → ℤ)
    (hL_range : ∀ v, (∀ i, (v i).natAbs ≤ N) → L v ≠ 0 ∧ (L v).natAbs ≤ m)
    (hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ N) → (∃ i, (v i).natAbs = N) → L (-v) = -L v) :
    ∃ u v : Fin m → ℤ, (∀ i, (u i).natAbs ≤ N) ∧ (∀ i, (v i).natAbs ≤ N) ∧
      (∀ i, (u i - v i).natAbs ≤ 1) ∧ L u = -L v := by
  by_contra hno
  push Not at hno
  have h_no_comp_step : ∀ w₀ ε d, (∀ v ∈ stepVerts w₀ ε d, ∀ i, (v i).natAbs ≤ N) →
      ∀ u ∈ stepVerts w₀ ε d, ∀ v ∈ stepVerts w₀ ε d, L u ≠ -L v := by
    intro w₀ ε d hb u hu v hv
    obtain ⟨r₁, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hu
    obtain ⟨r₂, rfl⟩ := (mem_stepVerts_iff _ _ _ _).mp hv
    exact hno _ _ (hb _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨r₁, rfl⟩))
      (hb _ ((mem_stepVerts_iff _ _ _ _).mpr ⟨r₂, rfl⟩)) (vert_diff_abs_le_one w₀ ε d r₁.1 r₂.1)
  have hL0 : L 0 ≠ 0 := (hL_range 0 (fun _ => by simp)).1
  let origin : TuckerNode m N L := originNode L hL0
  let G : SimpleGraph (TuckerNode m N L) :=
    { Adj := fun a b => b ∈ nextNodes hN hL_range h_no_comp_step hL_odd a
      symm := ⟨fun _ _ h => nextNodes_symm hN hL_range h_no_comp_step hL_odd h⟩
      loopless := ⟨fun a => nextNodes_ne_self hN hL_range h_no_comp_step hL_odd a⟩ }
  have hdeg : ∀ a : TuckerNode m N L, G.degree a = if a.d = [] then 1 else 2 := by
    intro a
    rw [← nextNodes_card hN hL_range h_no_comp_step hL_odd a, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext b
    simp [G]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum_odd : (∑ a : TuckerNode m N L, G.degree a) % 2 = 1 := by
    have hsplit : ∑ a : TuckerNode m N L, G.degree a =
        G.degree origin + ∑ a ∈ Finset.univ.erase origin, G.degree a :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ origin)).symm
    rw [hsplit, hdeg origin]
    have h_orig : origin.d = [] := rfl
    simp only [h_orig, ↓reduceIte]
    have h_rest_even : ∀ a ∈ Finset.univ.erase origin, G.degree a % 2 = 0 := by
      intro a ha
      have hne_orig : a ≠ origin := (Finset.mem_erase.mp ha).1
      rw [hdeg a]
      split_ifs with hd
      · exfalso; apply hne_orig
        apply tuckerNode_ext
        · ext i; exact a.orthant i (by simp [hd])
        · exact hd
        · ext i; exact a.ε_default i (by simp [hd])
      · simp
    have h_sum_mod : (∑ a ∈ Finset.univ.erase origin, G.degree a) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      simp [Finset.sum_congr rfl h_rest_even]
    omega
  omega

end Tucker

section BorsukUlam

/-- **Cube Borsuk-Ulam**: any continuous map `h : (Fin m → ℝ) → (Fin m → ℝ)` on `[-1, 1]^m`
that is antipodal (`h (-x) = -h x`) on the boundary `max_i |x i| = 1` has a zero in `[-1, 1]^m`. -/
private theorem borsuk_ulam_cube (m : ℕ) (hm : 1 ≤ m)
    (h : (Fin m → ℝ) → (Fin m → ℝ))
    (hcont : ContinuousOn h (Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)))
    (hodd : ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ 1) → (∃ i, |x i| = 1) → h (-x) = -h x) :
    ∃ x : Fin m → ℝ, (∀ i, |x i| ≤ 1) ∧ h x = 0 := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK_compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hK_mem : ∀ x : Fin m → ℝ, x ∈ K ↔ ∀ i, |x i| ≤ 1 := by
    intro x
    simp [K, abs_le, Pi.le_def, forall_and]
  by_contra hno
  push Not at hno
  let i₀_ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let fnorm : (Fin m → ℝ) → ℝ := fun x =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => |h x i|)
  have hfnorm_cont : ContinuousOn fnorm K := by
    apply ContinuousOn.finset_sup'_apply
    intro i _
    exact ((continuous_apply i).comp_continuousOn hcont).abs
  have h0_mem : (0 : Fin m → ℝ) ∈ K := (hK_mem 0).mpr (fun _ => by simp)
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩ hfnorm_cont
  have hδ_pos : 0 < fnorm xmin := by
    have hne : h xmin ≠ 0 := hno xmin ((hK_mem xmin).mp hxmin_mem)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hlt : 0 < |h xmin i| := abs_pos.mpr hi
    exact lt_of_lt_of_le hlt (Finset.le_sup' (fun j => |h xmin j|) (Finset.mem_univ i))
  set δ := fnorm xmin
  have huc : UniformContinuousOn h K := hK_compact.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_one_div_lt hη_pos
  have hN_pos : 1 ≤ N + 1 := Nat.succ_pos N
  set M : ℕ := N + 1
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hN_pos
  let gridPt : (Fin m → ℤ) → (Fin m → ℝ) := fun v i => (v i : ℝ) / (M : ℝ)
  have hgrid_mem : ∀ v : Fin m → ℤ, (∀ i, (v i).natAbs ≤ M) → gridPt v ∈ K := by
    intro v hv i _
    dsimp [gridPt]
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hM_pos_real, div_le_one hM_pos_real]
    have : |(v i : ℝ)| = ((v i).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [this]; exact_mod_cast hv i
  let pickIdx : (Fin m → ℤ) → Fin m := fun v =>
    let S := Finset.univ.filter (fun i : Fin m => δ ≤ |h (gridPt v) i|)
    if hne : S.Nonempty then S.min' hne else ⟨0, by omega⟩
  have hpick_mem : ∀ v : Fin m → ℤ, (∀ i, (v i).natAbs ≤ M) →
      δ ≤ |h (gridPt v) (pickIdx v)| := by
    intro v hv
    have hmem : gridPt v ∈ K := hgrid_mem v hv
    have hge : δ ≤ fnorm (gridPt v) := hxmin_min hmem
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |h (gridPt v) i|)
    have hS_ne : (Finset.univ.filter (fun i : Fin m => δ ≤ |h (gridPt v) i|)).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [← hj]; exact hge⟩⟩
    dsimp [pickIdx]
    simp only [hS_ne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hS_ne)).2
  let L : (Fin m → ℤ) → ℤ := fun v =>
    let j := pickIdx v
    if 0 < h (gridPt v) j then (j.1 : ℤ) + 1 else -((j.1 : ℤ) + 1)
  have hL_range : ∀ v, (∀ i, (v i).natAbs ≤ M) → L v ≠ 0 ∧ (L v).natAbs ≤ m := by
    intro v _
    dsimp [L]
    split_ifs
    · refine ⟨by omega, ?_⟩; omega
    · refine ⟨by omega, ?_⟩; simp only [Int.natAbs_neg]; omega
  have hL_odd : ∀ v, (∀ i, (v i).natAbs ≤ M) → (∃ i, (v i).natAbs = M) → L (-v) = -L v := by
    intro v hv ⟨ib, hib⟩
    have hgrid_neg : gridPt (-v) = -gridPt v := by
      ext i; simp [gridPt, neg_div]
    have hbdry : ∃ i, |gridPt v i| = 1 := by
      refine ⟨ib, ?_⟩
      dsimp [gridPt]
      rw [abs_div, abs_of_pos hM_pos_real, div_eq_one_iff_eq (ne_of_gt hM_pos_real)]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, hib]; rfl
    have hodd_v : h (gridPt (-v)) = -h (gridPt v) := by
      rw [hgrid_neg]
      exact hodd (gridPt v) ((hK_mem _).mp (hgrid_mem v hv)) hbdry
    have hpick_eq : pickIdx (-v) = pickIdx v := by
      dsimp [pickIdx]
      have hS_eq : Finset.univ.filter (fun i : Fin m => δ ≤ |h (gridPt (-v)) i|) =
          Finset.univ.filter (fun i : Fin m => δ ≤ |h (gridPt v) i|) := by
        ext i; simp [hodd_v, abs_neg]
      simp only [hS_eq]
    have hge_δ := hpick_mem v hv
    have hne0 : h (gridPt v) (pickIdx v) ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hge_δ; linarith
    dsimp [L]
    rw [hpick_eq, hodd_v, Pi.neg_apply]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · simp [lt_asymm hlt, neg_pos.mpr hlt]
    · simp [hgt, not_lt_of_gt hgt]
  obtain ⟨u, v, hu, hv, huv_adj, hLuv⟩ := tucker_lemma m M hm hN_pos L hL_range hL_odd
  have hdist : dist (gridPt u) (gridPt v) < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro i
    rw [Real.dist_eq]
    dsimp [gridPt]
    rw [← sub_div, abs_div, abs_of_pos hM_pos_real]
    have h_abs : |(u i : ℝ) - (v i : ℝ)| ≤ 1 := by
      have h1 : (((u i - v i).natAbs : ℤ) : ℝ) ≤ 1 := by exact_mod_cast huv_adj i
      rwa [← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub] at h1
    calc |(u i : ℝ) - (v i : ℝ)| / (M : ℝ) ≤ 1 / (M : ℝ) :=
          div_le_div_of_nonneg_right h_abs (le_of_lt hM_pos_real)
      _ < η := by simpa [M] using hN_gt
  have hdiff := hη (gridPt u) (hgrid_mem u hu) (gridPt v) (hgrid_mem v hv) hdist
  have hpick_uv : pickIdx u = pickIdx v := by
    dsimp [L] at hLuv
    apply Fin.ext
    split_ifs at hLuv <;> omega
  let k := pickIdx u
  have hku : δ ≤ |h (gridPt u) k| := hpick_mem u hu
  have hkv : δ ≤ |h (gridPt v) k| := by dsimp only [k]; rw [hpick_uv]; exact hpick_mem v hv
  have hdiff_k : |h (gridPt u) k - h (gridPt v) k| < δ := by
    have := dist_le_pi_dist (h (gridPt u)) (h (gridPt v)) k
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt this hdiff
  dsimp [L] at hLuv
  rw [← hpick_uv] at hLuv
  by_cases hu_pos : 0 < h (gridPt u) k <;> by_cases hv_pos : 0 < h (gridPt v) k
  · dsimp only [k] at hu_pos hv_pos; simp [hu_pos, hv_pos] at hLuv; omega
  · have hv_nonpos : h (gridPt v) k ≤ 0 := le_of_not_gt hv_pos
    have hge2 : 2 * δ ≤ |h (gridPt u) k - h (gridPt v) k| := by
      rw [abs_of_pos (by linarith)]
      rw [abs_of_pos hu_pos] at hku
      rw [abs_of_nonpos hv_nonpos] at hkv
      linarith
    linarith
  · have hu_nonpos : h (gridPt u) k ≤ 0 := le_of_not_gt hu_pos
    have hge2 : 2 * δ ≤ |h (gridPt u) k - h (gridPt v) k| := by
      rw [abs_of_neg (by linarith)]
      rw [abs_of_nonpos hu_nonpos] at hku
      rw [abs_of_pos hv_pos] at hkv
      linarith
    linarith
  · dsimp only [k] at hu_pos hv_pos; simp [hu_pos, hv_pos] at hLuv; omega

/-- **Borsuk-Ulam Theorem** on the sphere `S^m ⊂ ℝ^{m+1}`: any continuous antipodal map
`g : S^m → ℝ^m` has a zero on `S^m`. -/
public theorem borsuk_ulam (m : ℕ) (hm : 1 ≤ m)
    (g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m))
    (hg_cont : ContinuousOn g (Metric.sphere 0 1))
    (hg_odd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, g (-x) = -g x) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, g x = 0 := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let supNorm : (Fin m → ℝ) → ℝ := fun x =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => |x i|)
  let eNorm : (Fin m → ℝ) → ℝ := fun x => Real.sqrt (∑ i : Fin m, (x i) ^ 2)
  let scaleVec : (Fin m → ℝ) → (Fin m → ℝ) := fun x i =>
    if eNorm x = 0 then 0 else (supNorm x / eNorm x) * x i
  let Φ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun x =>
    WithLp.toLp 2 (Fin.snoc (scaleVec x) (Real.sqrt (1 - (supNorm x) ^ 2)))
  have hsup_nonneg : ∀ x, 0 ≤ supNorm x := fun x =>
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |x i|) (Finset.mem_univ ⟨0, by omega⟩))
  have hsup_le_one : ∀ x ∈ K, supNorm x ≤ 1 := by
    intro x hx
    apply Finset.sup'_le
    intro i _
    exact abs_le.mpr (hx i (Set.mem_univ i))
  have hΦ_sphere : ∀ x ∈ K, Φ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right]
    have hnorm_sq : ‖Φ x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Φ, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsup1 : (supNorm x) ^ 2 ≤ 1 := by
        nlinarith [hsup_nonneg x, hsup_le_one x hx]
      rw [Real.sq_sqrt (sub_nonneg.mpr hsup1)]
      by_cases he : eNorm x = 0
      · have hx0 : ∀ i, x i = 0 := by
          intro i
          have hsq : ∑ j : Fin m, (x j) ^ 2 = 0 := by
            have := congrArg (· ^ 2) he
            rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at this
            simpa using this
          have hle := Finset.single_le_sum (f := fun j => (x j) ^ 2)
            (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          nlinarith [sq_nonneg (x i)]
        have hsup0 : supNorm x = 0 := by
          apply le_antisymm _ (hsup_nonneg x)
          apply Finset.sup'_le; intro i _; simp [hx0 i]
        simp [scaleVec, he, hsup0]
      · have he_sq : ∑ i : Fin m, (x i) ^ 2 = (eNorm x) ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        have hsum_scale : ∑ i : Fin m, (scaleVec x i) ^ 2 = (supNorm x) ^ 2 := by
          simp only [scaleVec, he, ↓reduceIte, mul_pow, ← Finset.mul_sum, he_sq]
          field_simp
        rw [hsum_scale]
        ring
    nlinarith [norm_nonneg (Φ x)]
  have hsup_cont : Continuous supNorm := by
    apply Continuous.finset_sup'_apply
    intro i _
    exact (continuous_apply i).abs
  have he_cont : Continuous eNorm := by
    apply Continuous.sqrt
    have hsum_cont : ∀ s : Finset (Fin m), Continuous (fun x : Fin m → ℝ => ∑ i ∈ s, (x i) ^ 2) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add ((continuous_apply a).pow 2) ih
    exact hsum_cont Finset.univ
  have hscale_cont : Continuous scaleVec := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_iff_continuousAt]
    intro x
    by_cases he : eNorm x = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hsup0 : supNorm x = 0 := by
        have hsq : ∑ j : Fin m, (x j) ^ 2 = 0 := by
          have := congrArg (· ^ 2) he
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at this
          simpa using this
        apply le_antisymm _ (hsup_nonneg x)
        apply Finset.sup'_le; intro j _
        have hle := Finset.single_le_sum (f := fun j => (x j) ^ 2)
          (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j)
        have : x j = 0 := by nlinarith [sq_nonneg (x j)]
        simp [this]
      have hsup_at : ContinuousAt supNorm x := hsup_cont.continuousAt
      rw [Metric.continuousAt_iff] at hsup_at
      obtain ⟨δ, hδ, hδ_sup⟩ := hsup_at ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have hsy := hδ_sup hy
      rw [Real.dist_eq, hsup0, sub_zero, abs_of_nonneg (hsup_nonneg y)] at hsy
      rw [Real.dist_eq]
      have hscale_x : scaleVec x i = 0 := by simp [scaleVec, he]
      rw [hscale_x, sub_zero]
      by_cases hey : eNorm y = 0
      · simp [scaleVec, hey, hε]
      · simp only [scaleVec, hey, ↓reduceIte, abs_mul, abs_div, abs_of_nonneg (hsup_nonneg y)]
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        have hle_e : |y i| ≤ eNorm y := by
          rw [← Real.sqrt_sq_eq_abs]
          apply Real.sqrt_le_sqrt
          exact Finset.single_le_sum (f := fun j => (y j) ^ 2)
            (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        calc supNorm y / eNorm y * |y i|
            = supNorm y * (|y i| / eNorm y) := by ring
          _ ≤ supNorm y * 1 :=
              mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hle_e (Real.sqrt_nonneg _))
                (hsup_nonneg y)
          _ < ε := by linarith
    · have h_eq : ∀ᶠ y in nhds x, scaleVec y i = (supNorm y / eNorm y) * y i := by
        filter_upwards [(he_cont.continuousAt.eventually_ne he)] with y hy
        simp [scaleVec, hy]
      have hc : ContinuousAt (fun y => (supNorm y / eNorm y) * y i) x :=
        ((hsup_cont.continuousAt.div he_cont.continuousAt he).mul (continuous_apply i).continuousAt)
      exact hc.congr_of_eventuallyEq h_eq
  have hΦ_cont : Continuous Φ := by
    apply Continuous.comp (PiLp.continuous_toLp 2 _)
    rw [continuous_pi_iff]
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]
      exact ((continuous_const.sub (hsup_cont.pow 2)).sqrt)
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply i).comp hscale_cont
  have hΦ_odd : ∀ x, (∀ i, |x i| ≤ 1) → (∃ i, |x i| = 1) → Φ (-x) = -Φ x := by
    intro x hx ⟨ib, hib⟩
    have hsup1 : supNorm x = 1 := by
      apply le_antisymm (hsup_le_one x (fun i _ => abs_le.mp (hx i)))
      rw [← hib]
      exact Finset.le_sup' (fun i => |x i|) (Finset.mem_univ ib)
    have hsup_neg : supNorm (-x) = supNorm x := by
      simp [supNorm, abs_neg]
    have he_neg : eNorm (-x) = eNorm x := by
      simp [eNorm]
    have hscale_neg : scaleVec (-x) = -scaleVec x := by
      ext i
      dsimp [scaleVec]
      rw [he_neg, hsup_neg]
      split_ifs <;> simp [mul_neg]
    ext k
    simp only [Φ, PiLp.neg_apply]
    refine Fin.lastCases ?_ ?_ k
    · simp [hsup_neg, hsup1]
    · intro i
      simp [hscale_neg]
  let h : (Fin m → ℝ) → (Fin m → ℝ) := fun x i => (g (Φ x)).ofLp i
  have hh_cont : ContinuousOn h K := by
    rw [continuousOn_pi]
    intro i
    exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
      (hg_cont.comp hΦ_cont.continuousOn hΦ_sphere)
  have hh_odd : ∀ x, (∀ i, |x i| ≤ 1) → (∃ i, |x i| = 1) → h (-x) = -h x := by
    intro x hx hbdry
    ext i
    dsimp [h]
    rw [hΦ_odd x hx hbdry, hg_odd (Φ x) (hΦ_sphere x (fun j _ => abs_le.mp (hx j)))]
    simp
  obtain ⟨x, hx, hhx⟩ := borsuk_ulam_cube m hm h hh_cont hh_odd
  refine ⟨Φ x, hΦ_sphere x (fun i _ => abs_le.mp (hx i)), ?_⟩
  ext i
  exact congrFun hhx i

end BorsukUlam

section HamSandwichTheorem

/-- **Ham Sandwich Theorem** in `ℝ^n`: given `n ≥ 1` finite Borel measures `μ_0, ..., μ_{n-1}`
on `EuclideanSpace ℝ (Fin n)` such that every affine hyperplane has measure `0` for every `μ_i`,
there exists a single affine hyperplane `{x | ⟪v, x⟫_ℝ = c}` (`v ≠ 0`) that simultaneously
bisects all `n` measures. -/
public theorem ham_sandwich {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))] [BorelSpace (EuclideanSpace ℝ (Fin n))]
    (μ : Fin n → MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, MeasureTheory.IsFiniteMeasure (μ i)]
    (h_null : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      v ≠ 0 → μ i {x | inner ℝ v x = c} = 0) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), v ≠ 0 ∧
      ∀ i : Fin n, μ i {x | inner ℝ v x ≤ c} = μ i Set.univ / 2 := by
  by_cases hzero : ∀ i : Fin n, μ i Set.univ = 0
  · let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
    have hv₀ : v₀ ≠ 0 := by
      intro h
      have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
      simp [v₀] at h0
    refine ⟨v₀, 0, hv₀, fun i => ?_⟩
    rw [hzero i]
    simp only [ENNReal.zero_div]
    exact MeasureTheory.measure_mono_null (Set.subset_univ _) (hzero i)
  push Not at hzero
  obtain ⟨i₀, hi₀⟩ := hzero
  let uOf : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := fun w =>
    WithLp.toLp 2 (fun i : Fin n => w (Fin.castSucc i))
  let tOf : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w => w (Fin.last n)
  have hu_cont : Continuous uOf := by
    apply Continuous.comp (PiLp.continuous_toLp 2 _)
    rw [continuous_pi_iff]
    intro i
    exact PiLp.continuous_apply 2 _ (Fin.castSucc i)
  have ht_cont : Continuous tOf := PiLp.continuous_apply 2 _ (Fin.last n)
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := fun w =>
    WithLp.toLp 2 (fun i : Fin n =>
      (μ i {x | inner ℝ (uOf w) x + tOf w ≤ 0}).toReal - (μ i Set.univ).toReal / 2)
  have h_hyperplane_null : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ i : Fin n, μ i {x | inner ℝ (uOf w) x + tOf w = 0} = 0 := by
    intro w hw i
    by_cases hu : uOf w = 0
    · have ht_abs : |tOf w| = 1 := by
        rw [Metric.mem_sphere, dist_zero_right] at hw
        have hsq : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
        have h0 : ∀ j : Fin n, w (Fin.castSucc j) = 0 := fun j =>
          congrFun (congrArg WithLp.ofLp hu) j
        simp only [Real.norm_eq_abs, h0, abs_zero] at hsq
        norm_num at hsq
        rcases hsq with h | h <;> simp [tOf, h]
      have hemp : {x : EuclideanSpace ℝ (Fin n) | inner ℝ (uOf w) x + tOf w = 0} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hu, inner_zero_left,
          zero_add]
        intro h; rw [h, abs_zero] at ht_abs; norm_num at ht_abs
      rw [hemp, MeasureTheory.measure_empty]
    · have heq : {x : EuclideanSpace ℝ (Fin n) | inner ℝ (uOf w) x + tOf w = 0} =
          {x : EuclideanSpace ℝ (Fin n) | inner ℝ (uOf w) x = -tOf w} := by
        ext x; simp [add_eq_zero_iff_eq_neg]
      rw [heq]
      exact h_null i (uOf w) (-tOf w) hu
  have hg_cont : ContinuousOn g (Metric.sphere 0 1) := by
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    rw [continuousOn_pi]
    intro i
    apply ContinuousOn.sub _ continuousOn_const
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    intro w
    rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
    intro s hs
    let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k =>
      ({x | inner ℝ (uOf (s k).1) x + tOf (s k).1 ≤ 0} : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun _ => (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      ({x | inner ℝ (uOf w.1) x + tOf w.1 ≤ 0} : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun _ => (1 : ℝ))
    have h_int_eq : ∀ k, (μ i {x | inner ℝ (uOf (s k).1) x + tOf (s k).1 ≤ 0}).toReal =
        ∫ x, F k x ∂(μ i) := by
      intro k
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
          inner ℝ (uOf (s k).1) x + tOf (s k).1 ≤ 0} :=
        measurableSet_le (((continuous_const.inner continuous_id).add continuous_const).measurable)
          measurable_const
      exact (MeasureTheory.integral_indicator_one hm).symm
    have h_int_w : (μ i {x | inner ℝ (uOf w.1) x + tOf w.1 ≤ 0}).toReal = ∫ x, f x ∂(μ i) := by
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
          inner ℝ (uOf w.1) x + tOf w.1 ≤ 0} :=
        measurableSet_le (((continuous_const.inner continuous_id).add continuous_const).measurable)
          measurable_const
      exact (MeasureTheory.integral_indicator_one hm).symm
    have h_tend : Filter.Tendsto (fun k => ∫ x, F k x ∂(μ i)) Filter.atTop (nhds (∫ x, f x ∂(μ i))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => ?_) (MeasureTheory.integrable_const 1) (fun k => ?_) ?_
      · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
            inner ℝ (uOf (s k).1) x + tOf (s k).1 ≤ 0} :=
          measurableSet_le (((continuous_const.inner continuous_id).add continuous_const).measurable)
            measurable_const
        exact (measurable_const.indicator hm).aestronglyMeasurable
      · filter_upwards with x
        dsimp [F]
        rw [Set.indicator_apply]
        split_ifs <;> norm_num
      · have hae : ∀ᵐ x ∂(μ i), inner ℝ (uOf w.1) x + tOf w.1 ≠ 0 := by
          rw [MeasureTheory.ae_iff]
          simpa [not_not] using h_hyperplane_null w.1 w.2 i
        filter_upwards [hae] with x hx
        have h_tend_x : Filter.Tendsto (fun k => inner ℝ (uOf (s k).1) x + tOf (s k).1)
            Filter.atTop (nhds (inner ℝ (uOf w.1) x + tOf w.1)) := by
          have hc : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
              inner ℝ (uOf z) x + tOf z) :=
            ((hu_cont.inner continuous_const).add ht_cont)
          exact (hc.continuousAt.tendsto.comp (continuous_subtypeVal.continuousAt.tendsto.comp hs))
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · have hev : ∀ᶠ k in Filter.atTop, inner ℝ (uOf (s k).1) x + tOf (s k).1 < 0 :=
            h_tend_x (Iio_mem_nhds hlt)
          apply tendsto_const_nhds.congr'
          filter_upwards [hev] with k hk
          simp [F, f, le_of_lt hlt, le_of_lt hk]
        · have hev : ∀ᶠ k in Filter.atTop, 0 < inner ℝ (uOf (s k).1) x + tOf (s k).1 :=
            h_tend_x (Ioi_mem_nhds hgt)
          apply tendsto_const_nhds.congr'
          filter_upwards [hev] with k hk
          simp [F, f, not_le_of_gt hgt, not_le_of_gt hk]
    simpa only [Function.comp_def, Set.domRestrict_apply, h_int_eq, h_int_w] using h_tend
  have hg_odd : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (-w) = -g w := by
    intro w hw
    ext i
    simp only [g, PiLp.neg_apply]
    have hu_neg : uOf (-w) = -uOf w := by ext j; simp [uOf]
    have ht_neg : tOf (-w) = -tOf w := by simp [tOf]
    rw [hu_neg, ht_neg]
    let A : Set (EuclideanSpace ℝ (Fin n)) := {x | inner ℝ (uOf w) x + tOf w ≤ 0}
    let B : Set (EuclideanSpace ℝ (Fin n)) := {x | inner ℝ (-uOf w) x + -tOf w ≤ 0}
    have hAB_union : A ∪ B = Set.univ := by
      ext x
      simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, inner_neg_left]
      rcases le_total (inner ℝ (uOf w) x + tOf w) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hAB_inter : A ∩ B = {x | inner ℝ (uOf w) x + tOf w = 0} := by
      ext x
      simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, inner_neg_left]
      constructor
      · rintro ⟨h1, h2⟩; linarith
      · intro h; constructor <;> linarith
    have hmA : MeasurableSet A :=
      measurableSet_le (((continuous_const.inner continuous_id).add continuous_const).measurable)
        measurable_const
    have hmB : MeasurableSet B :=
      measurableSet_le (((continuous_const.inner continuous_id).add continuous_const).measurable)
        measurable_const
    have h_add := MeasureTheory.measure_union_add_inter A hmB (μ := μ i)
    rw [hAB_union, hAB_inter, h_hyperplane_null w hw i, add_zero] at h_add
    have h_real : (μ i A).toReal + (μ i B).toReal = (μ i Set.univ).toReal := by
      rw [← ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _),
        h_add]
    linarith
  obtain ⟨w, hw, hgw⟩ := borsuk_ulam n hn g hg_cont hg_odd
  have hu_ne : uOf w ≠ 0 := by
    intro hu
    have ht_abs : |tOf w| = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hsq : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
      have h0 : ∀ j : Fin n, w (Fin.castSucc j) = 0 := fun j =>
        congrFun (congrArg WithLp.ofLp hu) j
      simp only [Real.norm_eq_abs, h0, abs_zero] at hsq
      norm_num at hsq
      rcases hsq with h | h <;> simp [tOf, h]
    have hgi₀ := congrFun (congrArg WithLp.ofLp hgw) i₀
    simp only [g, PiLp.zero_apply, hu, inner_zero_left, zero_add] at hgi₀
    have hμ_pos : 0 < (μ i₀ Set.univ).toReal :=
      ENNReal.toReal_pos hi₀ (MeasureTheory.measure_ne_top _ _)
    rcases abs_eq (zero_le_one' ℝ) |>.mp ht_abs with ht1 | ht1
    · have hemp : {x : EuclideanSpace ℝ (Fin n) | tOf w ≤ 0} = ∅ := by
        ext x; simp [ht1]
      rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_sub] at hgi₀
      linarith
    · have huniv : {x : EuclideanSpace ℝ (Fin n) | tOf w ≤ 0} = Set.univ := by
        ext x; simp [ht1]
      rw [huniv] at hgi₀
      linarith
  refine ⟨uOf w, -tOf w, hu_ne, fun i => ?_⟩
  have hgi := congrFun (congrArg WithLp.ofLp hgw) i
  simp only [g, PiLp.zero_apply] at hgi
  have hset : {x : EuclideanSpace ℝ (Fin n) | inner ℝ (uOf w) x + tOf w ≤ 0} =
      {x : EuclideanSpace ℝ (Fin n) | inner ℝ (uOf w) x ≤ -tOf w} := by
    ext x; simp [le_neg_iff_add_nonpos_right]
  rw [hset] at hgi
  have h_eq_real : (μ i {x | inner ℝ (uOf w) x ≤ -tOf w}).toReal =
      (μ i Set.univ / 2).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (ENNReal.div_ne_top (MeasureTheory.measure_ne_top _ _) (by norm_num))).mp h_eq_real

end HamSandwichTheorem

section PancakeTheorem

set_option linter.concreteInstances false in
/-- **2D Pancake Theorem**: given two finite Borel measures on `ℝ²` assigning measure `0` to
every line, there exists a line simultaneously bisecting both measures. -/
public theorem pancake_theorem
    [MeasurableSpace (EuclideanSpace ℝ (Fin 2))] [BorelSpace (EuclideanSpace ℝ (Fin 2))]
    (μ₁ μ₂ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
    [MeasureTheory.IsFiniteMeasure μ₁] [MeasureTheory.IsFiniteMeasure μ₂]
    (h₁ : ∀ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 → μ₁ {x | inner ℝ v x = c} = 0)
    (h₂ : ∀ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 → μ₂ {x | inner ℝ v x = c} = 0) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 ∧
      μ₁ {x | inner ℝ v x ≤ c} = μ₁ Set.univ / 2 ∧
      μ₂ {x | inner ℝ v x ≤ c} = μ₂ Set.univ / 2 := by
  let μ : Fin 2 → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) := ![μ₁, μ₂]
  have : ∀ i : Fin 2, MeasureTheory.IsFiniteMeasure (μ i) := by
    intro i
    fin_cases i
    · dsimp [μ]; exact inferInstance
    · dsimp [μ]; exact inferInstance
  have h_null : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      v ≠ 0 → μ i {x | inner ℝ v x = c} = 0 := by
    intro i v c hv
    fin_cases i
    · exact h₁ v c hv
    · exact h₂ v c hv
  obtain ⟨v, c, hv, hbis⟩ := ham_sandwich (by norm_num) μ h_null
  exact ⟨v, c, hv, hbis 0, hbis 1⟩

end PancakeTheorem

end HamSandwich
