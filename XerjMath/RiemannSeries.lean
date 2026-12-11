module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Riemann series theorem (Riemann rearrangement theorem)

This file proves the Riemann series theorem (`Q1752516` in the Xerj Math observatory / Mathlib 1000+
list): if a real series `∑ a n` converges conditionally (its partial sums converge to a finite limit
`L : ℝ`, while `¬ Summable a`), then its terms can be rearranged by a bijection `σ : Equiv.Perm ℕ`
so that the rearranged partial sums:

* `RiemannSeries.exists_perm_tendsto`: converge to any prescribed real number `M : ℝ`;
* `RiemannSeries.exists_perm_tendsto_atTop`: diverge to `+∞`;
* `RiemannSeries.exists_perm_tendsto_atBot`: diverge to `-∞`.
-/

open Filter Topology Finset

namespace RiemannSeries

private lemma tendsto_zero_of_tendsto_sum_range {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 0) := by
  have hshift : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto
      (fun n => (∑ k ∈ Finset.range (n + 1), a k) - ∑ k ∈ Finset.range n, a k) atTop (𝓝 (L - L)) :=
    hshift.sub h
  simpa [Finset.sum_range_succ, sub_self] using hsub

private lemma summable_of_nonneg_of_tendsto_sum_range {f : ℕ → ℝ} {L : ℝ}
    (hf : ∀ n, 0 ≤ f n) (h : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop (𝓝 L)) :
    Summable f := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  refine summable_of_sum_range_le hf (c := L + 1) fun n => ?_
  have hm : ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range (max n N), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n N)) fun _ _ _ => hf _
  have hdist : |(∑ k ∈ Finset.range (max n N), f k) - L| < 1 := by
    simpa [Real.dist_eq] using hN (max n N) (le_max_right n N)
  have hlt := (abs_lt.mp hdist).2
  linarith

private lemma tendsto_sum_range_atTop_of_nonneg_not_summable {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hnot : ¬ Summable f) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra h
  push Not at h
  have hle : ∀ n, ∑ k ∈ Finset.range n, f k ≤ M := by
    intro n
    obtain ⟨m, hnm, hm⟩ := h n
    have hmono : ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range m, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun _ _ _ => hf _
    exact le_trans hmono (le_of_lt hm)
  exact hnot (summable_of_sum_range_le hf hle)

private lemma not_summable_posPart_and_negPart {a : ℕ → ℝ} {L : ℝ}
    (hconv : Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop (𝓝 L))
    (hnot : ¬ Summable a) :
    (¬ Summable (fun n => if 0 ≤ a n then a n else 0)) ∧
      (¬ Summable (fun n => if a n < 0 then -a n else 0)) := by
  set p : ℕ → ℝ := fun n => if 0 ≤ a n then a n else 0
  set q : ℕ → ℝ := fun n => if a n < 0 then -a n else 0
  have hp_nonneg : ∀ n, 0 ≤ p n := fun n => by
    dsimp only [p]; split_ifs with h
    · exact h
    · exact le_rfl
  have hq_nonneg : ∀ n, 0 ≤ q n := fun n => by
    dsimp only [q]; split_ifs with h
    · linarith
    · exact le_rfl
  have ha_eq : ∀ n, a n = p n - q n := fun n => by
    dsimp only [p, q]
    by_cases h : 0 ≤ a n
    · have hnotlt : ¬ a n < 0 := not_lt.mpr h
      simp [h, hnotlt]
    · have hlt : a n < 0 := lt_of_not_ge h
      simp [h, hlt]
  have hsum_eq : ∀ n, ∑ k ∈ Finset.range n, a k =
      (∑ k ∈ Finset.range n, p k) - ∑ k ∈ Finset.range n, q k := fun n => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => ha_eq k
  have hnot_p : ¬ Summable p := by
    intro hp
    have hq_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, q k) atTop (𝓝 (∑' n, p n - L)) := by
      have hp_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, p k) atTop (𝓝 (∑' n, p n)) :=
        hp.hasSum.tendsto_sum_nat
      refine (hp_tendsto.sub hconv).congr fun n => ?_
      rw [hsum_eq n]
      ring
    have hq : Summable q := summable_of_nonneg_of_tendsto_sum_range hq_nonneg hq_tendsto
    exact hnot ((hp.sub hq).congr fun n => (ha_eq n).symm)
  have hnot_q : ¬ Summable q := by
    intro hq
    have hp_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, p k) atTop (𝓝 (L + ∑' n, q n)) := by
      have hq_tendsto : Tendsto (fun n => ∑ k ∈ Finset.range n, q k) atTop (𝓝 (∑' n, q n)) :=
        hq.hasSum.tendsto_sum_nat
      refine (hconv.add hq_tendsto).congr fun n => ?_
      rw [hsum_eq n]
      ring
    have hp : Summable p := summable_of_nonneg_of_tendsto_sum_range hp_nonneg hp_tendsto
    exact hnot ((hp.sub hq).congr fun n => (ha_eq n).symm)
  exact ⟨hnot_p, hnot_q⟩

private lemma infinite_of_not_summable_ite {P : ℕ → Prop} [DecidablePred P] {g : ℕ → ℝ}
    (hg : ∀ n, P n → 0 ≤ g n)
    (hnot : ¬ Summable (fun n => if P n then g n else 0)) :
    (Set.ofPred P).Infinite := by
  intro hfin
  have hnonneg : ∀ n, 0 ≤ (if P n then g n else 0) := fun n => by
    split_ifs with h
    · exact hg n h
    · exact le_rfl
  refine hnot (summable_of_sum_range_le hnonneg (c := ∑ k ∈ hfin.toFinset, g k) fun n => ?_)
  calc
    ∑ k ∈ Finset.range n, (if P k then g k else 0)
      = ∑ k ∈ (Finset.range n).filter P, g k := by rw [Finset.sum_filter]
    _ ≤ ∑ k ∈ hfin.toFinset, g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro k hk
            rw [Finset.mem_filter] at hk
            exact hfin.mem_toFinset.mpr hk.2
          · intro k hk _
            exact hg k (hfin.mem_toFinset.mp hk)

private lemma tendsto_sum_range_nth_atTop {P : ℕ → Prop} [DecidablePred P] {g : ℕ → ℝ}
    (hinf : (Set.ofPred P).Infinite) (hg : ∀ n, P n → 0 ≤ g n)
    (hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n, if P k then g k else 0) atTop atTop) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, g (Nat.nth P k)) atTop atTop := by
  have hmono : StrictMono (Nat.nth P) := Nat.nth_strictMono hinf
  have hrange : Set.range (Nat.nth P) = Set.ofPred P := Nat.range_nth_of_infinite hinf
  refine tendsto_atTop_mono (fun n => ?_) hdiv
  calc
    ∑ k ∈ Finset.range n, (if P k then g k else 0)
      = ∑ k ∈ (Finset.range n).filter P, g k := by
          rw [Finset.sum_filter]
    _ ≤ ∑ k ∈ (Finset.range n).image (Nat.nth P), g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_range] at hk
            have hk_mem : k ∈ Set.range (Nat.nth P) := by
              rw [hrange]; exact hk.2
            obtain ⟨i, rfl⟩ := hk_mem
            rw [Finset.mem_image]
            exact ⟨i, Finset.mem_range.mpr (lt_of_le_of_lt (hmono.id_le i) hk.1), rfl⟩
          · intro k hk _
            rw [Finset.mem_image] at hk
            obtain ⟨i, _, rfl⟩ := hk
            exact hg _ (Nat.nth_mem_of_infinite hinf i)
    _ = ∑ i ∈ Finset.range n, g (Nat.nth P i) := by
          rw [Finset.sum_image (fun i _ j _ hij => hmono.injective hij)]

private noncomputable def walk (takePos : ℕ × ℕ → Prop) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := walk takePos n
    haveI := Classical.dec (takePos p)
    if takePos p then (p.1 + 1, p.2) else (p.1, p.2 + 1)

private noncomputable def permFn (posIdx negIdx : ℕ → ℕ) (takePos : ℕ × ℕ → Prop) (n : ℕ) : ℕ :=
  let p := walk takePos n
  haveI := Classical.dec (takePos p)
  if takePos p then posIdx p.1 else negIdx p.2

private lemma walk_succ_of_pos {takePos : ℕ × ℕ → Prop} {n : ℕ}
    (h : takePos (walk takePos n)) :
    walk takePos (n + 1) = ((walk takePos n).1 + 1, (walk takePos n).2) := by
  simp [walk, h]

private lemma walk_succ_of_neg {takePos : ℕ × ℕ → Prop} {n : ℕ}
    (h : ¬ takePos (walk takePos n)) :
    walk takePos (n + 1) = ((walk takePos n).1, (walk takePos n).2 + 1) := by
  simp [walk, h]

private lemma permFn_of_pos {posIdx negIdx : ℕ → ℕ} {takePos : ℕ × ℕ → Prop} {n : ℕ}
    (h : takePos (walk takePos n)) :
    permFn posIdx negIdx takePos n = posIdx (walk takePos n).1 := by
  simp [permFn, h]

private lemma permFn_of_neg {posIdx negIdx : ℕ → ℕ} {takePos : ℕ × ℕ → Prop} {n : ℕ}
    (h : ¬ takePos (walk takePos n)) :
    permFn posIdx negIdx takePos n = negIdx (walk takePos n).2 := by
  simp [permFn, h]

private lemma walk_fst_mono (takePos : ℕ × ℕ → Prop) : Monotone (fun n => (walk takePos n).1) := by
  refine monotone_nat_of_le_succ fun n => ?_
  by_cases h : takePos (walk takePos n)
  · rw [walk_succ_of_pos h]; omega
  · rw [walk_succ_of_neg h]

private lemma walk_snd_mono (takePos : ℕ × ℕ → Prop) : Monotone (fun n => (walk takePos n).2) := by
  refine monotone_nat_of_le_succ fun n => ?_
  by_cases h : takePos (walk takePos n)
  · rw [walk_succ_of_pos h]
  · rw [walk_succ_of_neg h]; omega

private lemma walk_fst_add_snd (takePos : ℕ × ℕ → Prop) (n : ℕ) :
    (walk takePos n).1 + (walk takePos n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : takePos (walk takePos n)
    · rw [walk_succ_of_pos h]; dsimp only; omega
    · rw [walk_succ_of_neg h]; dsimp only; omega

private lemma walk_sum_eq {a u v : ℕ → ℝ} {posIdx negIdx : ℕ → ℕ}
    (takePos : ℕ × ℕ → Prop)
    (hu : ∀ i, a (posIdx i) = u i) (hv : ∀ j, a (negIdx j) = -v j) (n : ℕ) :
    ∑ k ∈ Finset.range n, a (permFn posIdx negIdx takePos k) =
      (∑ k ∈ Finset.range (walk takePos n).1, u k) -
        ∑ l ∈ Finset.range (walk takePos n).2, v l := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : takePos (walk takePos n)
    · rw [permFn_of_pos h, walk_succ_of_pos h, hu]
      dsimp only
      rw [Finset.sum_range_succ]
      ring
    · rw [permFn_of_neg h, walk_succ_of_neg h, hv]
      dsimp only
      rw [Finset.sum_range_succ]
      ring

private lemma permFn_bijective {posIdx negIdx : ℕ → ℕ} {takePos : ℕ × ℕ → Prop}
    (hpos_mono : StrictMono posIdx) (hneg_mono : StrictMono negIdx)
    (hdisj : Disjoint (Set.range posIdx) (Set.range negIdx))
    (hcover : Set.range posIdx ∪ Set.range negIdx = Set.univ)
    (hfst : Tendsto (fun n => (walk takePos n).1) atTop atTop)
    (hsnd : Tendsto (fun n => (walk takePos n).2) atTop atTop) :
    Function.Bijective (permFn posIdx negIdx takePos) := by
  constructor
  · intro m n hmn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    by_cases hm : takePos (walk takePos m) <;> by_cases hn : takePos (walk takePos n)
    · rw [permFn_of_pos hm, permFn_of_pos hn] at hmn
      have h1 : (walk takePos m).1 < (walk takePos (m + 1)).1 := by
        rw [walk_succ_of_pos hm]; exact Nat.lt_succ_self _
      have h2 : (walk takePos (m + 1)).1 ≤ (walk takePos n).1 :=
        walk_fst_mono takePos (Nat.succ_le_of_lt hlt)
      exact ne_of_lt (hpos_mono (lt_of_lt_of_le h1 h2)) hmn
    · rw [permFn_of_pos hm, permFn_of_neg hn] at hmn
      exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hmn.symm⟩
    · rw [permFn_of_neg hm, permFn_of_pos hn] at hmn
      exact Set.disjoint_left.mp hdisj ⟨_, hmn.symm⟩ ⟨_, rfl⟩
    · rw [permFn_of_neg hm, permFn_of_neg hn] at hmn
      have h1 : (walk takePos m).2 < (walk takePos (m + 1)).2 := by
        rw [walk_succ_of_neg hm]; exact Nat.lt_succ_self _
      have h2 : (walk takePos (m + 1)).2 ≤ (walk takePos n).2 :=
        walk_snd_mono takePos (Nat.succ_le_of_lt hlt)
      exact ne_of_lt (hneg_mono (lt_of_lt_of_le h1 h2)) hmn
  · intro x
    have hx : x ∈ Set.range posIdx ∪ Set.range negIdx := by rw [hcover]; trivial
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hex : ∃ m, k < (walk takePos m).1 := by
        obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hfst (k + 1)
        exact ⟨M, Nat.lt_of_succ_le (hM M le_rfl)⟩
      classical
      let m := Nat.find hex
      have hm_gt : k < (walk takePos m).1 := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm_gt
        simp [walk] at hm_gt
      obtain ⟨n, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
      have hn_le : (walk takePos n).1 ≤ k :=
        not_lt.mp (Nat.find_min hex (by omega : n < m))
      have hpos : takePos (walk takePos n) := by
        by_contra hneg
        rw [hm_eq, walk_succ_of_neg hneg] at hm_gt
        dsimp only at hm_gt
        omega
      have hnk : (walk takePos n).1 = k := by
        rw [hm_eq, walk_succ_of_pos hpos] at hm_gt
        dsimp only at hm_gt
        omega
      exact ⟨n, by rw [permFn_of_pos hpos, hnk]⟩
    · have hex : ∃ m, k < (walk takePos m).2 := by
        obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hsnd (k + 1)
        exact ⟨M, Nat.lt_of_succ_le (hM M le_rfl)⟩
      classical
      let m := Nat.find hex
      have hm_gt : k < (walk takePos m).2 := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm_gt
        simp [walk] at hm_gt
      obtain ⟨n, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
      have hn_le : (walk takePos n).2 ≤ k :=
        not_lt.mp (Nat.find_min hex (by omega : n < m))
      have hneg : ¬ takePos (walk takePos n) := by
        intro hpos
        rw [hm_eq, walk_succ_of_pos hpos] at hm_gt
        dsimp only at hm_gt
        omega
      have hnk : (walk takePos n).2 = k := by
        rw [hm_eq, walk_succ_of_neg hneg] at hm_gt
        dsimp only at hm_gt
        omega
      exact ⟨n, by rw [permFn_of_neg hneg, hnk]⟩

private lemma monotone_nat_tendsto_atTop_of_unbounded {f : ℕ → ℕ}
    (hf : Monotone f) (hunb : ∀ N, ∃ n, N ≤ f n) :
    Tendsto f atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  obtain ⟨n₀, hn₀⟩ := hunb N
  exact ⟨n₀, fun n hn => le_trans hn₀ (hf hn)⟩

private lemma walk_both_unbounded {u v : ℕ → ℝ} {T : ℕ → ℝ}
    (hu_div : Tendsto (fun k => ∑ i ∈ Finset.range k, u i) atTop atTop)
    (hv_div : Tendsto (fun k => ∑ j ∈ Finset.range k, v j) atTop atTop)
    (hT_mono : Monotone T) :
    let takePos : ℕ × ℕ → Prop := fun p =>
      (∑ i ∈ Finset.range p.1, u i) - (∑ j ∈ Finset.range p.2, v j) ≤ T p.2
    Tendsto (fun n => (walk takePos n).1) atTop atTop ∧
      Tendsto (fun n => (walk takePos n).2) atTop atTop := by
  intro takePos
  constructor
  · refine monotone_nat_tendsto_atTop_of_unbounded (walk_fst_mono takePos) fun N => ?_
    by_contra h
    push Not at h
    -- Since `(walk takePos n).1 < N` for all `n` and is monotone, it eventually stabilizes.
    have hex_max : ∃ n₀, ∀ n, n₀ ≤ n → (walk takePos n).1 = (walk takePos n₀).1 := by
      have hset : Set.Finite (Set.range (fun n => (walk takePos n).1)) :=
        (Set.finite_lt_nat N).subset (by rintro _ ⟨n, rfl⟩; exact h n)
      obtain ⟨M, ⟨n₀, hn₀⟩, hM⟩ := hset.exists_maximal ⟨_, 0, rfl⟩
      refine ⟨n₀, fun n hn => ?_⟩
      have hle : (walk takePos n₀).1 ≤ (walk takePos n).1 := walk_fst_mono takePos hn
      have hge : (walk takePos n).1 ≤ (walk takePos n₀).1 := by
        dsimp only at hn₀
        rw [hn₀]
        exact hM ⟨n, rfl⟩ (hn₀ ▸ hle)
      omega
    obtain ⟨n₀, hn₀⟩ := hex_max
    set i₀ := (walk takePos n₀).1
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hv_div
      ((∑ i ∈ Finset.range i₀, u i) - T 0 + 1)
    let n := max n₀ (i₀ + K)
    have hni : (walk takePos n).1 = i₀ := hn₀ n (le_max_left _ _)
    have hnj : K ≤ (walk takePos n).2 := by
      have hsum := walk_fst_add_snd takePos n
      have hge : i₀ + K ≤ n := le_max_right _ _
      omega
    have hv_ge := hK (walk takePos n).2 hnj
    have hT0 : T 0 ≤ T (walk takePos n).2 := hT_mono (Nat.zero_le _)
    have htake : takePos (walk takePos n) := by
      dsimp only [takePos]
      rw [hni]
      linarith
    have hsucc : (walk takePos (n + 1)).1 = i₀ + 1 := by
      rw [walk_succ_of_pos htake, hni]
    have hstab : (walk takePos (n + 1)).1 = i₀ :=
      hn₀ (n + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
    omega
  · refine monotone_nat_tendsto_atTop_of_unbounded (walk_snd_mono takePos) fun N => ?_
    by_contra h
    push Not at h
    have hex_max : ∃ n₀, ∀ n, n₀ ≤ n → (walk takePos n).2 = (walk takePos n₀).2 := by
      have hset : Set.Finite (Set.range (fun n => (walk takePos n).2)) :=
        (Set.finite_lt_nat N).subset (by rintro _ ⟨n, rfl⟩; exact h n)
      obtain ⟨M, ⟨n₀, hn₀⟩, hM⟩ := hset.exists_maximal ⟨_, 0, rfl⟩
      refine ⟨n₀, fun n hn => ?_⟩
      have hle : (walk takePos n₀).2 ≤ (walk takePos n).2 := walk_snd_mono takePos hn
      have hge : (walk takePos n).2 ≤ (walk takePos n₀).2 := by
        dsimp only at hn₀
        rw [hn₀]
        exact hM ⟨n, rfl⟩ (hn₀ ▸ hle)
      omega
    obtain ⟨n₀, hn₀⟩ := hex_max
    set j₀ := (walk takePos n₀).2
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hu_div
      (T j₀ + (∑ j ∈ Finset.range j₀, v j) + 1)
    let n := max n₀ (j₀ + K)
    have hnj : (walk takePos n).2 = j₀ := hn₀ n (le_max_left _ _)
    have hni : K ≤ (walk takePos n).1 := by
      have hsum := walk_fst_add_snd takePos n
      have hge : j₀ + K ≤ n := le_max_right _ _
      omega
    have hu_ge := hK (walk takePos n).1 hni
    have hntake : ¬ takePos (walk takePos n) := by
      dsimp only [takePos]
      rw [hnj]
      linarith
    have hsucc : (walk takePos (n + 1)).2 = j₀ + 1 := by
      rw [walk_succ_of_neg hntake, hnj]
    have hstab : (walk takePos (n + 1)).2 = j₀ :=
      hn₀ (n + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
    omega

end RiemannSeries

public section

namespace RiemannSeries

/-- **Riemann series theorem** (finite limit): if `a : ℕ → ℝ` is conditionally convergent
(its partial sums converge to some `L : ℝ`, while `¬ Summable a`), then for every `M : ℝ`
there exists a permutation `σ : Equiv.Perm ℕ` such that the rearranged partial sums
`∑ k ∈ Finset.range n, a (σ k)` converge to `M`. -/
theorem exists_perm_tendsto {a : ℕ → ℝ}
    (hconv : ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop (𝓝 L))
    (hnot : ¬ Summable a) (M : ℝ) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ k ∈ Finset.range n, a (σ k)) atTop (𝓝 M) := by
  obtain ⟨L, hL⟩ := hconv
  have ha_zero : Tendsto a atTop (𝓝 0) := tendsto_zero_of_tendsto_sum_range hL
  obtain ⟨hnot_p, hnot_q⟩ := not_summable_posPart_and_negPart hL hnot
  have hpos_inf : (Set.ofPred (fun n => 0 ≤ a n)).Infinite :=
    infinite_of_not_summable_ite (fun _ h => h) hnot_p
  have hneg_inf : (Set.ofPred (fun n => a n < 0)).Infinite :=
    infinite_of_not_summable_ite (fun _ h => le_of_lt (neg_pos.mpr h)) hnot_q
  let posIdx : ℕ → ℕ := Nat.nth (fun n => 0 ≤ a n)
  let negIdx : ℕ → ℕ := Nat.nth (fun n => a n < 0)
  have hpos_mono : StrictMono posIdx := Nat.nth_strictMono hpos_inf
  have hneg_mono : StrictMono negIdx := Nat.nth_strictMono hneg_inf
  have hpos_range : Set.range posIdx = Set.ofPred (fun n => 0 ≤ a n) :=
    Nat.range_nth_of_infinite hpos_inf
  have hneg_range : Set.range negIdx = Set.ofPred (fun n => a n < 0) :=
    Nat.range_nth_of_infinite hneg_inf
  have hdisj : Disjoint (Set.range posIdx) (Set.range negIdx) := by
    rw [hpos_range, hneg_range, Set.disjoint_left]
    intro n h1 h2
    simp only [Set.mem_ofPred] at h1 h2
    exact not_lt.mpr h1 h2
  have hcover : Set.range posIdx ∪ Set.range negIdx = Set.univ := by
    rw [hpos_range, hneg_range]
    ext n
    simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]
    exact le_or_gt 0 (a n)
  let u : ℕ → ℝ := fun i => a (posIdx i)
  let v : ℕ → ℝ := fun j => -a (negIdx j)
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i => Nat.nth_mem_of_infinite hpos_inf i
  have hv_pos : ∀ j, 0 < v j := fun j => neg_pos.mpr (Nat.nth_mem_of_infinite hneg_inf j)
  have hu_zero : Tendsto u atTop (𝓝 0) := ha_zero.comp hpos_mono.tendsto_atTop
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    simpa using (ha_zero.comp hneg_mono.tendsto_atTop).neg
  have hu_div : Tendsto (fun k => ∑ i ∈ Finset.range k, u i) atTop atTop :=
    tendsto_sum_range_nth_atTop hpos_inf (fun _ h => h)
      (tendsto_sum_range_atTop_of_nonneg_not_summable
        (fun n => by split_ifs with h; exacts [h, le_rfl]) hnot_p)
  have hv_div : Tendsto (fun k => ∑ j ∈ Finset.range k, v j) atTop atTop :=
    tendsto_sum_range_nth_atTop hneg_inf (fun _ h => le_of_lt (neg_pos.mpr h))
      (tendsto_sum_range_atTop_of_nonneg_not_summable
        (fun n => by split_ifs with h; exacts [by linarith, le_rfl]) hnot_q)
  let takePos : ℕ × ℕ → Prop := fun p =>
    (∑ i ∈ Finset.range p.1, u i) - (∑ j ∈ Finset.range p.2, v j) ≤ M
  obtain ⟨hfst, hsnd⟩ := walk_both_unbounded (T := fun _ => M) hu_div hv_div monotone_const
  have hbij : Function.Bijective (permFn posIdx negIdx takePos) :=
    permFn_bijective hpos_mono hneg_mono hdisj hcover hfst hsnd
  refine ⟨Equiv.ofBijective _ hbij, ?_⟩
  let S : ℕ → ℝ := fun n =>
    (∑ i ∈ Finset.range (walk takePos n).1, u i) - ∑ j ∈ Finset.range (walk takePos n).2, v j
  have hS_eq : ∀ n, ∑ k ∈ Finset.range n, a (Equiv.ofBijective _ hbij k) = S n := fun n =>
    walk_sum_eq takePos (fun _ => rfl) (fun j => by simp [v]) n
  simp_rw [hS_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hu_zero ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hv_zero ε hε
  let K := max K₁ K₂
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hfst K
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hsnd K
  let N₀ := max N₁ N₂
  have hu_lt : ∀ n, N₀ ≤ n → u (walk takePos n).1 < ε := fun n hn => by
    have hk : K₁ ≤ (walk takePos n).1 :=
      le_trans (le_max_left _ _) (hN₁ n (le_trans (le_max_left _ _) hn))
    have hdist : |u (walk takePos n).1| < ε := by simpa [Real.dist_eq] using hK₁ _ hk
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hv_lt : ∀ n, N₀ ≤ n → v (walk takePos n).2 < ε := fun n hn => by
    have hk : K₂ ≤ (walk takePos n).2 :=
      le_trans (le_max_right _ _) (hN₂ n (le_trans (le_max_right _ _) hn))
    have hdist : |v (walk takePos n).2| < ε := by simpa [Real.dist_eq] using hK₂ _ hk
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hS_step_pos : ∀ n, S n ≤ M → S (n + 1) = S n + u (walk takePos n).1 := fun n h => by
    have ht : takePos (walk takePos n) := h
    dsimp only [S]
    rw [walk_succ_of_pos ht]
    dsimp only
    rw [Finset.sum_range_succ]
    ring
  have hS_step_neg : ∀ n, M < S n → S (n + 1) = S n - v (walk takePos n).2 := fun n h => by
    have ht : ¬ takePos (walk takePos n) := not_le.mpr h
    dsimp only [S]
    rw [walk_succ_of_neg ht]
    dsimp only
    rw [Finset.sum_range_succ]
    ring
  -- Find an index `N ≥ N₀` where `|S N - M| < ε`
  have hex_close : ∃ N, N₀ ≤ N ∧ |S N - M| < ε := by
    by_cases h0 : S N₀ ≤ M
    · have hex_gt : ∃ d, M < S (N₀ + d) := by
        obtain ⟨M', hM'⟩ := Filter.tendsto_atTop_atTop.mp hsnd ((walk takePos N₀).2 + 1)
        have hlt_j : (walk takePos N₀).2 < (walk takePos (max N₀ M')).2 :=
          Nat.lt_of_succ_le (hM' _ (le_max_right _ _))
        by_contra hall
        push Not at hall
        have hconst : ∀ d, (walk takePos (N₀ + d)).2 = (walk takePos N₀).2 := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have ht : takePos (walk takePos (N₀ + d)) := hall d
            rw [Nat.add_succ, walk_succ_of_pos ht]
            exact ih
        have heq := hconst (max N₀ M' - N₀)
        rw [Nat.add_sub_cancel' (le_max_left N₀ M')] at heq
        omega
      classical
      let d := Nat.find hex_gt
      have hd_gt : M < S (N₀ + d) := Nat.find_spec hex_gt
      have hd_pos : 0 < d := by
        by_contra h0d
        have hd0 : d = 0 := by omega
        rw [hd0, Nat.add_zero] at hd_gt
        linarith
      obtain ⟨e, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd_pos)
      have he_le : S (N₀ + e) ≤ M :=
        not_lt.mp (Nat.find_min hex_gt (by omega : e < d))
      have hstep : S (N₀ + e + 1) = S (N₀ + e) + u (walk takePos (N₀ + e)).1 :=
        hS_step_pos (N₀ + e) he_le
      have hu_small : u (walk takePos (N₀ + e)).1 < ε := hu_lt (N₀ + e) (Nat.le_add_right _ _)
      refine ⟨N₀ + e + 1, by omega, ?_⟩
      have hd_gt' : M < S (N₀ + e + 1) := by
        rwa [hd_eq, Nat.add_succ] at hd_gt
      rw [abs_lt]
      constructor <;> linarith
    · push Not at h0
      have hex_le : ∃ d, S (N₀ + d) ≤ M := by
        obtain ⟨M', hM'⟩ := Filter.tendsto_atTop_atTop.mp hfst ((walk takePos N₀).1 + 1)
        have hlt_i : (walk takePos N₀).1 < (walk takePos (max N₀ M')).1 :=
          Nat.lt_of_succ_le (hM' _ (le_max_right _ _))
        by_contra hall
        push Not at hall
        have hconst : ∀ d, (walk takePos (N₀ + d)).1 = (walk takePos N₀).1 := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have ht : ¬ takePos (walk takePos (N₀ + d)) := not_le.mpr (hall d)
            rw [Nat.add_succ, walk_succ_of_neg ht]
            exact ih
        have heq := hconst (max N₀ M' - N₀)
        rw [Nat.add_sub_cancel' (le_max_left N₀ M')] at heq
        omega
      classical
      let d := Nat.find hex_le
      have hd_le : S (N₀ + d) ≤ M := Nat.find_spec hex_le
      have hd_pos : 0 < d := by
        by_contra h0d
        have hd0 : d = 0 := by omega
        rw [hd0, Nat.add_zero] at hd_le
        linarith
      obtain ⟨e, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd_pos)
      have he_gt : M < S (N₀ + e) :=
        not_le.mp (Nat.find_min hex_le (by omega : e < d))
      have hstep : S (N₀ + e + 1) = S (N₀ + e) - v (walk takePos (N₀ + e)).2 :=
        hS_step_neg (N₀ + e) he_gt
      have hv_small : v (walk takePos (N₀ + e)).2 < ε := hv_lt (N₀ + e) (Nat.le_add_right _ _)
      refine ⟨N₀ + e + 1, by omega, ?_⟩
      have hd_le' : S (N₀ + e + 1) ≤ M := by
        rwa [hd_eq, Nat.add_succ] at hd_le
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨N, hN_ge, hN_close⟩ := hex_close
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  induction n, hn using Nat.le_induction with
  | base => exact hN_close
  | succ k hk ih =>
    have hk0 : N₀ ≤ k := le_trans hN_ge hk
    have hih := abs_lt.mp ih
    by_cases hsk : S k ≤ M
    · rw [hS_step_pos k hsk, abs_lt]
      have hu1 := hu_nonneg (walk takePos k).1
      have hu2 := hu_lt k hk0
      constructor <;> linarith
    · push Not at hsk
      rw [hS_step_neg k hsk, abs_lt]
      have hv1 := hv_pos (walk takePos k).2
      have hv2 := hv_lt k hk0
      constructor <;> linarith

/-- **Riemann series theorem** (divergence to `+∞`): if `a : ℕ → ℝ` is conditionally convergent,
then there exists a permutation `σ : Equiv.Perm ℕ` such that the rearranged partial sums diverge
to `+∞`. -/
theorem exists_perm_tendsto_atTop {a : ℕ → ℝ}
    (hconv : ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop (𝓝 L))
    (hnot : ¬ Summable a) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ k ∈ Finset.range n, a (σ k)) atTop atTop := by
  obtain ⟨L, hL⟩ := hconv
  have ha_zero : Tendsto a atTop (𝓝 0) := tendsto_zero_of_tendsto_sum_range hL
  obtain ⟨hnot_p, hnot_q⟩ := not_summable_posPart_and_negPart hL hnot
  have hpos_inf : (Set.ofPred (fun n => 0 ≤ a n)).Infinite :=
    infinite_of_not_summable_ite (fun _ h => h) hnot_p
  have hneg_inf : (Set.ofPred (fun n => a n < 0)).Infinite :=
    infinite_of_not_summable_ite (fun _ h => le_of_lt (neg_pos.mpr h)) hnot_q
  let posIdx : ℕ → ℕ := Nat.nth (fun n => 0 ≤ a n)
  let negIdx : ℕ → ℕ := Nat.nth (fun n => a n < 0)
  have hpos_mono : StrictMono posIdx := Nat.nth_strictMono hpos_inf
  have hneg_mono : StrictMono negIdx := Nat.nth_strictMono hneg_inf
  have hpos_range : Set.range posIdx = Set.ofPred (fun n => 0 ≤ a n) :=
    Nat.range_nth_of_infinite hpos_inf
  have hneg_range : Set.range negIdx = Set.ofPred (fun n => a n < 0) :=
    Nat.range_nth_of_infinite hneg_inf
  have hdisj : Disjoint (Set.range posIdx) (Set.range negIdx) := by
    rw [hpos_range, hneg_range, Set.disjoint_left]
    intro n h1 h2
    simp only [Set.mem_ofPred] at h1 h2
    exact not_lt.mpr h1 h2
  have hcover : Set.range posIdx ∪ Set.range negIdx = Set.univ := by
    rw [hpos_range, hneg_range]
    ext n
    simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]
    exact le_or_gt 0 (a n)
  let u : ℕ → ℝ := fun i => a (posIdx i)
  let v : ℕ → ℝ := fun j => -a (negIdx j)
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i => Nat.nth_mem_of_infinite hpos_inf i
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    simpa using (ha_zero.comp hneg_mono.tendsto_atTop).neg
  have hu_div : Tendsto (fun k => ∑ i ∈ Finset.range k, u i) atTop atTop :=
    tendsto_sum_range_nth_atTop hpos_inf (fun _ h => h)
      (tendsto_sum_range_atTop_of_nonneg_not_summable
        (fun n => by split_ifs with h; exacts [h, le_rfl]) hnot_p)
  have hv_div : Tendsto (fun k => ∑ j ∈ Finset.range k, v j) atTop atTop :=
    tendsto_sum_range_nth_atTop hneg_inf (fun _ h => le_of_lt (neg_pos.mpr h))
      (tendsto_sum_range_atTop_of_nonneg_not_summable
        (fun n => by split_ifs with h; exacts [by linarith, le_rfl]) hnot_q)
  let takePos : ℕ × ℕ → Prop := fun p =>
    (∑ i ∈ Finset.range p.1, u i) - (∑ j ∈ Finset.range p.2, v j) ≤ (p.2 : ℝ)
  obtain ⟨hfst, hsnd⟩ := walk_both_unbounded (T := fun j => (j : ℝ)) hu_div hv_div Nat.mono_cast
  have hbij : Function.Bijective (permFn posIdx negIdx takePos) :=
    permFn_bijective hpos_mono hneg_mono hdisj hcover hfst hsnd
  refine ⟨Equiv.ofBijective _ hbij, ?_⟩
  let S : ℕ → ℝ := fun n =>
    (∑ i ∈ Finset.range (walk takePos n).1, u i) - ∑ j ∈ Finset.range (walk takePos n).2, v j
  have hS_eq : ∀ n, ∑ k ∈ Finset.range n, a (Equiv.ofBijective _ hbij k) = S n := fun n =>
    walk_sum_eq takePos (fun _ => rfl) (fun j => by simp [v]) n
  simp_rw [hS_eq]
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hv_zero 1 zero_lt_one
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (B + 1)
  let J := max K J₀
  have hJ_ge : B + 1 ≤ (J : ℝ) := le_trans hJ₀ (Nat.cast_le.mpr (le_max_right K J₀))
  have hv_lt1 : ∀ j, J ≤ j → v j < 1 := fun j hj => by
    have hdist : |v j| < 1 := by
      simpa [Real.dist_eq] using hK j (le_trans (le_max_left K J₀) hj)
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hex : ∃ m, J < (walk takePos m).2 := by
    obtain ⟨M', hM'⟩ := Filter.tendsto_atTop_atTop.mp hsnd (J + 1)
    exact ⟨M', Nat.lt_of_succ_le (hM' M' le_rfl)⟩
  classical
  let N := Nat.find hex
  have hN_gt : J < (walk takePos N).2 := Nat.find_spec hex
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN_gt
    simp [walk] at hN_gt
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN_pos)
  have hm_le : (walk takePos m).2 ≤ J := by
    have hlt : m < N := by omega
    exact not_lt.mp (Nat.find_min hex hlt)
  have hm_neg : ¬ takePos (walk takePos m) := by
    intro hpos
    rw [hm_eq, walk_succ_of_pos hpos] at hN_gt
    dsimp only at hN_gt
    omega
  have hm_j : (walk takePos m).2 = J := by
    rw [hm_eq, walk_succ_of_neg hm_neg] at hN_gt
    dsimp only at hN_gt
    omega
  have hS_N : B ≤ S N := by
    have hSm : (J : ℝ) < S m := by
      have h1 : ((walk takePos m).2 : ℝ) < S m := not_le.mp hm_neg
      rwa [hm_j] at h1
    have hstep : S N = S m - v J := by
      dsimp only [S]
      rw [hm_eq, walk_succ_of_neg hm_neg, hm_j]
      dsimp only
      rw [Finset.sum_range_succ]
      ring
    have hvJ : v J < 1 := hv_lt1 J le_rfl
    linarith
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hS_N
  | succ k hk ih =>
    have hkj : J ≤ (walk takePos k).2 :=
      le_trans (le_of_lt hN_gt) (walk_snd_mono takePos hk)
    by_cases ht : takePos (walk takePos k)
    · have hstep : S (k + 1) = S k + u (walk takePos k).1 := by
        dsimp only [S]
        rw [walk_succ_of_pos ht]
        dsimp only
        rw [Finset.sum_range_succ]
        ring
      have hu1 := hu_nonneg (walk takePos k).1
      linarith
    · have hSk : ((walk takePos k).2 : ℝ) < S k := not_le.mp ht
      have hstep : S (k + 1) = S k - v (walk takePos k).2 := by
        dsimp only [S]
        rw [walk_succ_of_neg ht]
        dsimp only
        rw [Finset.sum_range_succ]
        ring
      have hvk : v (walk takePos k).2 < 1 := hv_lt1 _ hkj
      have hcast : (J : ℝ) ≤ ((walk takePos k).2 : ℝ) := Nat.cast_le.mpr hkj
      linarith

/-- **Riemann series theorem** (divergence to `-∞`): if `a : ℕ → ℝ` is conditionally convergent,
then there exists a permutation `σ : Equiv.Perm ℕ` such that the rearranged partial sums diverge
to `-∞`. -/
theorem exists_perm_tendsto_atBot {a : ℕ → ℝ}
    (hconv : ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop (𝓝 L))
    (hnot : ¬ Summable a) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ k ∈ Finset.range n, a (σ k)) atTop atBot := by
  obtain ⟨L, hL⟩ := hconv
  have hconv_neg : ∃ L' : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, -a k) atTop (𝓝 L') := by
    refine ⟨-L, ?_⟩
    simpa [Finset.sum_neg_distrib] using hL.neg
  have hnot_neg : ¬ Summable (fun n => -a n) := by
    intro h
    exact hnot (by simpa using h.neg)
  obtain ⟨σ, hσ⟩ := exists_perm_tendsto_atTop hconv_neg hnot_neg
  refine ⟨σ, ?_⟩
  have hneg : Tendsto (fun n => -(∑ k ∈ Finset.range n, -a (σ k))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hσ
  simpa [Finset.sum_neg_distrib] using hneg

end RiemannSeries

end
