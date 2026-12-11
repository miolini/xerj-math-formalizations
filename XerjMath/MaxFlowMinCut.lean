module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Max-flow min-cut theorem

This file proves the max-flow min-cut theorem (`Q608294` in the Xerj Math observatory / Mathlib
1000+ list) for finite capacitated networks with natural-number capacities:

* `MaxFlowMinCut.IsFlow`: predicate for a valid `s-t` flow (capacity constraint and flow
  conservation at every vertex `v ∉ {s, t}`).
* `MaxFlowMinCut.flowValue`: net outflow from `s`,
  `(∑ v, (f s v : ℤ)) - (∑ v, (f v s : ℤ))`.
* `MaxFlowMinCut.cutCapacity`: capacity of a cut `S`,
  `∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v`.
* `MaxFlowMinCut.flowValue_le_cutCapacity`: weak duality (`flowValue s f ≤ cutCapacity cap S`
  for every valid flow `f` and `s-t` cut `S`).
* `MaxFlowMinCut.max_flow_min_cut`: strong duality (existence of a valid flow `f` and an `s-t`
  cut `S` with `flowValue s f = cutCapacity cap S`).
-/

open Finset

public section

namespace MaxFlowMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A function `f : V → V → ℕ` is a valid `s-t` flow for capacity `cap : V → V → ℕ` if it
respects every edge capacity and satisfies flow conservation at every vertex `v ∉ {s, t}`. -/
def IsFlow (cap : V → V → ℕ) (s t : V) (f : V → V → ℕ) : Prop :=
  (∀ u v : V, f u v ≤ cap u v) ∧
    ∀ v : V, v ≠ s → v ≠ t → ∑ u : V, f u v = ∑ u : V, f v u

/-- The value of a flow `f` from source `s`: net outflow `(∑ v, f s v) - (∑ v, f v s)` in `ℤ`. -/
def flowValue (s : V) (f : V → V → ℕ) : ℤ :=
  (∑ v : V, (f s v : ℤ)) - (∑ v : V, (f v s : ℤ))

/-- The capacity of a cut `S : Finset V`: total capacity of all edges leaving `S`. -/
def cutCapacity (cap : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

end MaxFlowMinCut

end

namespace MaxFlowMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

private def netOutflow (f : V → V → ℕ) (u : V) : ℤ :=
  (∑ v : V, (f u v : ℤ)) - (∑ v : V, (f v u : ℤ))

private lemma flowValue_eq_cut_net_flow {cap : V → V → ℕ} {s t : V} {f : V → V → ℕ}
    (hf : IsFlow cap s t f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    flowValue s f =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) - (∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ)) := by
  have hsum_net : ∑ u ∈ S, netOutflow f u = flowValue s f := by
    rw [Finset.sum_eq_single s]
    · rfl
    · intro u hu hus
      have hut : u ≠ t := fun h => ht (h ▸ hu)
      have hcons := hf.2 u hus hut
      have hcons_int : (∑ v : V, (f v u : ℤ)) = ∑ v : V, (f u v : ℤ) := by
        exact_mod_cast hcons
      simp [netOutflow, hcons_int]
    · intro hns; exact absurd hs hns
  rw [← hsum_net]
  have h1 : ∑ u ∈ S, ∑ v : V, (f u v : ℤ) =
      (∑ u ∈ S, ∑ v ∈ S, (f u v : ℤ)) + ∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_add_sum_compl S (fun v => (f u v : ℤ))).symm
  have h2 : ∑ u ∈ S, ∑ v : V, (f v u : ℤ) =
      (∑ u ∈ S, ∑ v ∈ S, (f v u : ℤ)) + ∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_add_sum_compl S (fun v => (f v u : ℤ))).symm
  have hcancel : (∑ u ∈ S, ∑ v ∈ S, (f u v : ℤ)) = ∑ u ∈ S, ∑ v ∈ S, (f v u : ℤ) :=
    Finset.sum_comm
  simp only [netOutflow, Finset.sum_sub_distrib, h1, h2, hcancel]
  omega

private def ResidualAdj (cap : V → V → ℕ) (f : V → V → ℕ) (u v : V) : Prop :=
  f u v < cap u v ∨ 0 < f v u

omit [Fintype V] in
private lemma exists_nodup_path_of_reflTransGen {R : V → V → Prop} {s t : V}
    (h : Relation.ReflTransGen R s t) :
    ∃ l : List V, l.Nodup ∧
      (∀ (i : ℕ) (hi : i + 1 < l.length), R l[i] l[i + 1]) ∧
      l.head? = some s ∧ l.getLast? = some t := by
  induction h with
  | refl =>
    exact ⟨[s], List.nodup_singleton s, fun i hi => by simp at hi, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hnodup, hadj, hhead, hlast⟩ := ih
    by_cases hc : c ∈ l
    · -- Shortcut: take prefix of l up to c
      obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hc
      let l' := l.take (k + 1)
      have hl'_len : l'.length = k + 1 := by simp [l']; omega
      refine ⟨l', hnodup.sublist (List.take_sublist _ _), ?_, ?_, ?_⟩
      · intro i hi
        have hi' : i + 1 < l.length := by omega
        have h1 : l'[i] = l[i] := List.getElem_take
        have h2 : l'[i + 1] = l[i + 1] := List.getElem_take
        rw [h1, h2]
        exact hadj i hi'
      · cases l with
        | nil => simp at hk
        | cons x xs =>
          simp only [List.head?_cons] at hhead
          simp [l', hhead]
      · rw [List.getLast?_eq_getElem?]
        rw [hl'_len, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
        simpa [l'] using congrArg some hlk
    · -- Append c to l
      let l' := l ++ [c]
      have hl_ne : l ≠ [] := by
        intro hnil
        simp [hnil] at hhead
      have hnodup' : l'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton c, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun hxc => hc (hxc ▸ hx)
      refine ⟨l', hnodup', ?_, ?_, ?_⟩
      · intro i hi
        have hl'_len : l'.length = l.length + 1 := by simp [l']
        by_cases hlt : i + 1 < l.length
        · have h1 : l'[i] = l[i] := List.getElem_append_left (by omega)
          have h2 : l'[i + 1] = l[i + 1] := List.getElem_append_left hlt
          rw [h1, h2]
          exact hadj i hlt
        · have hi_eq : i = l.length - 1 := by omega
          have h1 : l'[i] = b := by
            have h1' : l'[i] = l[i] := List.getElem_append_left (by omega)
            rw [h1']
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
            have := Option.some.inj hlast
            simpa [hi_eq] using this
          have h2 : l'[i + 1] = c := by
            have h2' : l'[i + 1] = ([c])[i + 1 - l.length]'(by simp; omega) :=
              List.getElem_append_right (by omega)
            rw [h2']
            simp [show i + 1 - l.length = 0 by omega]
          rw [h1, h2]
          exact hbc
      · cases l with
        | nil => exact absurd rfl hl_ne
        | cons x xs => simpa [l'] using hhead
      · simp [l']

private def augmentEdge (cap : V → V → ℕ) (f : V → V → ℕ) (a b : V) : V → V → ℕ :=
  if f a b < cap a b then
    fun u v => if u = a ∧ v = b then f u v + 1 else f u v
  else
    fun u v => if u = b ∧ v = a then f u v - 1 else f u v

omit [Fintype V] in
private lemma augmentEdge_le_cap {cap : V → V → ℕ} {f : V → V → ℕ}
    (hcap : ∀ u v, f u v ≤ cap u v) {a b : V} :
    ∀ u v, augmentEdge cap f a b u v ≤ cap u v := by
  intro u v
  by_cases h1 : f a b < cap a b
  · simp only [augmentEdge, h1, ↓reduceIte]
    split_ifs with h2
    · rcases h2 with ⟨rfl, rfl⟩; omega
    · exact hcap u v
  · simp only [augmentEdge, h1, ↓reduceIte]
    split_ifs
    · have := hcap u v; omega
    · exact hcap u v

omit [Fintype V] in
private lemma augmentEdge_eq_of_ne {cap : V → V → ℕ} {f : V → V → ℕ} {a b u v : V}
    (h1 : ¬ (u = a ∧ v = b)) (h2 : ¬ (u = b ∧ v = a)) :
    augmentEdge cap f a b u v = f u v := by
  unfold augmentEdge
  split_ifs <;> simp_all

private lemma augmentEdge_netOutflow {cap : V → V → ℕ} {f : V → V → ℕ}
    {a b : V} (hab : ResidualAdj cap f a b) (w : V) :
    netOutflow (augmentEdge cap f a b) w =
      netOutflow f w + (if w = a then 1 else 0) - (if w = b then 1 else 0) := by
  by_cases hfwd : f a b < cap a b
  · simp only [augmentEdge, hfwd, ↓reduceIte]
    have hout : ∑ v : V, ((if w = a ∧ v = b then f w v + 1 else f w v : ℕ) : ℤ) =
        (∑ v : V, (f w v : ℤ)) + (if w = a then 1 else 0) := by
      by_cases hwa : w = a
      · subst hwa
        simp only [true_and, ↓reduceIte]
        have : ∀ v : V, ((if v = b then f w v + 1 else f w v : ℕ) : ℤ) =
            (f w v : ℤ) + (if v = b then 1 else 0) := by
          intro v; split_ifs <;> simp
        simp_rw [this, Finset.sum_add_distrib]
        simp
      · simp [hwa]
    have hin : ∑ v : V, ((if v = a ∧ w = b then f v w + 1 else f v w : ℕ) : ℤ) =
        (∑ v : V, (f v w : ℤ)) + (if w = b then 1 else 0) := by
      by_cases hwb : w = b
      · subst hwb
        simp only [and_true, ↓reduceIte]
        have : ∀ v : V, ((if v = a then f v w + 1 else f v w : ℕ) : ℤ) =
            (f v w : ℤ) + (if v = a then 1 else 0) := by
          intro v; split_ifs <;> simp
        simp_rw [this, Finset.sum_add_distrib]
        simp
      · simp [hwb]
    simp only [netOutflow, hout, hin]
    omega
  · simp only [augmentEdge, hfwd, ↓reduceIte]
    have hbwd : 0 < f b a := hab.resolve_left hfwd
    have hout : ∑ v : V, ((if w = b ∧ v = a then f w v - 1 else f w v : ℕ) : ℤ) =
        (∑ v : V, (f w v : ℤ)) - (if w = b then 1 else 0) := by
      by_cases hwb : w = b
      · subst hwb
        simp only [true_and, ↓reduceIte]
        have : ∀ v : V, ((if v = a then f w v - 1 else f w v : ℕ) : ℤ) =
            (f w v : ℤ) - (if v = a then 1 else 0) := by
          intro v; split_ifs with hva
          · subst hva; omega
          · simp
        simp_rw [this, Finset.sum_sub_distrib]
        simp
      · simp [hwb]
    have hin : ∑ v : V, ((if v = b ∧ w = a then f v w - 1 else f v w : ℕ) : ℤ) =
        (∑ v : V, (f v w : ℤ)) - (if w = a then 1 else 0) := by
      by_cases hwa : w = a
      · subst hwa
        simp only [and_true, ↓reduceIte]
        have : ∀ v : V, ((if v = b then f v w - 1 else f v w : ℕ) : ℤ) =
            (f v w : ℤ) - (if v = b then 1 else 0) := by
          intro v; split_ifs with hvb
          · subst hvb; omega
          · simp
        simp_rw [this, Finset.sum_sub_distrib]
        simp
      · simp [hwa]
    simp only [netOutflow, hout, hin]
    omega

private lemma augment_along_nodup_list {cap : V → V → ℕ} :
    ∀ (l : List V) {f : V → V → ℕ} {a b : V},
      (∀ u v, f u v ≤ cap u v) →
      l.Nodup →
      (∀ (i : ℕ) (hi : i + 1 < l.length), ResidualAdj cap f l[i] l[i + 1]) →
      l.head? = some a →
      l.getLast? = some b →
      ∃ f' : V → V → ℕ,
        (∀ u v, f' u v ≤ cap u v) ∧
        (∀ w : V, netOutflow f' w =
          netOutflow f w + (if w = a then 1 else 0) - (if w = b then 1 else 0))
  | [], _, _, _, _, _, _, hhead, _ => by simp at hhead
  | [x], f, a, b, hcap, _, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact ⟨f, hcap, fun w => by split_ifs <;> omega⟩
  | x :: y :: rest, f, a, b, hcap, hnodup, hadj, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hxy : ResidualAdj cap f x y := hadj 0 (by simp)
    let f₁ := augmentEdge cap f x y
    have hf₁_cap : ∀ u v, f₁ u v ≤ cap u v := augmentEdge_le_cap hcap
    have hnodup_tail : (y :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    have hx_not_mem : x ∉ y :: rest := (List.nodup_cons.mp hnodup).1
    have hadj_tail : ∀ (i : ℕ) (hi : i + 1 < (y :: rest).length),
        ResidualAdj cap f₁ (y :: rest)[i] (y :: rest)[i + 1] := by
      intro i hi
      have horig : ResidualAdj cap f (y :: rest)[i] (y :: rest)[i + 1] :=
        hadj (i + 1) (by simpa using hi)
      have hne1 : (y :: rest)[i] ≠ x := fun h => hx_not_mem (h ▸ List.getElem_mem _)
      have hne2 : (y :: rest)[i + 1] ≠ x := fun h => hx_not_mem (h ▸ List.getElem_mem _)
      have heq1 : f₁ (y :: rest)[i] (y :: rest)[i + 1] = f (y :: rest)[i] (y :: rest)[i + 1] :=
        augmentEdge_eq_of_ne (fun h => hne1 h.1) (fun h => hne2 h.2)
      have heq2 : f₁ (y :: rest)[i + 1] (y :: rest)[i] = f (y :: rest)[i + 1] (y :: rest)[i] :=
        augmentEdge_eq_of_ne (fun h => hne2 h.1) (fun h => hne1 h.2)
      unfold ResidualAdj at horig ⊢
      rw [heq1, heq2]
      exact horig
    have hlast_tail : (y :: rest).getLast? = some b := by simpa using hlast
    obtain ⟨f', hf'_cap, hf'_net⟩ :=
      augment_along_nodup_list (y :: rest) hf₁_cap hnodup_tail hadj_tail rfl hlast_tail
    refine ⟨f', hf'_cap, fun w => ?_⟩
    rw [hf'_net w, augmentEdge_netOutflow hxy w]
    split_ifs <;> omega

private lemma exists_flow_gt_of_residual_path {cap : V → V → ℕ} {s t : V} (hst : s ≠ t)
    {f : V → V → ℕ} (hf : IsFlow cap s t f)
    (hpath : Relation.ReflTransGen (ResidualAdj cap f) s t) :
    ∃ f' : V → V → ℕ, IsFlow cap s t f' ∧ flowValue s f + 1 ≤ flowValue s f' := by
  obtain ⟨l, hnodup, hadj, hhead, hlast⟩ := exists_nodup_path_of_reflTransGen hpath
  obtain ⟨f', hf'_cap, hf'_net⟩ := augment_along_nodup_list l hf.1 hnodup hadj hhead hlast
  refine ⟨f', ⟨hf'_cap, fun v hvs hvt => ?_⟩, ?_⟩
  · have hnet := hf'_net v
    simp only [hvs, hvt, ↓reduceIte, add_zero, sub_zero] at hnet
    have hcons : (∑ u : V, (f u v : ℤ)) = ∑ u : V, (f v u : ℤ) := by
      exact_mod_cast hf.2 v hvs hvt
    have hnet0 : netOutflow f v = 0 := by simp [netOutflow, hcons]
    rw [hnet0] at hnet
    have hnet' : (∑ u : V, (f' v u : ℤ)) = ∑ u : V, (f' u v : ℤ) := by
      simp only [netOutflow] at hnet
      omega
    exact_mod_cast hnet'.symm
  · have hnet := hf'_net s
    simp only [↓reduceIte, hst, sub_zero] at hnet
    change netOutflow f s + 1 ≤ netOutflow f' s
    omega

end MaxFlowMinCut

public section

namespace MaxFlowMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Weak duality**: for every valid `s-t` flow `f` and every `s-t` cut `S` (`s ∈ S`, `t ∉ S`),
the value of `f` is at most the capacity of `S`. -/
theorem flowValue_le_cutCapacity {cap : V → V → ℕ} {s t : V} {f : V → V → ℕ}
    (hf : IsFlow cap s t f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    flowValue s f ≤ (cutCapacity cap S : ℤ) := by
  rw [flowValue_eq_cut_net_flow hf hs ht]
  have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) ≤ (cutCapacity cap S : ℤ) := by
    unfold cutCapacity
    push_cast
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    exact_mod_cast hf.1 u v
  have h2 : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

/-- **Max-flow min-cut theorem**: in any finite capacitated network `(V, cap, s, t)` with `s ≠ t`,
there exist a valid `s-t` flow `f` and an `s-t` cut `S` (`s ∈ S`, `t ∉ S`) whose flow value equals
the cut capacity (`flowValue s f = cutCapacity cap S`). Combined with `flowValue_le_cutCapacity`,
`f` is a maximum flow and `S` is a minimum cut. -/
theorem max_flow_min_cut (cap : V → V → ℕ) {s t : V} (hst : s ≠ t) :
    ∃ (f : V → V → ℕ) (S : Finset V),
      IsFlow cap s t f ∧ s ∈ S ∧ t ∉ S ∧ flowValue s f = (cutCapacity cap S : ℤ) := by
  classical
  let M : ℕ := cutCapacity cap {s}
  have hbound : ∀ f : V → V → ℕ, IsFlow cap s t f → flowValue s f ≤ (M : ℤ) := by
    intro f hf
    exact flowValue_le_cutCapacity hf (Finset.mem_singleton_self s)
      (by simp [hst.symm])
  suffices ∀ k : ℕ, ∀ f : V → V → ℕ, IsFlow cap s t f →
      (M : ℤ) - flowValue s f ≤ (k : ℤ) →
      ∃ (f' : V → V → ℕ) (S : Finset V),
        IsFlow cap s t f' ∧ s ∈ S ∧ t ∉ S ∧ flowValue s f' = (cutCapacity cap S : ℤ) by
    have hf0 : IsFlow cap s t (fun _ _ => 0) := ⟨fun _ _ => Nat.zero_le _, fun _ _ _ => by simp⟩
    have hv0 : flowValue s (fun _ _ => 0) = 0 := by simp [flowValue]
    exact this M (fun _ _ => 0) hf0 (by omega)
  intro k
  induction k with
  | zero =>
    intro f hf hle
    have hle_M := hbound f hf
    refine ⟨f, {s}, hf, Finset.mem_singleton_self s, by simp [hst.symm], ?_⟩
    change flowValue s f = (M : ℤ)
    omega
  | succ k ih =>
    intro f hf hle
    by_cases hpath : Relation.ReflTransGen (ResidualAdj cap f) s t
    · obtain ⟨f', hf', hinc⟩ := exists_flow_gt_of_residual_path hst hf hpath
      exact ih f' hf' (by omega)
    · let S : Finset V :=
        Finset.univ.filter (fun v => Relation.ReflTransGen (ResidualAdj cap f) s v)
      have hs : s ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.ReflTransGen.refl
      have ht : t ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpath
      refine ⟨f, S, hf, hs, ht, ?_⟩
      rw [flowValue_eq_cut_net_flow hf hs ht]
      have hsat : ∀ u ∈ S, ∀ v ∈ Sᶜ, f u v = cap u v ∧ f v u = 0 := by
        intro u hu v hv
        have hu_reach : Relation.ReflTransGen (ResidualAdj cap f) s u :=
          (Finset.mem_filter.mp hu).2
        have hv_not_reach : ¬ Relation.ReflTransGen (ResidualAdj cap f) s v := by
          intro hreach
          have : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hreach⟩
          exact (Finset.mem_compl.mp hv) this
        have hnot_res : ¬ ResidualAdj cap f u v := fun hres =>
          hv_not_reach (Relation.ReflTransGen.tail hu_reach hres)
        unfold ResidualAdj at hnot_res
        push Not at hnot_res
        have hle_uv := hf.1 u v
        omega
      have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) = (cutCapacity cap S : ℤ) := by
        unfold cutCapacity
        push_cast
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        rw [(hsat u hu v hv).1]
      have h2 : (∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        rw [(hsat u hu v hv).2, Nat.cast_zero]
      rw [h1, h2, sub_zero]

end MaxFlowMinCut

end
