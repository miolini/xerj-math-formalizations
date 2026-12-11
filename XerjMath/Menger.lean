/-
Menger's theorem (1927): both the edge-connectivity form (maximum number of pairwise
edge-disjoint `s-t` paths equals minimum `s-t` edge cut) and the vertex-connectivity form
(for non-adjacent `s, t`, maximum number of pairwise internally vertex-disjoint `s-t` paths
equals minimum `s-t` vertex separator).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

public section

namespace Menger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An `s-t` **edge cut** in `G` is a subset `F ⊆ G.edgeFinset` that intersects the edge set
of every `s-t` walk in `G`. -/
def IsEdgeCut (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ w : G.Walk s t, ∃ e ∈ w.edges, e ∈ F

/-- A family of `k` walks `P : Fin k → G.Walk s t` is **pairwise edge-disjoint** if each `P i`
is a simple path and distinct paths share no edges. -/
def PairwiseEdgeDisjoint (G : SimpleGraph V) {s t : V} {k : ℕ}
    (P : Fin k → G.Walk s t) : Prop :=
  (∀ i : Fin k, (P i).IsPath) ∧
    ∀ i j : Fin k, i ≠ j → ∀ e : Sym2 V, e ∈ (P i).edges → e ∉ (P j).edges

/-- An `s-t` **vertex separator** (vertex cut) in `G` is a set `C : Finset V` containing neither
`s` nor `t` that intersects the support of every `s-t` walk in `G`. -/
def IsVertexCut (G : SimpleGraph V) (s t : V) (C : Finset V) : Prop :=
  s ∉ C ∧ t ∉ C ∧ ∀ w : G.Walk s t, ∃ v ∈ w.support, v ∈ C

/-- A family of `k` walks `P : Fin k → G.Walk s t` is **pairwise internally vertex-disjoint** if
each `P i` is a simple path and distinct paths share no vertex other than `s` and `t`. -/
def PairwiseInternallyDisjoint (G : SimpleGraph V) {s t : V} {k : ℕ}
    (P : Fin k → G.Walk s t) : Prop :=
  (∀ i : Fin k, (P i).IsPath) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ≠ s → v ≠ t → v ∈ (P i).support → v ∉ (P j).support

end Menger

end

namespace Menger

open Finset

section FlowDecomposition

variable {W : Type*} [Fintype W] [DecidableEq W]

private def IsFlow (cap : W → W → ℕ) (s t : W) (f : W → W → ℕ) : Prop :=
  (∀ u v : W, f u v ≤ cap u v) ∧
    ∀ v : W, v ≠ s → v ≠ t → ∑ u : W, f u v = ∑ u : W, f v u

private def flowValue (s : W) (f : W → W → ℕ) : ℤ :=
  (∑ v : W, (f s v : ℤ)) - (∑ v : W, (f v s : ℤ))

private def cutCapacity (cap : W → W → ℕ) (S : Finset W) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

private def netOutflow (f : W → W → ℕ) (u : W) : ℤ :=
  (∑ v : W, (f u v : ℤ)) - (∑ v : W, (f v u : ℤ))

private lemma flowValue_eq_cut_net_flow {cap : W → W → ℕ} {s t : W} {f : W → W → ℕ}
    (hf : IsFlow cap s t f) {S : Finset W} (hs : s ∈ S) (ht : t ∉ S) :
    flowValue s f =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) - (∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ)) := by
  have hsum_net : ∑ u ∈ S, netOutflow f u = flowValue s f := by
    rw [Finset.sum_eq_single s]
    · rfl
    · intro u hu hus
      have hut : u ≠ t := fun h => ht (h ▸ hu)
      have hcons_int : (∑ v : W, (f v u : ℤ)) = ∑ v : W, (f u v : ℤ) := by
        exact_mod_cast hf.2 u hus hut
      simp [netOutflow, hcons_int]
    · intro hns; exact absurd hs hns
  rw [← hsum_net]
  have h1 : ∑ u ∈ S, ∑ v : W, (f u v : ℤ) =
      (∑ u ∈ S, ∑ v ∈ S, (f u v : ℤ)) + ∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S (fun v => (f u v : ℤ))).symm
  have h2 : ∑ u ∈ S, ∑ v : W, (f v u : ℤ) =
      (∑ u ∈ S, ∑ v ∈ S, (f v u : ℤ)) + ∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S (fun v => (f v u : ℤ))).symm
  have hcancel : (∑ u ∈ S, ∑ v ∈ S, (f u v : ℤ)) = ∑ u ∈ S, ∑ v ∈ S, (f v u : ℤ) :=
    Finset.sum_comm
  simp only [netOutflow, Finset.sum_sub_distrib, h1, h2, hcancel]
  omega

private lemma flowValue_le_cutCapacity {cap : W → W → ℕ} {s t : W} {f : W → W → ℕ}
    (hf : IsFlow cap s t f) {S : Finset W} (hs : s ∈ S) (ht : t ∉ S) :
    flowValue s f ≤ (cutCapacity cap S : ℤ) := by
  rw [flowValue_eq_cut_net_flow hf hs ht]
  have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) ≤ (cutCapacity cap S : ℤ) := by
    unfold cutCapacity; push_cast
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by exact_mod_cast hf.1 u v
  have h2 : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

private def ResidualAdj (cap : W → W → ℕ) (f : W → W → ℕ) (u v : W) : Prop :=
  f u v < cap u v ∨ 0 < f v u

omit [Fintype W] in
private lemma exists_nodup_path_of_reflTransGen {R : W → W → Prop} {s t : W}
    (h : Relation.ReflTransGen R s t) :
    ∃ l : List W, l.Nodup ∧
      (∀ (i : ℕ) (hi : i + 1 < l.length), R l[i] l[i + 1]) ∧
      l.head? = some s ∧ l.getLast? = some t := by
  induction h with
  | refl =>
    exact ⟨[s], List.nodup_singleton s, fun i hi => by simp at hi, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hnodup, hadj, hhead, hlast⟩ := ih
    by_cases hc : c ∈ l
    · obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hc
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
        | nil => simp at hhead
        | cons x xs => simpa [l'] using hhead
      · rw [List.getLast?_eq_getElem?]
        have hidx : l'.length - 1 = k := by omega
        rw [hidx, List.getElem?_eq_getElem (by omega)]
        simp [l', hlk]
    · refine ⟨l ++ [c], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton c, fun x hx y hy hxy =>
          hc (by simp at hy; rwa [← hy, ← hxy])⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hadj i hilt
        · have hi_eq : i + 1 = l.length := by omega
          have hl_pos : 0 < l.length := by
            cases l with
            | nil => simp at hhead
            | cons _ _ => simp
          have h1 : (l ++ [c])[i] = l[l.length - 1] := by
            rw [List.getElem_append_left (by omega)]
            congr 1; omega
          have h2 : (l ++ [c])[i + 1] = c := by
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq]
          rw [h1, h2]
          have hlast_val : l[l.length - 1] = b := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
            exact Option.some.inj hlast
          rw [hlast_val]
          exact hbc
      · cases l with
        | nil => simp at hhead
        | cons x xs => simpa using hhead
      · simp

omit [Fintype W] [DecidableEq W] in
private lemma mem_zip_tail_iff {l : List W} {u v : W} :
    (u, v) ∈ l.zip l.tail ↔ ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] = u ∧ l[i + 1] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
    refine ⟨i, by omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at heq
    exact heq
  · rintro ⟨i, hi, hu, hv⟩
    refine ⟨i, ?_, ?_⟩
    · simp only [List.length_zip, List.length_tail, lt_min_iff]; omega
    · simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq]
      exact ⟨hu, hv⟩

private def augmentEdge (cap : W → W → ℕ) (f : W → W → ℕ) (a b : W) : W → W → ℕ :=
  if f a b < cap a b then
    fun u v => if u = a ∧ v = b then f u v + 1 else f u v
  else
    fun u v => if u = b ∧ v = a then f u v - 1 else f u v

omit [Fintype W] in
private lemma augmentEdge_le_cap {cap : W → W → ℕ} {f : W → W → ℕ}
    (hcap : ∀ u v, f u v ≤ cap u v) {a b : W} :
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

omit [Fintype W] in
private lemma augmentEdge_eq_of_ne {cap : W → W → ℕ} {f : W → W → ℕ} {a b u v : W}
    (h1 : ¬ (u = a ∧ v = b)) (h2 : ¬ (u = b ∧ v = a)) :
    augmentEdge cap f a b u v = f u v := by
  unfold augmentEdge
  split_ifs <;> simp_all

private lemma augmentEdge_netOutflow {cap : W → W → ℕ} {f : W → W → ℕ}
    {a b : W} (hab : ResidualAdj cap f a b) (w : W) :
    netOutflow (augmentEdge cap f a b) w =
      netOutflow f w + (if w = a then 1 else 0) - (if w = b then 1 else 0) := by
  by_cases hfwd : f a b < cap a b
  · simp only [augmentEdge, hfwd, ↓reduceIte]
    have hout : ∑ v : W, ((if w = a ∧ v = b then f w v + 1 else f w v : ℕ) : ℤ) =
        (∑ v : W, (f w v : ℤ)) + (if w = a then 1 else 0) := by
      by_cases hwa : w = a
      · subst hwa; simp only [true_and, ↓reduceIte]
        have : ∀ v : W, ((if v = b then f w v + 1 else f w v : ℕ) : ℤ) =
            (f w v : ℤ) + (if v = b then 1 else 0) := fun v => by split_ifs <;> simp
        simp_rw [this, Finset.sum_add_distrib]; simp
      · simp [hwa]
    have hin : ∑ v : W, ((if v = a ∧ w = b then f v w + 1 else f v w : ℕ) : ℤ) =
        (∑ v : W, (f v w : ℤ)) + (if w = b then 1 else 0) := by
      by_cases hwb : w = b
      · subst hwb; simp only [and_true, ↓reduceIte]
        have : ∀ v : W, ((if v = a then f v w + 1 else f v w : ℕ) : ℤ) =
            (f v w : ℤ) + (if v = a then 1 else 0) := fun v => by split_ifs <;> simp
        simp_rw [this, Finset.sum_add_distrib]; simp
      · simp [hwb]
    simp only [netOutflow, hout, hin]; omega
  · simp only [augmentEdge, hfwd, ↓reduceIte]
    have hbwd : 0 < f b a := hab.resolve_left hfwd
    have hout : ∑ v : W, ((if w = b ∧ v = a then f w v - 1 else f w v : ℕ) : ℤ) =
        (∑ v : W, (f w v : ℤ)) - (if w = b then 1 else 0) := by
      by_cases hwb : w = b
      · subst hwb; simp only [true_and, ↓reduceIte]
        have : ∀ v : W, ((if v = a then f w v - 1 else f w v : ℕ) : ℤ) =
            (f w v : ℤ) - (if v = a then 1 else 0) := fun v => by
          split_ifs with hva
          · subst hva; omega
          · simp
        simp_rw [this, Finset.sum_sub_distrib]; simp
      · simp [hwb]
    have hin : ∑ v : W, ((if v = b ∧ w = a then f v w - 1 else f v w : ℕ) : ℤ) =
        (∑ v : W, (f v w : ℤ)) - (if w = a then 1 else 0) := by
      by_cases hwa : w = a
      · subst hwa; simp only [and_true, ↓reduceIte]
        have : ∀ v : W, ((if v = b then f v w - 1 else f v w : ℕ) : ℤ) =
            (f v w : ℤ) - (if v = b then 1 else 0) := fun v => by
          split_ifs with hvb
          · subst hvb; omega
          · simp
        simp_rw [this, Finset.sum_sub_distrib]; simp
      · simp [hwa]
    simp only [netOutflow, hout, hin]; omega

private lemma augment_along_nodup_list {cap : W → W → ℕ} :
    ∀ (l : List W) {f : W → W → ℕ} {a b : W},
      (∀ u v, f u v ≤ cap u v) → l.Nodup →
      (∀ (i : ℕ) (hi : i + 1 < l.length), ResidualAdj cap f l[i] l[i + 1]) →
      l.head? = some a → l.getLast? = some b →
      ∃ f' : W → W → ℕ, (∀ u v, f' u v ≤ cap u v) ∧
        (∀ w : W, netOutflow f' w =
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
      rw [heq1, heq2]; exact horig
    obtain ⟨f', hf'_cap, hf'_net⟩ :=
      augment_along_nodup_list (y :: rest) hf₁_cap hnodup_tail hadj_tail rfl (by simpa using hlast)
    refine ⟨f', hf'_cap, fun w => ?_⟩
    rw [hf'_net w, augmentEdge_netOutflow hxy w]
    split_ifs <;> omega

private lemma max_flow_min_cut (cap : W → W → ℕ) {s t : W} (hst : s ≠ t) :
    ∃ (f : W → W → ℕ) (S : Finset W),
      IsFlow cap s t f ∧ s ∈ S ∧ t ∉ S ∧ flowValue s f = (cutCapacity cap S : ℤ) := by
  classical
  let M : ℕ := cutCapacity cap {s}
  have hbound : ∀ f : W → W → ℕ, IsFlow cap s t f → flowValue s f ≤ (M : ℤ) := fun f hf =>
    flowValue_le_cutCapacity hf (Finset.mem_singleton_self s) (by simp [hst.symm])
  suffices ∀ k : ℕ, ∀ f : W → W → ℕ, IsFlow cap s t f →
      (M : ℤ) - flowValue s f ≤ (k : ℤ) →
      ∃ (f' : W → W → ℕ) (S : Finset W),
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
    change flowValue s f = (M : ℤ); omega
  | succ k ih =>
    intro f hf hle
    by_cases hpath : Relation.ReflTransGen (ResidualAdj cap f) s t
    · obtain ⟨l, hnodup, hadj, hhead, hlast⟩ := exists_nodup_path_of_reflTransGen hpath
      obtain ⟨f', hf'_cap, hf'_net⟩ := augment_along_nodup_list l hf.1 hnodup hadj hhead hlast
      have hf' : IsFlow cap s t f' := ⟨hf'_cap, fun v hvs hvt => by
        have hnet := hf'_net v
        simp only [hvs, hvt, ↓reduceIte, add_zero, sub_zero] at hnet
        have hcons : (∑ u : W, (f u v : ℤ)) = ∑ u : W, (f v u : ℤ) := by
          exact_mod_cast hf.2 v hvs hvt
        have hnet0 : netOutflow f v = 0 := by simp [netOutflow, hcons]
        rw [hnet0] at hnet
        have hnet' : (∑ u : W, (f' v u : ℤ)) = ∑ u : W, (f' u v : ℤ) := by
          simp only [netOutflow] at hnet; omega
        exact_mod_cast hnet'.symm⟩
      have hinc : flowValue s f + 1 ≤ flowValue s f' := by
        have hnet := hf'_net s
        simp only [↓reduceIte, hst, sub_zero] at hnet
        change netOutflow f s + 1 ≤ netOutflow f' s; omega
      exact ih f' hf' (by omega)
    · let S : Finset W :=
        Finset.univ.filter (fun v => Relation.ReflTransGen (ResidualAdj cap f) s v)
      have hs : s ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.ReflTransGen.refl
      have ht : t ∉ S := by simp [S, hpath]
      refine ⟨f, S, hf, hs, ht, ?_⟩
      rw [flowValue_eq_cut_net_flow hf hs ht]
      have hsat : ∀ u ∈ S, ∀ v ∈ Sᶜ, f u v = cap u v ∧ f v u = 0 := by
        intro u hu v hv
        have hu_reach : Relation.ReflTransGen (ResidualAdj cap f) s u :=
          (Finset.mem_filter.mp hu).2
        have hnot_res : ¬ ResidualAdj cap f u v := fun hres =>
          (Finset.mem_compl.mp hv)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.tail hu_reach hres⟩)
        unfold ResidualAdj at hnot_res
        push Not at hnot_res
        have hle_uv := hf.1 u v
        omega
      have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) = (cutCapacity cap S : ℤ) := by
        unfold cutCapacity; push_cast
        exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
          rw [(hsat u hu v hv).1]
      have h2 : (∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ)) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
          rw [(hsat u hu v hv).2, Nat.cast_zero]
      rw [h1, h2, sub_zero]

omit [Fintype W] [DecidableEq W] in
private lemma nodup_path_arc_unique_out {l : List W} (hnodup : l.Nodup) {u v₁ v₂ : W}
    (h1 : (u, v₁) ∈ l.zip l.tail) (h2 : (u, v₂) ∈ l.zip l.tail) : v₁ = v₂ := by
  rw [mem_zip_tail_iff] at h1 h2
  obtain ⟨i, hi, hui, hvi⟩ := h1
  obtain ⟨j, hj, huj, hvj⟩ := h2
  have hij : i = j :=
    (List.Nodup.getElem_inj_iff hnodup).mp (hui.trans huj.symm)
  subst hij
  exact hvi.symm.trans hvj

omit [Fintype W] [DecidableEq W] in
private lemma nodup_path_arc_unique_in {l : List W} (hnodup : l.Nodup) {u₁ u₂ v : W}
    (h1 : (u₁, v) ∈ l.zip l.tail) (h2 : (u₂, v) ∈ l.zip l.tail) : u₁ = u₂ := by
  rw [mem_zip_tail_iff] at h1 h2
  obtain ⟨i, hi, hui, hvi⟩ := h1
  obtain ⟨j, hj, huj, hvj⟩ := h2
  have hij : i + 1 = j + 1 :=
    (List.Nodup.getElem_inj_iff hnodup).mp (hvi.trans hvj.symm)
  have : i = j := by omega
  subst this
  exact hui.symm.trans huj

omit [Fintype W] [DecidableEq W] in
private lemma nodup_path_has_in_arc_iff {l : List W} (hnodup : l.Nodup) {s : W}
    (hhead : l.head? = some s) (v : W) :
    (∃ u : W, (u, v) ∈ l.zip l.tail) ↔ v ∈ l ∧ v ≠ s := by
  constructor
  · rintro ⟨u, huv⟩
    rw [mem_zip_tail_iff] at huv
    obtain ⟨i, hi, _, hv⟩ := huv
    refine ⟨hv ▸ List.getElem_mem hi, ?_⟩
    intro hvs
    have hs0 : l[0]'(by omega) = s := by
      cases l with
      | nil => simp at hhead
      | cons x xs => simp at hhead; exact hhead
    have h0eq : (0 : ℕ) = i + 1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hs0.trans (hvs.symm.trans hv.symm))
    omega
  · rintro ⟨hmem, hvs⟩
    obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
    have hk0 : k ≠ 0 := by
      intro hk0; subst hk0
      cases l with
      | nil => simp at hhead
      | cons x xs => simp at hhead hlk; exact hvs (hlk.symm.trans hhead)
    refine ⟨l[k - 1]'(by omega), mem_zip_tail_iff.mpr ⟨k - 1, by omega, rfl, ?_⟩⟩
    have : k - 1 + 1 = k := by omega
    simpa [this] using hlk

omit [Fintype W] [DecidableEq W] in
private lemma nodup_path_has_out_arc_iff {l : List W} (hnodup : l.Nodup) {t : W}
    (hlast : l.getLast? = some t) (u : W) :
    (∃ v : W, (u, v) ∈ l.zip l.tail) ↔ u ∈ l ∧ u ≠ t := by
  constructor
  · rintro ⟨v, huv⟩
    rw [mem_zip_tail_iff] at huv
    obtain ⟨i, hi, hu, _⟩ := huv
    refine ⟨hu ▸ List.getElem_mem (by omega), ?_⟩
    intro hut
    have hlast_val : l[l.length - 1]'(by omega) = t := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    have heq : i = l.length - 1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hu.trans (hut.trans hlast_val.symm))
    omega
  · rintro ⟨hmem, hut⟩
    obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
    have hklast : k + 1 < l.length := by
      by_contra hge
      have hkeq : k = l.length - 1 := by omega
      subst hkeq
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact hut (hlk.symm.trans (Option.some.inj hlast))
    exact ⟨l[k + 1], mem_zip_tail_iff.mpr ⟨k, hklast, hlk, rfl⟩⟩

private lemma exists_flow_path {cap : W → W → ℕ} {s t : W} {f : W → W → ℕ}
    (hf : IsFlow cap s t f) (hpos : 0 < flowValue s f) :
    ∃ l : List W, l.Nodup ∧
      (∀ u v : W, (u, v) ∈ l.zip l.tail → 0 < f u v) ∧
      l.head? = some s ∧ l.getLast? = some t := by
  let R : W → W → Prop := fun u v => 0 < f u v
  have hreach : Relation.ReflTransGen R s t := by
    by_contra hnot
    classical
    let S : Finset W := Finset.univ.filter (fun v => Relation.ReflTransGen R s v)
    have hsS : s ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    have htS : t ∉ S := by simp [S, hnot]
    have hf_self : IsFlow f s t f := ⟨fun _ _ => le_refl _, hf.2⟩
    have hle := flowValue_le_cutCapacity hf_self hsS htS
    have hcap0 : cutCapacity f S = 0 := by
      unfold cutCapacity
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v hv
      by_contra hne
      have huv : R u v := Nat.pos_of_ne_zero hne
      have huR : Relation.ReflTransGen R s u := (Finset.mem_filter.mp hu).2
      have hvR : Relation.ReflTransGen R s v := Relation.ReflTransGen.tail huR huv
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvR⟩)
    rw [hcap0] at hle
    omega
  obtain ⟨l, hnodup, hadj, hhead, hlast⟩ := exists_nodup_path_of_reflTransGen hreach
  refine ⟨l, hnodup, ?_, hhead, hlast⟩
  intro u v huv
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff.mp huv
  exact hadj i hi

private lemma sum_sub_indicator_unique {g : W → ℕ} {P : W → Prop} [DecidablePred P]
    (huniq : ∀ a b : W, P a → P b → a = b) (hpos : ∀ a : W, P a → 0 < g a) :
    (∑ a : W, (if P a then g a - 1 else g a)) =
      (∑ a : W, g a) - if ∃ a : W, P a then 1 else 0 := by
  by_cases hex : ∃ a : W, P a
  · obtain ⟨a₀, ha₀⟩ := hex
    have hiff : ∀ a : W, P a ↔ a = a₀ := fun a =>
      ⟨fun ha => huniq a a₀ ha ha₀, fun h => h ▸ ha₀⟩
    have hsum1 : ∑ a : W, (if P a then g a - 1 else g a) =
        (g a₀ - 1) + ∑ a ∈ Finset.univ.erase a₀, g a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      simp only [ha₀, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hna : ¬ P a := fun h => (Finset.mem_erase.mp ha).1 ((hiff a).mp h)
      simp [hna]
    have hsum2 : ∑ a : W, g a = g a₀ + ∑ a ∈ Finset.univ.erase a₀, g a :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ a₀)).symm
    have hg0 : 0 < g a₀ := hpos a₀ ha₀
    have hex' : ∃ a : W, P a := ⟨a₀, ha₀⟩
    rw [hsum1, hsum2]
    simp only [hex', ↓reduceIte]
    omega
  · simp only [hex, ↓reduceIte, Nat.sub_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hna : ¬ P a := fun h => hex ⟨a, h⟩
    simp [hna]

/-- **Flow decomposition into simple directed paths**: any integer flow `f` of value at least `k`
decomposes into `k` simple directed `s-t` paths whose arc multiplicities are bounded by `f`. -/
private lemma flow_decompose {cap : W → W → ℕ} {s t : W} (hst : s ≠ t) :
    ∀ (k : ℕ) (f : W → W → ℕ),
      IsFlow cap s t f →
      (k : ℤ) ≤ flowValue s f →
      ∃ L : Fin k → List W,
        (∀ i : Fin k, (L i).Nodup ∧ (L i).head? = some s ∧ (L i).getLast? = some t) ∧
        (∀ i : Fin k, ∀ u v : W, (u, v) ∈ (L i).zip (L i).tail → 0 < f u v) ∧
        ∀ u v : W, (Finset.univ.filter (fun i : Fin k => (u, v) ∈ (L i).zip (L i).tail)).card ≤ f u v
  | 0, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ => by simp⟩
  | k + 1, f, hf, hval => by
    have hpos : 0 < flowValue s f := by omega
    obtain ⟨l, hnodup, hpos_l, hhead, hlast⟩ := exists_flow_path hf hpos
    let f₁ : W → W → ℕ := fun u v => if (u, v) ∈ l.zip l.tail then f u v - 1 else f u v
    have hf₁_le : ∀ u v : W, f₁ u v ≤ f u v := fun u v => by
      dsimp only [f₁]; split_ifs <;> omega
    have hf₁_flow : IsFlow cap s t f₁ := by
      refine ⟨fun u v => le_trans (hf₁_le u v) (hf.1 u v), fun v hvs hvt => ?_⟩
      have hin := sum_sub_indicator_unique (g := fun u => f u v)
        (P := fun u => (u, v) ∈ l.zip l.tail)
        (fun _ _ h1 h2 => nodup_path_arc_unique_in hnodup h1 h2)
        (fun u hu => hpos_l u v hu)
      have hout := sum_sub_indicator_unique (g := fun u => f v u)
        (P := fun u => (v, u) ∈ l.zip l.tail)
        (fun _ _ h1 h2 => nodup_path_arc_unique_out hnodup h1 h2)
        (fun u hu => hpos_l v u hu)
      change (∑ u : W, if (u, v) ∈ l.zip l.tail then f u v - 1 else f u v) =
             (∑ u : W, if (v, u) ∈ l.zip l.tail then f v u - 1 else f v u)
      rw [hin, hout, hf.2 v hvs hvt]
      have hiff : (∃ u : W, (u, v) ∈ l.zip l.tail) ↔ (∃ u : W, (v, u) ∈ l.zip l.tail) := by
        rw [nodup_path_has_in_arc_iff hnodup hhead v, nodup_path_has_out_arc_iff hnodup hlast v]
        exact ⟨fun h => ⟨h.1, hvt⟩, fun h => ⟨h.1, hvs⟩⟩
      simp [hiff]
    have hf₁_val : flowValue s f₁ = flowValue s f - 1 := by
      unfold flowValue
      have hin := sum_sub_indicator_unique (g := fun u => f u s)
        (P := fun u => (u, s) ∈ l.zip l.tail)
        (fun _ _ h1 h2 => nodup_path_arc_unique_in hnodup h1 h2)
        (fun u hu => hpos_l u s hu)
      have hout := sum_sub_indicator_unique (g := fun u => f s u)
        (P := fun u => (s, u) ∈ l.zip l.tail)
        (fun _ _ h1 h2 => nodup_path_arc_unique_out hnodup h1 h2)
        (fun u hu => hpos_l s u hu)
      have hno_in : ¬ ∃ u : W, (u, s) ∈ l.zip l.tail := by
        rw [nodup_path_has_in_arc_iff hnodup hhead s]; simp
      have hhas_out : ∃ u : W, (s, u) ∈ l.zip l.tail := by
        rw [nodup_path_has_out_arc_iff hnodup hlast s]
        refine ⟨?_, hst⟩
        cases l with
        | nil => simp at hhead
        | cons x xs => simp at hhead; simp [hhead]
      simp only [hno_in, ↓reduceIte, Nat.sub_zero] at hin
      simp only [hhas_out, ↓reduceIte] at hout
      have hsum_out_pos : 0 < ∑ v : W, f s v := by
        obtain ⟨u, hu⟩ := hhas_out
        exact lt_of_lt_of_le (hpos_l s u hu)
          (Finset.single_le_sum (f := fun v => f s v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
      have hin' : (∑ v : W, (f₁ v s : ℤ)) = ∑ v : W, (f v s : ℤ) := by
        exact_mod_cast hin
      have hout' : (∑ v : W, (f₁ s v : ℤ)) = (∑ v : W, (f s v : ℤ)) - 1 := by
        have hnat : (∑ v : W, f₁ s v) + 1 = ∑ v : W, f s v := by
          change (∑ v : W, if (s, v) ∈ l.zip l.tail then f s v - 1 else f s v) + 1 = _
          rw [hout]; omega
        have hint : (∑ v : W, (f₁ s v : ℤ)) + 1 = ∑ v : W, (f s v : ℤ) := by
          exact_mod_cast hnat
        omega
      omega
    obtain ⟨L', hL'_wf, hL'_pos, hL'_card⟩ :=
      flow_decompose hst k f₁ hf₁_flow (by omega)
    let L : Fin (k + 1) → List W := Fin.cons l L'
    refine ⟨L, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hnodup, hhead, hlast⟩
      · exact hL'_wf
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro u v huv; exact hpos_l u v huv
      · intro j u v huv; exact lt_of_lt_of_le (hL'_pos j u v huv) (hf₁_le u v)
    · intro u v
      have hcard_split :
          (Finset.univ.filter (fun i : Fin (k + 1) => (u, v) ∈ (L i).zip (L i).tail)).card =
          (if (u, v) ∈ l.zip l.tail then 1 else 0) +
          (Finset.univ.filter (fun j : Fin k => (u, v) ∈ (L' j).zip (L' j).tail)).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ]
        simp only [L, Fin.cons_zero, Fin.cons_succ]
        rw [Finset.card_filter]
      rw [hcard_split]
      have hle := hL'_card u v
      dsimp only [f₁] at hle
      by_cases huv : (u, v) ∈ l.zip l.tail
      · simp only [huv, ↓reduceIte] at hle ⊢
        have := hpos_l u v huv
        omega
      · simp only [huv, ↓reduceIte] at hle ⊢
        omega

omit [DecidableEq W] in
/-- Cancel antiparallel flow: `f' u v := f u v - f v u` preserves `IsFlow` and `flowValue`
while ensuring `f' u v = 0 ∨ f' v u = 0` for every pair `(u, v)`. -/
private lemma cancel_antiparallel {cap : W → W → ℕ} {s t : W} {f : W → W → ℕ}
    (hf : IsFlow cap s t f) :
    let f' : W → W → ℕ := fun u v => f u v - f v u
    IsFlow cap s t f' ∧
      flowValue s f' = flowValue s f ∧
      ∀ u v : W, f' u v = 0 ∨ f' v u = 0 := by
  intro f'
  have hdiff : ∀ u v : W, (f' u v : ℤ) - (f' v u : ℤ) = (f u v : ℤ) - (f v u : ℤ) := by
    intro u v
    dsimp only [f']
    omega
  refine ⟨⟨fun u v => le_trans (Nat.sub_le _ _) (hf.1 u v), fun v hvs hvt => ?_⟩, ?_, ?_⟩
  · have hsum_diff : (∑ u : W, (f' u v : ℤ)) - (∑ u : W, (f' v u : ℤ)) =
        (∑ u : W, (f u v : ℤ)) - (∑ u : W, (f v u : ℤ)) := by
      simp_rw [← Finset.sum_sub_distrib, hdiff]
    have hcons : (∑ u : W, (f u v : ℤ)) = ∑ u : W, (f v u : ℤ) := by
      exact_mod_cast hf.2 v hvs hvt
    have hcons' : (∑ u : W, (f' u v : ℤ)) = ∑ u : W, (f' v u : ℤ) := by omega
    exact_mod_cast hcons'
  · unfold flowValue
    simp_rw [← Finset.sum_sub_distrib, hdiff]
  · intro u v
    dsimp only [f']
    omega

end FlowDecomposition

section WalkHelpers

variable {V : Type*}

private lemma list_to_walk {G : SimpleGraph V} :
    ∀ (l : List V) (s t : V),
      (∀ u v : V, (u, v) ∈ l.zip l.tail → G.Adj u v) →
      l.head? = some s → l.getLast? = some t →
      ∃ w : G.Walk s t, w.support = l
  | [], _, _, _, hhead, _ => by simp at hhead
  | [x], s, t, _, hhead, hlast => by
    simp at hhead hlast
    subst hhead; subst hlast
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: xs, s, t, hadj, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hxy : G.Adj x y := hadj x y (by simp)
    have hadj' : ∀ u v : V, (u, v) ∈ (y :: xs).zip (y :: xs).tail → G.Adj u v := fun u v h =>
      hadj u v (List.mem_cons_of_mem _ h)
    have hlast' : (y :: xs).getLast? = some t := by simpa using hlast
    obtain ⟨w', hw'⟩ := list_to_walk (y :: xs) y t hadj' rfl hlast'
    exact ⟨SimpleGraph.Walk.cons hxy w', by simp [hw']⟩

private lemma walk_edges_mem_iff {G : SimpleGraph V} {s t : V} (w : G.Walk s t) (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ u v : V, (u, v) ∈ w.support.zip w.support.tail ∧ e = s(u, v) := by
  induction w with
  | nil => simp
  | @cons a b c h w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.support_cons,
      List.tail_cons]
    cases w' with
    | nil =>
      simp [SimpleGraph.Walk.support_nil]
    | @cons _ d _ h' w'' =>
      simp only [SimpleGraph.Walk.support_cons, List.zip_cons_cons, List.mem_cons,
        Prod.mk.injEq] at ih ⊢
      constructor
      · rintro (rfl | he)
        · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, rfl⟩
        · obtain ⟨u, v, huv, rfl⟩ := ih.mp he
          exact ⟨u, v, Or.inr huv, rfl⟩
      · rintro ⟨u, v, (⟨rfl, rfl⟩ | huv), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨u, v, huv, rfl⟩)

end WalkHelpers

section EdgeMenger

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma walk_crosses_cut {G : SimpleGraph V} {S : Finset V} {s t : V}
    (w : G.Walk s t) (hs : s ∈ S) (ht : t ∉ S) :
    ∃ u v : V, u ∈ S ∧ v ∈ Sᶜ ∧ G.Adj u v ∧ s(u, v) ∈ w.edges := by
  induction w with
  | nil => exact absurd hs ht
  | @cons a b c hab w' ih =>
    by_cases hb : b ∈ S
    · obtain ⟨u, v, hu, hv, hadj, he⟩ := ih hb ht
      exact ⟨u, v, hu, hv, hadj, List.mem_cons_of_mem _ he⟩
    · exact ⟨a, b, hs, Finset.mem_compl.mpr hb, hab, List.mem_cons_self⟩

private lemma edge_menger_strong (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (F : Finset (Sym2 V)),
      PairwiseEdgeDisjoint G P ∧ IsEdgeCut G s t F ∧ F.card = k := by
  let cap : V → V → ℕ := fun u v => if G.Adj u v then 1 else 0
  obtain ⟨f, S, hf, hsS, htS, hval_eq⟩ := max_flow_min_cut cap hst
  set k : ℕ := cutCapacity cap S
  -- Build edge cut F of cardinality k
  let pairs : Finset (V × V) := (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)
  let F : Finset (Sym2 V) := pairs.image (fun p => s(p.1, p.2))
  have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (pairs : Set (V × V)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1.1) hp₂.1.2
  have hF_card : F.card = k := by
    rw [Finset.card_image_of_injOn hinj]
    have hcard_pairs : pairs.card = ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v := by
      simp only [pairs, cap, Finset.card_filter, Finset.sum_product]
    exact hcard_pairs
  have hF_cut : IsEdgeCut G s t F := by
    refine ⟨?_, fun w => ?_⟩
    · intro e he
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp he
      simp only [pairs, Finset.mem_filter] at hp
      exact G.mem_edgeFinset.mpr hp.2
    · obtain ⟨u, v, hu, hv, hadj, he⟩ := walk_crosses_cut w hsS htS
      refine ⟨s(u, v), he, Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩⟩
      simp [pairs, hu, hv, hadj]
  -- Cancel antiparallel flow and decompose into k edge-disjoint paths
  set f' : V → V → ℕ := fun u v => f u v - f v u
  obtain ⟨hf'_flow, hf'_val, hf'_anti⟩ := cancel_antiparallel hf
  change IsFlow cap s t f' at hf'_flow
  change flowValue s f' = flowValue s f at hf'_val
  change ∀ u v : V, f' u v = 0 ∨ f' v u = 0 at hf'_anti
  have hf'_le1 : ∀ u v : V, f' u v ≤ 1 := fun u v => by
    have := hf'_flow.1 u v
    dsimp only [cap] at this
    split_ifs at this <;> omega
  obtain ⟨L, hL_wf, hL_pos, hL_card⟩ := flow_decompose hst k f' hf'_flow (by omega)
  have hL_adj : ∀ (i : Fin k) (u v : V), (u, v) ∈ (L i).zip (L i).tail → G.Adj u v := by
    intro i u v huv
    have h1 := hL_pos i u v huv
    have h2 := hf'_flow.1 u v
    dsimp only [cap] at h2
    by_contra hna
    simp [hna] at h2
    omega
  have hwalks : ∀ i : Fin k, ∃ w : G.Walk s t, w.support = L i := fun i =>
    list_to_walk (L i) s t (hL_adj i) (hL_wf i).2.1 (hL_wf i).2.2
  let P : Fin k → G.Walk s t := fun i => (hwalks i).choose
  have hP_supp : ∀ i : Fin k, (P i).support = L i := fun i => (hwalks i).choose_spec
  refine ⟨k, P, F, ⟨?_, ?_⟩, hF_cut, hF_card⟩
  · intro i
    exact SimpleGraph.Walk.IsPath.mk' (hP_supp i ▸ (hL_wf i).1)
  · intro i j hij e hei hej
    rw [walk_edges_mem_iff, hP_supp] at hei hej
    obtain ⟨u₁, v₁, huv₁, rfl⟩ := hei
    obtain ⟨u₂, v₂, huv₂, heq⟩ := hej
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hsub : ({i, j} : Finset (Fin k)) ⊆
          Finset.univ.filter (fun m : Fin k => (u₁, v₁) ∈ (L m).zip (L m).tail) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> simp [huv₁, huv₂]
      have h2 : 2 ≤ (Finset.univ.filter (fun m : Fin k =>
          (u₁, v₁) ∈ (L m).zip (L m).tail)).card := by
        calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
          _ ≤ _ := Finset.card_le_card hsub
      have := hL_card u₁ v₁
      have := hf'_le1 u₁ v₁
      omega
    · have h1 := hL_pos i u₁ v₁ huv₁
      have h2 := hL_pos j v₁ u₁ huv₂
      rcases hf'_anti u₁ v₁ with h0 | h0 <;> omega

end EdgeMenger

section VertexMenger

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Project a nodup alternating path in `V × Bool` from `(s, true)` to `(t, false)` down to a
simple `s-t` path in `G`, where every internal vertex `v` uses the arc `((v, false), (v, true))`. -/
private lemma split_path_to_walk {G : SimpleGraph V} :
    ∀ (l : List (V × Bool)) (s t : V),
      s ≠ t → l.Nodup →
      (∀ a b : V × Bool, (a, b) ∈ l.zip l.tail →
        (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
        (a.2 = true ∧ b.2 = false ∧ G.Adj a.1 b.1)) →
      l.head? = some (s, true) → l.getLast? = some (t, false) →
      ∃ w : G.Walk s t,
        (∀ v : V, v ∈ w.support → v = s ∨ v = t ∨ ((v, false), (v, true)) ∈ l.zip l.tail) ∧
        w.support.Nodup := by
  intro l
  suffices ∀ (n : ℕ) (l : List (V × Bool)), l.length = n →
      ∀ (s t : V), s ≠ t → l.Nodup →
      (∀ a b : V × Bool, (a, b) ∈ l.zip l.tail →
        (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
        (a.2 = true ∧ b.2 = false ∧ G.Adj a.1 b.1)) →
      l.head? = some (s, true) → l.getLast? = some (t, false) →
      ∃ w : G.Walk s t,
        (∀ v : V, v ∈ w.support → v = s ∨ v = t ∨ ((v, false), (v, true)) ∈ l.zip l.tail) ∧
        w.support.Nodup from this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen s t hst hnodup hadj hhead hlast
    match l with
    | [] => simp at hhead
    | [x] =>
      simp at hhead hlast
      rw [hhead] at hlast
      simp at hlast
    | x :: y :: rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hxy := hadj (s, true) y (by simp)
      rcases hxy with ⟨hfalse, _, _⟩ | ⟨_, hy_false, hs_adj⟩
      · simp at hfalse
      obtain ⟨y₁, hy_eq⟩ : ∃ y₁ : V, y = (y₁, false) := ⟨y.1, Prod.ext rfl hy_false⟩
      subst hy_eq
      match rest with
      | [] =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
          Prod.mk.injEq, and_true] at hlast
        subst hlast
        refine ⟨SimpleGraph.Walk.cons hs_adj SimpleGraph.Walk.nil, ?_, ?_⟩
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, hs_adj.ne]
      | z :: rest' =>
        have hyz := hadj (y₁, false) z (List.mem_cons_of_mem _ (by simp))
        rcases hyz with ⟨_, hz_true, hyz_eq⟩ | ⟨hfalse, _, _⟩
        · obtain ⟨z₁, hz_eq⟩ : ∃ z₁ : V, z = (z₁, true) := ⟨z.1, Prod.ext rfl hz_true⟩
          subst hz_eq
          dsimp only at hyz_eq
          subst hyz_eq
          have hnodup_tail : ((y₁, false) :: (y₁, true) :: rest').Nodup :=
            (List.nodup_cons.mp hnodup).2
          have hnodup' : ((y₁, true) :: rest').Nodup := (List.nodup_cons.mp hnodup_tail).2
          have hadj' : ∀ a b : V × Bool,
              (a, b) ∈ ((y₁, true) :: rest').zip ((y₁, true) :: rest').tail →
              (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
              (a.2 = true ∧ b.2 = false ∧ G.Adj a.1 b.1) := fun a b h =>
            hadj a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          have hlast' : ((y₁, true) :: rest').getLast? = some (t, false) := by simpa using hlast
          have hy1_ne_t : y₁ ≠ t := by
            intro heq; subst heq
            have hmem : (y₁, false) ∈ (y₁, true) :: rest' :=
              List.mem_of_getLast? hlast'
            exact (List.nodup_cons.mp hnodup_tail).1 hmem
          obtain ⟨w', hw'_supp, hw'_nodup⟩ :=
            ih ((y₁, true) :: rest').length (by simp at hlen ⊢; omega)
              ((y₁, true) :: rest') rfl y₁ t hy1_ne_t hnodup' hadj' rfl hlast'
          refine ⟨SimpleGraph.Walk.cons hs_adj w', ?_, ?_⟩
          · intro v hv
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact Or.inl rfl
            · rcases hw'_supp v hv' with rfl | rfl | harc
              · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (by simp)))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ harc)))
          · rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
            refine ⟨?_, hw'_nodup⟩
            intro hs_mem
            rcases hw'_supp s hs_mem with hsy | hst' | harc
            · exact hs_adj.ne hsy
            · exact hst hst'
            · have hmem : (s, true) ∈ (y₁, true) :: rest' := by
                obtain ⟨i, hi, _, h2⟩ := mem_zip_tail_iff.mp harc
                exact h2 ▸ List.getElem_mem hi
              exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem _ hmem)
        · simp at hfalse

omit [Fintype V] in
private lemma walk_hits_vertex_cut {G : SimpleGraph V} {S : Finset (V × Bool)} {t : V}
    (htS : (t, false) ∉ S)
    (hclosed : ∀ u v : V, G.Adj u v → (u, true) ∈ S → (v, false) ∈ S) :
    ∀ {u : V} (w : G.Walk u t), u ≠ t → (u, true) ∈ S →
      ∃ v ∈ w.support, (v, false) ∈ S ∧ (v, true) ∉ S := by
  intro u w
  induction w with
  | nil => intro hne _; exact absurd rfl hne
  | @cons a b c hab w' ih =>
    intro _ haS
    have hb_in : (b, false) ∈ S := hclosed a b hab haS
    by_cases hbt : b = c
    · subst hbt; exact absurd hb_in htS
    · by_cases hb_out : (b, true) ∈ S
      · obtain ⟨v, hv_mem, hv_in, hv_out⟩ := ih htS hbt hb_out
        exact ⟨v, List.mem_cons_of_mem _ hv_mem, hv_in, hv_out⟩
      · exact ⟨b, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w'), hb_in, hb_out⟩

private lemma vertex_menger_strong (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (C : Finset V),
      PairwiseInternallyDisjoint G P ∧ IsVertexCut G s t C ∧ C.card = k := by
  let M : ℕ := Fintype.card V + 1
  let cap : (V × Bool) → (V × Bool) → ℕ := fun a b =>
    if a.2 = false ∧ b.2 = true ∧ a.1 = b.1 then 1
    else if a.2 = true ∧ b.2 = false ∧ G.Adj a.1 b.1 then M
    else 0
  have hs't' : (s, true) ≠ (t, false) := by simp
  obtain ⟨f, S, hf, hsS, htS, hval_eq⟩ := max_flow_min_cut cap hs't'
  -- Upper bound the min-cut by |V| < M using S₀ = {(s, true)} ∪ {(v, false) | v ∉ {s, t}}
  let S₀ : Finset (V × Bool) :=
    Finset.univ.filter (fun p : V × Bool => p = (s, true) ∨ (p.2 = false ∧ p.1 ≠ s ∧ p.1 ≠ t))
  have hsS₀ : (s, true) ∈ S₀ := by simp [S₀]
  have htS₀ : (t, false) ∉ S₀ := by simp [S₀]
  have hcapS₀_lt : cutCapacity cap S₀ < M := by
    have hbound : ∀ a ∈ S₀, ∑ b ∈ S₀ᶜ, cap a b ≤ if a.2 = false then 1 else 0 := by
      intro a ha
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with rfl | ⟨ha_f, ha_s, ha_t⟩
      · simp only [Bool.true_eq_false, ↓reduceIte, Nat.le_zero]
        apply Finset.sum_eq_zero
        intro b hb
        simp only [Finset.mem_compl, S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_and] at hb
        simp only [cap, Bool.true_eq_false, false_and, ↓reduceIte, true_and]
        split_ifs with h2
        · exfalso
          obtain ⟨hb_f, hadj⟩ := h2
          have hbs : b.1 ≠ s := hadj.ne.symm
          have hbt : b.1 ≠ t := fun h => hnadj (h ▸ hadj)
          exact hb.2 hb_f hbs hbt
        · rfl
      · simp only [ha_f, ↓reduceIte]
        calc ∑ b ∈ S₀ᶜ, cap a b
            ≤ ∑ b : V × Bool, cap a b := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = cap a (a.1, true) := by
              rw [Finset.sum_eq_single (a.1, true)]
              · intro b _ hne
                dsimp only [cap]
                split_ifs with h1 h2
                · exfalso; exact hne (Prod.ext h1.2.2.symm h1.2.1)
                · simp [ha_f] at h2
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = 1 := by simp [cap, ha_f]
    calc cutCapacity cap S₀
        = ∑ a ∈ S₀, ∑ b ∈ S₀ᶜ, cap a b := rfl
      _ ≤ ∑ a ∈ S₀, (if a.2 = false then 1 else 0) := Finset.sum_le_sum hbound
      _ = (S₀.filter (fun a => a.2 = false)).card := (Finset.card_filter _ _).symm
      _ ≤ (Finset.univ.image (fun v : V => (v, false))).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter] at ha
          exact Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, Prod.ext rfl ha.2.symm⟩
      _ ≤ Fintype.card V := by
          exact le_trans Finset.card_image_le (by simp)
      _ < M := Nat.lt_succ_self _
  have hcut_lt : cutCapacity cap S < M := by
    have hle := flowValue_le_cutCapacity hf hsS₀ htS₀
    omega
  -- Consequently, no capacity-M arc can cross (S, Sᶜ)
  have hclosed : ∀ u v : V, G.Adj u v → (u, true) ∈ S → (v, false) ∈ S := by
    intro u v hadj huS
    by_contra hvS
    have hge : M ≤ cutCapacity cap S := by
      have hcap_eq : cap (u, true) (v, false) = M := by simp [cap, hadj]
      calc M = cap (u, true) (v, false) := hcap_eq.symm
        _ ≤ ∑ b ∈ Sᶜ, cap (u, true) b :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr hvS)
        _ ≤ ∑ a ∈ S, ∑ b ∈ Sᶜ, cap a b :=
            Finset.single_le_sum (f := fun a => ∑ b ∈ Sᶜ, cap a b) (fun _ _ => Nat.zero_le _) huS
    omega
  -- Define vertex cut C = {v | (v, false) ∈ S ∧ (v, true) ∉ S}
  let C : Finset V := Finset.univ.filter (fun v : V => (v, false) ∈ S ∧ (v, true) ∉ S)
  have hC_card : C.card = cutCapacity cap S := by
    have hrow : ∀ a ∈ S, ∑ b ∈ Sᶜ, cap a b =
        if a.2 = false ∧ (a.1, true) ∉ S then 1 else 0 := by
      intro a ha
      by_cases haf : a.2 = false
      · by_cases hat : (a.1, true) ∈ S
        · simp only [haf, hat, not_true_eq_false, and_false, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          dsimp only [cap]
          split_ifs with h1 h2
          · exfalso
            have hbeq : b = (a.1, true) := Prod.ext h1.2.2.symm h1.2.1
            exact (Finset.mem_compl.mp hb) (hbeq ▸ hat)
          · simp [haf] at h2
          · rfl
        · simp only [haf, hat, not_false_eq_true, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (a.1, true)]
          · simp [cap, haf]
          · intro b _ hne
            dsimp only [cap]
            split_ifs with h1 h2
            · exfalso; exact hne (Prod.ext h1.2.2.symm h1.2.1)
            · simp [haf] at h2
            · rfl
          · intro h; exact absurd (Finset.mem_compl.mpr hat) h
      · have hat : a.2 = true := by cases ha2 : a.2 <;> simp_all
        have hnot : ¬ (a.2 = false ∧ (a.1, true) ∉ S) := fun h => haf h.1
        simp only [hnot, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b hb
        dsimp only [cap]
        split_ifs with h1 h2
        · simp [hat] at h1
        · exfalso
          obtain ⟨_, hb_f, hadj⟩ := h2
          have ha_eq : a = (a.1, true) := Prod.ext rfl hat
          have hb_eq : b = (b.1, false) := Prod.ext rfl hb_f
          exact (Finset.mem_compl.mp hb) (hb_eq ▸ hclosed a.1 b.1 hadj (ha_eq ▸ ha))
        · rfl
    unfold cutCapacity
    rw [Finset.sum_congr rfl hrow]
    have hcard_eq : (∑ a ∈ S, if a.2 = false ∧ (a.1, true) ∉ S then 1 else 0) =
        (S.filter (fun a => a.2 = false ∧ (a.1, true) ∉ S)).card :=
      (Finset.card_filter _ _).symm
    rw [hcard_eq]
    refine Finset.card_bij (fun v _ => (v, false)) ?_ ?_ ?_
    · intro v hv
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [hv.1, hv.2]
    · intro v₁ _ v₂ _ h; exact congrArg Prod.fst h
    · intro a ha
      simp only [Finset.mem_filter] at ha
      have ha_eq : a = (a.1, false) := Prod.ext rfl ha.2.1
      exact ⟨a.1, by simp [C, ha_eq ▸ ha.1, ha.2.2], ha_eq.symm⟩
  have hC_cut : IsVertexCut G s t C := by
    refine ⟨by simp [C, hsS], by simp [C, htS], fun w => ?_⟩
    obtain ⟨v, hv_mem, hv_in, hv_out⟩ := walk_hits_vertex_cut htS hclosed w hst hsS
    exact ⟨v, hv_mem, by simp [C, hv_in, hv_out]⟩
  -- Decompose flow f into k = C.card paths in V × Bool and project to G
  set k : ℕ := C.card
  obtain ⟨L, hL_wf, hL_pos, hL_card⟩ := flow_decompose hs't' k f hf (by omega)
  have hL_adj : ∀ (i : Fin k) (a b : V × Bool), (a, b) ∈ (L i).zip (L i).tail →
      (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
      (a.2 = true ∧ b.2 = false ∧ G.Adj a.1 b.1) := by
    intro i a b hab
    have h1 := hL_pos i a b hab
    have h2 := hf.1 a b
    dsimp only [cap] at h2
    split_ifs at h2 with hc1 hc2
    · exact Or.inl hc1
    · exact Or.inr hc2
    · omega
  have hwalks : ∀ i : Fin k, ∃ w : G.Walk s t,
      (∀ v : V, v ∈ w.support → v = s ∨ v = t ∨ ((v, false), (v, true)) ∈ (L i).zip (L i).tail) ∧
      w.support.Nodup := fun i =>
    split_path_to_walk (L i) s t hst (hL_wf i).1 (hL_adj i) (hL_wf i).2.1 (hL_wf i).2.2
  let P : Fin k → G.Walk s t := fun i => (hwalks i).choose
  have hP_spec : ∀ i : Fin k,
      (∀ v : V, v ∈ (P i).support →
        v = s ∨ v = t ∨ ((v, false), (v, true)) ∈ (L i).zip (L i).tail) ∧
      (P i).support.Nodup := fun i => (hwalks i).choose_spec
  refine ⟨k, P, C, ⟨?_, ?_⟩, hC_cut, rfl⟩
  · intro i
    exact SimpleGraph.Walk.IsPath.mk' (hP_spec i).2
  · intro i j hij v hvs hvt hvi hvj
    have hi_arc : ((v, false), (v, true)) ∈ (L i).zip (L i).tail := by
      rcases (hP_spec i).1 v hvi with rfl | rfl | h
      · exact absurd rfl hvs
      · exact absurd rfl hvt
      · exact h
    have hj_arc : ((v, false), (v, true)) ∈ (L j).zip (L j).tail := by
      rcases (hP_spec j).1 v hvj with rfl | rfl | h
      · exact absurd rfl hvs
      · exact absurd rfl hvt
      · exact h
    have hsub : ({i, j} : Finset (Fin k)) ⊆
        Finset.univ.filter (fun m : Fin k => ((v, false), (v, true)) ∈ (L m).zip (L m).tail) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp [hi_arc, hj_arc]
    have h2 : 2 ≤ (Finset.univ.filter (fun m : Fin k =>
        ((v, false), (v, true)) ∈ (L m).zip (L m).tail)).card := by
      calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle_f := hL_card (v, false) (v, true)
    have hcap1 : f (v, false) (v, true) ≤ 1 := by
      have := hf.1 (v, false) (v, true)
      simpa [cap] using this
    omega

end VertexMenger

end Menger

public section

namespace Menger

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Weak duality for Edge-Menger**: the number of pairwise edge-disjoint `s-t` paths is at
most the cardinality of any `s-t` edge cut. -/
theorem edge_menger_le {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    {P : Fin k → G.Walk s t} {F : Finset (Sym2 V)}
    (hP : PairwiseEdgeDisjoint G P) (hF : IsEdgeCut G s t F) :
    k ≤ F.card := by
  have hex : ∀ i : Fin k, ∃ e : F, e.1 ∈ (P i).edges := fun i => by
    obtain ⟨e, he_walk, he_F⟩ := hF.2 (P i)
    exact ⟨⟨e, he_F⟩, he_walk⟩
  let φ : Fin k → F := fun i => (hex i).choose
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hi : (φ i).1 ∈ (P i).edges := (hex i).choose_spec
    have hj : (φ j).1 ∈ (P j).edges := (hex j).choose_spec
    rw [hij] at hi
    exact hP.2 i j hne (φ j).1 hi hj
  simpa using Fintype.card_le_of_injective φ hφ_inj

/-- **Menger's theorem (edge-connectivity form)**: for any distinct vertices `s ≠ t` in a finite
simple graph `G`, there exist `k : ℕ`, a family of `k` pairwise edge-disjoint `s-t` paths, and an
`s-t` edge cut of cardinality `k` (so maximum edge-disjoint paths = minimum edge cut). -/
theorem edge_menger (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (F : Finset (Sym2 V)),
      PairwiseEdgeDisjoint G P ∧ IsEdgeCut G s t F ∧ F.card = k :=
  edge_menger_strong G hst

omit [Fintype V] [DecidableEq V] in
/-- **Weak duality for Vertex-Menger**: the number of pairwise internally vertex-disjoint `s-t`
paths is at most the cardinality of any `s-t` vertex separator. -/
theorem vertex_menger_le {G : SimpleGraph V} {s t : V} {k : ℕ}
    {P : Fin k → G.Walk s t} {C : Finset V}
    (hP : PairwiseInternallyDisjoint G P) (hC : IsVertexCut G s t C) :
    k ≤ C.card := by
  have hex : ∀ i : Fin k, ∃ v : C, v.1 ∈ (P i).support := fun i => by
    obtain ⟨v, hv_walk, hv_C⟩ := hC.2.2 (P i)
    exact ⟨⟨v, hv_C⟩, hv_walk⟩
  let φ : Fin k → C := fun i => (hex i).choose
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hi : (φ i).1 ∈ (P i).support := (hex i).choose_spec
    have hj : (φ j).1 ∈ (P j).support := (hex j).choose_spec
    have hvs : (φ j).1 ≠ s := fun h => hC.1 (h ▸ (φ j).2)
    have hvt : (φ j).1 ≠ t := fun h => hC.2.1 (h ▸ (φ j).2)
    rw [hij] at hi
    exact hP.2 i j hne (φ j).1 hvs hvt hi hj
  simpa using Fintype.card_le_of_injective φ hφ_inj

/-- **Menger's theorem (vertex-connectivity form)**: for any distinct non-adjacent vertices `s, t`
in a finite simple graph `G`, there exist `k : ℕ`, a family of `k` pairwise internally
vertex-disjoint `s-t` paths, and an `s-t` vertex separator of cardinality `k` (so maximum
internally vertex-disjoint paths = minimum vertex cut). -/
theorem vertex_menger (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (C : Finset V),
      PairwiseInternallyDisjoint G P ∧ IsVertexCut G s t C ∧ C.card = k :=
  vertex_menger_strong G hst hnadj

end Menger

end
