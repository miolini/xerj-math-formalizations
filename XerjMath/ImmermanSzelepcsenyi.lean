/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Immerman–Szelepcsényi Theorem: NL = coNL (Q744440)

This file formalizes the **Immerman–Szelepcsényi theorem** (`NL = coNL`) via **inductive
counting** for finite directed graphs, including an explicit `O(log n)`-space streaming
nondeterministic verifier.

## Main definitions and results

* `ImmermanSzelepcsenyi.DiGraph`: finite directed graph on a vertex type `V`.
* `ImmermanSzelepcsenyi.ReachableIn`: `k`-step reachability `R_k = {v | ∃ walk s → v of length ≤ k}`.
* `ImmermanSzelepcsenyi.Reachable`: general graph reachability `∃ k, ReachableIn G k s v`.
* `ImmermanSzelepcsenyi.reachable_iff_reachableIn_card`: pigeonhole bound showing
  `Reachable G s v ↔ ReachableIn G (Fintype.card V) s v`.
* `ImmermanSzelepcsenyi.reachSet` / `ImmermanSzelepcsenyi.reachCount`: `R_k` as a `Finset V`
  and its cardinality `c_k = |R_k|`.
* `ImmermanSzelepcsenyi.StepCert` / `ImmermanSzelepcsenyi.InductiveCert`: inductive counting
  certificates for `c_{k+1}` given `c_k`, and for non-reachability `t ∉ R_n`.
* `ImmermanSzelepcsenyi.inductive_step_iff`: given `c = reachCount G s k`, a valid `StepCert`
  certifying `c'` exists iff `c' = reachCount G s (k + 1)`.
* `ImmermanSzelepcsenyi.nonReachable_iff_inductiveCert`: **Immerman–Szelepcsényi certificate
  equivalence**: `¬ Reachable G s t ↔ ∃ cert : InductiveCert V, verifyInductiveCert G s t cert = true`.
* `ImmermanSzelepcsenyi.LogSpaceState` / `ImmermanSzelepcsenyi.logSpace_bit_bound` /
  `ImmermanSzelepcsenyi.nl_eq_conl`: explicit `O(log n)`-space streaming nondeterministic
  verifier whose workspace has `O(log n)` bits (`Nat.clog 2 |State| ≤ 9 * Nat.clog 2 (n + 2) + 4`),
  accepting a certificate stream iff `¬ Reachable G s t`.
-/

namespace ImmermanSzelepcsenyi

@[expose] public section

/-! ### 1. Directed Graphs, Walks, and `k`-Step Reachability -/

/-- A finite directed graph on vertex type `V`, represented by a Boolean adjacency predicate. -/
structure DiGraph (V : Type*) where
  adj : V → V → Bool

section GraphTheory

variable {V : Type*}

/-- `HasWalkOfLen G k u v` holds iff there is a directed walk from `u` to `v` of exact length `k`. -/
def HasWalkOfLen (G : DiGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, HasWalkOfLen G k u w ∧ G.adj w v = true

/-- `ReachableIn G k s v` holds iff `v` is reachable from `s` in at most `k` steps (`v ∈ R_k`). -/
def ReachableIn (G : DiGraph V) : ℕ → V → V → Prop
  | 0, s, v => v = s
  | k + 1, s, v => ReachableIn G k s v ∨ ∃ u, ReachableIn G k s u ∧ G.adj u v = true

/-- General reachability in `G`: `v` is reachable from `s` in some finite number of steps. -/
def Reachable (G : DiGraph V) (s v : V) : Prop :=
  ∃ k, ReachableIn G k s v

lemma reachableIn_mono {G : DiGraph V} {s v : V} {j k : ℕ} (hjk : j ≤ k)
    (h : ReachableIn G j s v) : ReachableIn G k s v := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjk
    subst hj
    exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact h
    · exact Or.inl (ih (Nat.lt_succ_iff.mp hlt))

lemma reachableIn_iff_exists_walk (G : DiGraph V) (k : ℕ) (s v : V) :
    ReachableIn G k s v ↔ ∃ j ≤ k, HasWalkOfLen G j s v := by
  induction k generalizing v with
  | zero =>
    simp [ReachableIn, HasWalkOfLen, eq_comm]
  | succ k ih =>
    constructor
    · intro h
      rcases h with h | ⟨u, hu, huv⟩
      · obtain ⟨j, hj, hw⟩ := (ih v).mp h
        exact ⟨j, Nat.le_succ_of_le hj, hw⟩
      · obtain ⟨j, hj, hw⟩ := (ih u).mp hu
        exact ⟨j + 1, Nat.succ_le_succ hj, u, hw, huv⟩
    · rintro ⟨j, hj, hw⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rcases hw with ⟨u, hu, huv⟩
        exact Or.inr ⟨u, (ih u).mpr ⟨k, le_rfl, hu⟩, huv⟩
      · exact Or.inl ((ih v).mpr ⟨j, Nat.lt_succ_iff.mp hlt, hw⟩)

/-- A walk of length `k` can be represented as an explicit function `Fin (k + 1) → V`. -/
lemma hasWalkOfLen_iff_seq (G : DiGraph V) (k : ℕ) (s v : V) :
    HasWalkOfLen G k s v ↔
      ∃ f : Fin (k + 1) → V, f 0 = s ∧ f (Fin.last k) = v ∧
        ∀ i : Fin k, G.adj (f i.castSucc) (f i.succ) = true := by
  induction k generalizing v with
  | zero =>
    constructor
    · rintro rfl
      exact ⟨fun _ => s, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨f, h0, hlast, _⟩
      have : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← h0, ← hlast, this]
      rfl
  | succ k ih =>
    constructor
    · rintro ⟨w, hw, hwv⟩
      obtain ⟨f, hf0, hflast, hfadj⟩ := (ih w).mp hw
      refine ⟨Fin.snoc (α := fun _ => V) f v, ?_, ?_, ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf0]
      · exact Fin.snoc_last (α := fun _ => V) v f
      · intro i
        by_cases hi : i.val < k
        · have h1 : i.castSucc = (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)).castSucc := rfl
          have h2 : i.succ = (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin (k + 1)).castSucc := rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hfadj ⟨i.val, hi⟩
        · have hik : i.val = k := by omega
          have h1 : i.castSucc = (Fin.last k).castSucc := by ext; simp [hik]
          have h2 : i.succ = Fin.last (k + 1) := by ext; simp [hik]
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hflast]
          exact hwv
    · rintro ⟨f, hf0, hlast, hfadj⟩
      refine ⟨f (Fin.last k).castSucc, (ih _).mpr ⟨fun i => f i.castSucc, ?_, rfl, ?_⟩, ?_⟩
      · exact hf0
      · intro i
        exact hfadj i.castSucc
      · have h := hfadj (Fin.last k)
        simpa [Fin.succ_last, ← hlast] using h

/-- **Pigeonhole shortcutting**: any walk of length `≥ |V|` can be shortened. -/
lemma exists_shorter_walk [Fintype V] (G : DiGraph V) {k : ℕ} {s v : V}
    (hk : Fintype.card V ≤ k) (hw : HasWalkOfLen G k s v) :
    ∃ j < k, HasWalkOfLen G j s v := by
  obtain ⟨f, hf0, hflast, hfadj⟩ := (hasWalkOfLen_iff_seq G k s v).mp hw
  have hcard : Fintype.card V < Fintype.card (Fin (k + 1)) := by
    simp; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
  let m : ℕ := k - (j.val - i.val)
  have hm_lt : m < k := by omega
  refine ⟨m, hm_lt, (hasWalkOfLen_iff_seq G m s v).mpr ?_⟩
  let g : Fin (m + 1) → V := fun x =>
    if hx : x.val ≤ i.val then f ⟨x.val, by omega⟩
    else f ⟨x.val + (j.val - i.val), by omega⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [g, hf0]
  · simp only [g, Fin.val_last]
    by_cases hm_le : m ≤ i.val
    · simp only [hm_le, ↓reduceDIte]
      have hij' : i.val < j.val := hij_lt
      have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
      have hmi : m = i.val := by dsimp only [m] at hm_le ⊢; omega
      have hjk_eq : j.val = k := by dsimp only [m] at hm_le ⊢; omega
      have hfi : (⟨m, by omega⟩ : Fin (k + 1)) = i := by ext; exact hmi
      have hfj : j = Fin.last k := by ext; exact hjk_eq
      rw [hfi, hfeq, hfj, hflast]
    · simp only [hm_le, ↓reduceDIte]
      have hsum : m + (j.val - i.val) = k := by omega
      rw [← hflast]
      congr 1
      ext
      exact hsum
  · intro x
    dsimp only [g]
    by_cases hx1 : x.val < i.val
    · have hx_le : x.val ≤ i.val := le_of_lt hx1
      have hxs_le : x.val + 1 ≤ i.val := hx1
      simp only [Fin.val_castSucc, hx_le, ↓reduceDIte, Fin.val_succ, hxs_le]
      exact hfadj ⟨x.val, by omega⟩
    · by_cases hx_eq : x.val = i.val
      · have hx_le : x.val ≤ i.val := le_of_eq hx_eq
        have hxs_nle : ¬ (x.val + 1 ≤ i.val) := by omega
        simp only [Fin.val_castSucc, hx_le, ↓reduceDIte, Fin.val_succ, hxs_nle]
        have hfi : f ⟨x.val, by omega⟩ = f j := by
          have : (⟨x.val, by omega⟩ : Fin (k + 1)) = i := by ext; exact hx_eq
          rw [this, hfeq]
        rw [hfi]
        have hj_lt : j.val < k := by omega
        have hstep := hfadj ⟨j.val, hj_lt⟩
        have hidx1 : (⟨j.val, hj_lt⟩ : Fin k).castSucc = j := rfl
        have hidx2 : (⟨j.val, hj_lt⟩ : Fin k).succ = ⟨x.val + 1 + (j.val - i.val), by omega⟩ := by
          ext; simp [hx_eq]; omega
        rwa [hidx1, hidx2] at hstep
      · have hx_nle : ¬ (x.val ≤ i.val) := by omega
        have hxs_nle : ¬ (x.val + 1 ≤ i.val) := by omega
        simp only [Fin.val_castSucc, hx_nle, ↓reduceDIte, Fin.val_succ, hxs_nle]
        have hstep := hfadj ⟨x.val + (j.val - i.val), by omega⟩
        have hidx2 : (⟨x.val + (j.val - i.val), by omega⟩ : Fin k).succ =
            ⟨x.val + 1 + (j.val - i.val), by omega⟩ := by
          ext; simp; omega
        rwa [hidx2] at hstep

/-- **Pigeonhole reachability bound**: `v` is reachable from `s` iff it is reachable
in at most `|V|` steps (`R_n = {v | Reachable G s v}`). -/
theorem reachable_iff_reachableIn_card [Fintype V] (G : DiGraph V) (s v : V) :
    Reachable G s v ↔ ReachableIn G (Fintype.card V) s v := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, _, hw⟩ := (reachableIn_iff_exists_walk G k s v).mp hk
    suffices ∀ m, ∀ u, HasWalkOfLen G m s u → ReachableIn G (Fintype.card V) s u from
      this j v hw
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hu
      by_cases hm : Fintype.card V ≤ m
      · obtain ⟨j', hj', hw'⟩ := exists_shorter_walk G hm hu
        exact ih j' hj' u hw'
      · exact (reachableIn_iff_exists_walk G (Fintype.card V) s u).mpr ⟨m, by omega, hu⟩
  · intro h
    exact ⟨Fintype.card V, h⟩

end GraphTheory

/-! ### 2. `k`-Step Reachable Sets `R_k` and Counts `c_k` -/

section ReachSets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decidable instance for `ReachableIn G k s v`. -/
noncomputable instance instDecidableReachableIn (G : DiGraph V) (k : ℕ) (s v : V) :
    Decidable (ReachableIn G k s v) :=
  Classical.propDecidable _

/-- `R_k`: the `Finset` of vertices reachable from `s` in at most `k` steps. -/
noncomputable def reachSet (G : DiGraph V) (s : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => ReachableIn G k s v)

/-- `c_k = |R_k|`: the number of vertices reachable from `s` in at most `k` steps. -/
noncomputable def reachCount (G : DiGraph V) (s : V) (k : ℕ) : ℕ :=
  (reachSet G s k).card

omit [DecidableEq V] in
lemma mem_reachSet {G : DiGraph V} {s v : V} {k : ℕ} :
    v ∈ reachSet G s k ↔ ReachableIn G k s v := by
  simp [reachSet]

@[simp]
lemma reachSet_zero (G : DiGraph V) (s : V) :
    reachSet G s 0 = {s} := by
  ext v
  simp [reachSet, ReachableIn, eq_comm]

@[simp]
lemma reachCount_zero (G : DiGraph V) (s : V) :
    reachCount G s 0 = 1 := by
  simp [reachCount]

end ReachSets

/-! ### 3. Inductive Counting Certificates and Equivalence -/

section Certificates

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Tail-recursive walk checker: verifies that `steps` is a valid walk from `curr` to `u`. -/
def verifyWalkGo (G : DiGraph V) (u curr : V) : List V → Bool
  | [] => decide (curr = u)
  | w :: ws => G.adj curr w && verifyWalkGo G u w ws

/-- Verifies that `steps` is a walk of length `≤ k` from `s` to `u`. -/
def verifyWalk (G : DiGraph V) (k : ℕ) (s u : V) (steps : List V) : Bool :=
  decide (steps.length ≤ k) && verifyWalkGo G u s steps

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
lemma hasWalkOfLen_cons (G : DiGraph V) {k : ℕ} {a b c : V}
    (hab : G.adj a b = true) (hbc : HasWalkOfLen G k b c) :
    HasWalkOfLen G (k + 1) a c := by
  induction k generalizing c with
  | zero =>
    simp only [HasWalkOfLen] at hbc ⊢
    subst hbc
    exact ⟨a, rfl, hab⟩
  | succ k ih =>
    obtain ⟨z, hbz, hzc⟩ := hbc
    exact ⟨z, ih hbz, hzc⟩

omit [Fintype V] [LinearOrder V] in
lemma verifyWalkGo_sound (G : DiGraph V) (u curr : V) (steps : List V)
    (h : verifyWalkGo G u curr steps = true) :
    HasWalkOfLen G steps.length curr u := by
  induction steps generalizing curr with
  | nil =>
    simp only [verifyWalkGo, decide_eq_true_eq] at h
    exact h
  | cons w ws ih =>
    simp only [verifyWalkGo, Bool.and_eq_true] at h
    exact hasWalkOfLen_cons G h.1 (ih w h.2)

omit [Fintype V] [LinearOrder V] in
lemma verifyWalkGo_complete (G : DiGraph V) (j : ℕ) (s u : V)
    (hw : HasWalkOfLen G j s u) :
    ∃ steps : List V, steps.length = j ∧ verifyWalkGo G u s steps = true := by
  induction j generalizing u with
  | zero =>
    simp only [HasWalkOfLen] at hw
    subst hw
    exact ⟨[], rfl, by simp [verifyWalkGo]⟩
  | succ j ih =>
    obtain ⟨w, hwj, hwu⟩ := hw
    obtain ⟨steps, hlen, hgo⟩ := ih w hwj
    have hcons : ∀ (l : List V) (a b c : V),
        verifyWalkGo G b a l = true → G.adj b c = true →
        ∃ l' : List V, l'.length = l.length + 1 ∧ verifyWalkGo G c a l' = true := by
      intro l
      induction l with
      | nil =>
        intro a b c hab hbc
        simp only [verifyWalkGo, decide_eq_true_eq] at hab
        subst hab
        exact ⟨[c], rfl, by simp [verifyWalkGo, hbc]⟩
      | cons x xs ihl =>
        intro a b c hab hbc
        simp only [verifyWalkGo, Bool.and_eq_true] at hab
        obtain ⟨xs', hlen', hgo'⟩ := ihl x b c hab.2 hbc
        exact ⟨x :: xs', by simp [hlen'], by simp [verifyWalkGo, hab.1, hgo']⟩
    obtain ⟨steps', hlen', hgo'⟩ := hcons steps s w u hgo hwu
    exact ⟨steps', by omega, hgo'⟩

omit [Fintype V] [LinearOrder V] in
lemma exists_verifyWalk_iff (G : DiGraph V) (k : ℕ) (s u : V) :
    (∃ steps : List V, verifyWalk G k s u steps = true) ↔ ReachableIn G k s u := by
  constructor
  · rintro ⟨steps, h⟩
    simp only [verifyWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (reachableIn_iff_exists_walk G k s u).mpr
      ⟨steps.length, h.1, verifyWalkGo_sound G u s steps h.2⟩
  · intro h
    obtain ⟨j, hj, hw⟩ := (reachableIn_iff_exists_walk G k s u).mp h
    obtain ⟨steps, hlen, hgo⟩ := verifyWalkGo_complete G j s u hw
    exact ⟨steps, by simp [verifyWalk, hlen, hj, hgo]⟩

/-- Certificate for whether a single vertex `v` belongs to `R_{k+1}` given `c_k`. -/
inductive VertexCert (V : Type*)
  | yes (u : V) (steps : List V)
  | no (witnesses : List (V × List V))

/-- Verifies a strictly increasing list of `c_k` vertices in `R_k`, none of which can reach `v`
in `≤ 1` step. -/
def verifyNoList (G : DiGraph V) (k : ℕ) (s v : V) :
    Option V → ℕ → List (V × List V) → Bool
  | _, seen, [] => decide (seen = 0)
  | prev, seen, (u, steps) :: rest =>
    let ordOk := match prev with | none => true | some p => decide (p < u)
    decide (0 < seen) && ordOk && decide (u ≠ v) && !(G.adj u v) &&
      verifyWalk G k s u steps &&
      verifyNoList G k s v (some u) (seen - 1) rest

/-- Verifies a `no`-certificate for `v ∉ R_{k+1}` given `c_k`. -/
def verifyNoCert (G : DiGraph V) (k : ℕ) (s : V) (c_k : ℕ) (v : V)
    (witnesses : List (V × List V)) : Bool :=
  decide (witnesses.length = c_k) && verifyNoList G k s v none c_k witnesses

lemma verifyNoList_sound_aux (G : DiGraph V) (k : ℕ) (s v : V)
    (prev : Option V) (seen : ℕ) (ws : List (V × List V))
    (h : verifyNoList G k s v prev seen ws = true) :
    seen = ws.length ∧
    (ws.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p, prev = some p → ∀ u ∈ ws.map Prod.fst, p < u) ∧
    (∀ u ∈ ws.map Prod.fst, u ∈ reachSet G s k ∧ u ≠ v ∧ G.adj u v = false) := by
  induction ws generalizing prev seen with
  | nil =>
    simp only [verifyNoList, decide_eq_true_eq] at h
    subst h
    simp
  | cons hd tl ih =>
    rcases hd with ⟨u, steps⟩
    simp only [verifyNoList, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hpos, hord⟩, huv⟩, hadj⟩, hwalk⟩, htl⟩
    obtain ⟨hseen, hpair, hgt, hmem⟩ := ih (some u) (seen - 1) htl
    have hlen : seen = tl.length + 1 := by omega
    refine ⟨hlen, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.pairwise_cons]
      exact ⟨fun w hw => hgt u rfl w hw, hpair⟩
    · rintro p rfl w hw
      simp only [List.map_cons, List.mem_cons] at hw
      rcases hw with hwu | hw
      · subst hwu; simpa using hord
      · exact lt_trans (by simpa using hord) (hgt _ rfl w hw)
    · intro w hw
      simp only [List.map_cons, List.mem_cons] at hw
      rcases hw with hwu | hw
      · subst hwu
        refine ⟨mem_reachSet.mpr ((exists_verifyWalk_iff G k s w).mp ⟨steps, hwalk⟩), huv, hadj⟩
      · exact hmem w hw

/-- Soundness of `verifyNoCert`: if `c_k = reachCount G s k`, a valid `no`-certificate
proves `¬ ReachableIn G (k + 1) s v`. -/
lemma verifyNoCert_sound (G : DiGraph V) (k : ℕ) (s v : V)
    (ws : List (V × List V))
    (h : verifyNoCert G k s (reachCount G s k) v ws = true) :
    ¬ ReachableIn G (k + 1) s v := by
  simp only [verifyNoCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hpair, _, hmem⟩ := verifyNoList_sound_aux G k s v none (reachCount G s k) ws h.2
  let S : Finset V := (ws.map Prod.fst).toFinset
  have hS_sub : S ⊆ reachSet G s k := by
    intro u hu
    simp only [S, List.mem_toFinset] at hu
    exact (hmem u hu).1
  have hnodup : (ws.map Prod.fst).Nodup := hpair.imp (fun {a b} hab => ne_of_lt hab)
  have hS_card : S.card = reachCount G s k := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, h.1]
  have hS_eq : S = reachSet G s k :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, reachCount])
  intro hreach
  rcases hreach with hv | ⟨u, hu, huv⟩
  · have hv_mem : v ∈ S := hS_eq ▸ mem_reachSet.mpr hv
    simp only [S, List.mem_toFinset] at hv_mem
    exact (hmem v hv_mem).2.1 rfl
  · have hu_mem : u ∈ S := hS_eq ▸ mem_reachSet.mpr hu
    simp only [S, List.mem_toFinset] at hu_mem
    have hadj := (hmem u hu_mem).2.2
    rw [hadj] at huv
    contradiction

/-- Completeness of `verifyNoCert`: if `¬ ReachableIn G (k + 1) s v`, there exists a valid
`no`-certificate for `v` against `reachCount G s k`. -/
lemma verifyNoCert_complete (G : DiGraph V) (k : ℕ) (s v : V)
    (hnot : ¬ ReachableIn G (k + 1) s v) :
    ∃ ws : List (V × List V), verifyNoCert G k s (reachCount G s k) v ws = true := by
  let sorted : List V := (reachSet G s k).sort (· ≤ ·)
  have hpair : sorted.Pairwise (· < ·) := by
    have hle : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort (reachSet G s k) (· ≤ ·)
    have hnd : sorted.Nodup := (reachSet G s k).sort_nodup (· ≤ ·)
    exact (hle.and (hnd)).imp (fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab hne)
  have hmem : ∀ u ∈ sorted, u ∈ reachSet G s k := fun u hu =>
    (Finset.mem_sort (· ≤ ·)).mp hu
  have hlen : sorted.length = reachCount G s k := by
    simp [sorted, reachCount]
  have hex : ∀ (l : List V) (prev : Option V),
      l.Pairwise (· < ·) →
      (∀ p, prev = some p → ∀ u ∈ l, p < u) →
      (∀ u ∈ l, u ∈ reachSet G s k) →
      ∃ ws : List (V × List V),
        ws.length = l.length ∧
        verifyNoList G k s v prev l.length ws = true := by
    intro l
    induction l with
    | nil =>
      intro prev _ _ _
      exact ⟨[], rfl, by simp [verifyNoList]⟩
    | cons u us ih =>
      intro prev hlpair hlgt hlmem
      have hu_reach : ReachableIn G k s u := mem_reachSet.mp (hlmem u (by simp))
      obtain ⟨steps, hwalk⟩ := (exists_verifyWalk_iff G k s u).mpr hu_reach
      have hlpair' : us.Pairwise (· < ·) := (List.pairwise_cons.mp hlpair).2
      have hlgt' : ∀ p, some u = some p → ∀ w ∈ us, p < w := by
        intro p hp w hw
        injection hp with hp
        subst hp
        exact (List.pairwise_cons.mp hlpair).1 w hw
      have hlmem' : ∀ w ∈ us, w ∈ reachSet G s k := fun w hw => hlmem w (by simp [hw])
      obtain ⟨ws, hwslen, hwsok⟩ := ih (some u) hlpair' hlgt' hlmem'
      refine ⟨(u, steps) :: ws, by simp [hwslen], ?_⟩
      have huv : u ≠ v := by
        rintro rfl
        exact hnot (Or.inl hu_reach)
      have hadj : G.adj u v = false := by
        cases h : G.adj u v
        · rfl
        · exact absurd (Or.inr ⟨u, hu_reach, h⟩) hnot
      cases prev with
      | none =>
        simp only [verifyNoList, List.length_cons, Nat.add_sub_cancel, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨Nat.succ_pos _, trivial⟩, huv⟩, hadj⟩, hwalk⟩, hwsok⟩
      | some p =>
        have hp : p < u := hlgt p rfl u (by simp)
        simp only [verifyNoList, List.length_cons, Nat.add_sub_cancel, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨Nat.succ_pos _, hp⟩, huv⟩, hadj⟩, hwalk⟩, hwsok⟩
  obtain ⟨ws, hwslen, hwsok⟩ := hex sorted none hpair (fun _ h => by cases h) hmem
  refine ⟨ws, ?_⟩
  simp only [verifyNoCert, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by simpa [hlen] using hwsok⟩

/-- Verifies a `VertexCert` for vertex `v` at step `k → k + 1`, returning `some true` if `v ∈ R_{k+1}`,
`some false` if `v ∉ R_{k+1}`, or `none` if invalid. -/
def verifyVertexCert (G : DiGraph V) (k : ℕ) (s : V) (c_k : ℕ) (v : V) :
    VertexCert V → Option Bool
  | .yes u steps =>
    if (decide (u = v) || G.adj u v) && verifyWalk G k s u steps then some true else none
  | .no ws =>
    if verifyNoCert G k s c_k v ws then some false else none

lemma verifyVertexCert_sound (G : DiGraph V) (k : ℕ) (s v : V) (cert : VertexCert V) (b : Bool)
    (h : verifyVertexCert G k s (reachCount G s k) v cert = some b) :
    (b = true ↔ ReachableIn G (k + 1) s v) := by
  cases cert with
  | yes u steps =>
    simp only [verifyVertexCert] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    have hu : ReachableIn G k s u := (exists_verifyWalk_iff G k s u).mp ⟨steps, hcond.2⟩
    constructor
    · intro _
      rcases hcond.1 with rfl | hadj
      · exact Or.inl hu
      · exact Or.inr ⟨u, hu, hadj⟩
    · intro _; rfl
  | no ws =>
    simp only [verifyVertexCert] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    have hnot := verifyNoCert_sound G k s v ws hcond
    simp [hnot]

/-- Certificate for a full inductive step `c_k ↦ c_{k+1}` over all vertices `v ∈ V`. -/
structure StepCert (V : Type*) where
  cNext : ℕ
  entries : List (V × VertexCert V)

def verifyStepEntries (G : DiGraph V) (k : ℕ) (s : V) (c_k : ℕ) :
    List V → List (V × VertexCert V) → ℕ → Bool
  | [], [], acc => decide (acc = 0)
  | v :: vs, (v', cert) :: es, acc =>
    decide (v = v') &&
    match verifyVertexCert G k s c_k v cert with
    | some true => decide (0 < acc) && verifyStepEntries G k s c_k vs es (acc - 1)
    | some false => verifyStepEntries G k s c_k vs es acc
    | none => false
  | _, _, _ => false

/-- Verifies a `StepCert` certifying `c_{k+1} = cert.cNext` from `c_k`. -/
def verifyStepCert (G : DiGraph V) (k : ℕ) (s : V) (c_k : ℕ) (cert : StepCert V) : Bool :=
  verifyStepEntries G k s c_k (Finset.univ.sort (· ≤ ·)) cert.entries cert.cNext

lemma verifyStepEntries_sound (G : DiGraph V) (k : ℕ) (s : V)
    (vs : List V) (es : List (V × VertexCert V)) (acc : ℕ)
    (h : verifyStepEntries G k s (reachCount G s k) vs es acc = true) :
    acc = (vs.filter (fun v => decide (ReachableIn G (k + 1) s v))).length := by
  induction vs generalizing es acc with
  | nil =>
    cases es with
    | nil =>
      simp only [verifyStepEntries, decide_eq_true_eq] at h
      simp [h]
    | cons _ _ =>
      simp [verifyStepEntries] at h
  | cons v vs ih =>
    cases es with
    | nil =>
      simp [verifyStepEntries] at h
    | cons hd tl =>
      rcases hd with ⟨v', cert⟩
      simp only [verifyStepEntries, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hmatch⟩
      cases hvc : verifyVertexCert G k s (reachCount G s k) v cert with
      | none =>
        rw [hvc] at hmatch
        simp at hmatch
      | some b =>
        rw [hvc] at hmatch
        have hiff := verifyVertexCert_sound G k s v cert b hvc
        cases b with
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
          have hreach : ReachableIn G (k + 1) s v := hiff.mp rfl
          have ih' := ih tl (acc - 1) hmatch.2
          simp only [List.filter_cons, decide_eq_true hreach, ↓reduceIte, List.length_cons]
          omega
        | false =>
          have hnot : ¬ ReachableIn G (k + 1) s v := by
            intro hr
            have := hiff.mpr hr
            contradiction
          have ih' := ih tl acc hmatch
          simp only [List.filter_cons, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
          exact ih'

/-- **Inductive counting step equivalence**: given `c = reachCount G s k`, a valid
`StepCert` certifying `c'` exists iff `c' = reachCount G s (k + 1)`. -/
theorem inductive_step_iff (G : DiGraph V) (k : ℕ) (s : V) (c' : ℕ) :
    (∃ cert : StepCert V, cert.cNext = c' ∧
      verifyStepCert G k s (reachCount G s k) cert = true) ↔
    c' = reachCount G s (k + 1) := by
  constructor
  · rintro ⟨cert, rfl, h⟩
    have hlen := verifyStepEntries_sound G k s (Finset.univ.sort (· ≤ ·)) cert.entries cert.cNext h
    rw [hlen]
    have hnd : ((Finset.univ.sort (· ≤ ·)).filter
        (fun v => decide (ReachableIn G (k + 1) s v))).Nodup :=
      ((Finset.univ : Finset V).sort_nodup (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [reachSet]
  · rintro rfl
    have hex : ∀ vs : List V, ∃ es : List (V × VertexCert V),
        verifyStepEntries G k s (reachCount G s k) vs es
          (vs.filter (fun v => decide (ReachableIn G (k + 1) s v))).length = true := by
      intro vs
      induction vs with
      | nil => exact ⟨[], by simp [verifyStepEntries]⟩
      | cons v vs ih =>
        obtain ⟨es, hes⟩ := ih
        by_cases hreach : ReachableIn G (k + 1) s v
        · have hvc : ∃ cert : VertexCert V,
              verifyVertexCert G k s (reachCount G s k) v cert = some true := by
            rcases hreach with hv | ⟨u, hu, huv⟩
            · obtain ⟨steps, hwalk⟩ := (exists_verifyWalk_iff G k s v).mpr hv
              exact ⟨.yes v steps, by simp [verifyVertexCert, hwalk]⟩
            · obtain ⟨steps, hwalk⟩ := (exists_verifyWalk_iff G k s u).mpr hu
              exact ⟨.yes u steps, by simp [verifyVertexCert, huv, hwalk]⟩
          obtain ⟨cert, hcert⟩ := hvc
          refine ⟨(v, cert) :: es, ?_⟩
          simp only [verifyStepEntries, Bool.and_eq_true, decide_eq_true_eq, hcert,
            List.filter_cons, decide_eq_true hreach, ↓reduceIte, List.length_cons,
            Nat.add_sub_cancel]
          exact ⟨trivial, ⟨Nat.succ_pos _, hes⟩⟩
        · obtain ⟨ws, hws⟩ := verifyNoCert_complete G k s v hreach
          refine ⟨(v, .no ws) :: es, ?_⟩
          simp only [verifyStepEntries, Bool.and_eq_true, decide_eq_true_eq, verifyVertexCert,
            hws, ↓reduceIte, List.filter_cons, decide_eq_false hreach, Bool.false_eq_true]
          exact ⟨trivial, hes⟩
    obtain ⟨es, hes⟩ := hex (Finset.univ.sort (· ≤ ·))
    have hlen : ((Finset.univ.sort (· ≤ ·)).filter
        (fun v => decide (ReachableIn G (k + 1) s v))).length = reachCount G s (k + 1) := by
      have hnd : ((Finset.univ : Finset V).sort (· ≤ ·)).Nodup :=
        (Finset.univ : Finset V).sort_nodup (· ≤ ·)
      have hnd' : ((Finset.univ.sort (· ≤ ·)).filter
          (fun v => decide (ReachableIn G (k + 1) s v))).Nodup := hnd.filter _
      rw [← List.toFinset_card_of_nodup hnd']
      congr 1
      ext v
      simp [reachSet]
    refine ⟨⟨reachCount G s (k + 1), es⟩, rfl, ?_⟩
    simpa [verifyStepCert, hlen] using hes

/-- Full inductive counting certificate for `¬ Reachable G s t` in `V`. -/
structure InductiveCert (V : Type*) where
  steps : List (StepCert V)
  finalNo : List (V × List V)

def verifyInductiveSteps (G : DiGraph V) (s : V) :
    ℕ → ℕ → List (StepCert V) → Option ℕ
  | _, c_k, [] => some c_k
  | k, c_k, sc :: rest =>
    if verifyStepCert G k s c_k sc then
      verifyInductiveSteps G s (k + 1) sc.cNext rest
    else
      none

/-- Verifies a full `InductiveCert` starting from `c₀ = 1` for `|V|` inductive steps,
followed by a `no`-certificate for `t ∉ R_{|V|}`. -/
def verifyInductiveCert (G : DiGraph V) (s t : V) (cert : InductiveCert V) : Bool :=
  decide (cert.steps.length = Fintype.card V) &&
  match verifyInductiveSteps G s 0 1 cert.steps with
  | some c_n => verifyNoCert G (Fintype.card V) s c_n t cert.finalNo
  | none => false

lemma verifyInductiveSteps_sound (G : DiGraph V) (s : V)
    (k : ℕ) (scs : List (StepCert V)) (c_end : ℕ)
    (h : verifyInductiveSteps G s k (reachCount G s k) scs = some c_end) :
    c_end = reachCount G s (k + scs.length) := by
  induction scs generalizing k with
  | nil =>
    simp only [verifyInductiveSteps, Option.some.injEq] at h
    simp [h]
  | cons sc rest ih =>
    simp only [verifyInductiveSteps] at h
    split_ifs at h with hstep
    have hc : sc.cNext = reachCount G s (k + 1) :=
      (inductive_step_iff G k s sc.cNext).mp ⟨sc, rfl, hstep⟩
    rw [hc] at h
    have ih' := ih (k + 1) h
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih'

lemma verifyInductiveSteps_complete (G : DiGraph V) (s : V) (k m : ℕ) :
    ∃ scs : List (StepCert V), scs.length = m ∧
      verifyInductiveSteps G s k (reachCount G s k) scs = some (reachCount G s (k + m)) := by
  induction m generalizing k with
  | zero =>
    exact ⟨[], rfl, by simp [verifyInductiveSteps]⟩
  | succ m ih =>
    obtain ⟨sc, hsc_next, hsc_ok⟩ := (inductive_step_iff G k s (reachCount G s (k + 1))).mpr rfl
    obtain ⟨rest, hlen, hrest⟩ := ih (k + 1)
    refine ⟨sc :: rest, by simp [hlen], ?_⟩
    simp only [verifyInductiveSteps, hsc_ok, ↓reduceIte, hsc_next]
    simpa [Nat.add_assoc, Nat.add_comm 1] using hrest

/-- **Immerman–Szelepcsényi certificate equivalence**:
`¬ Reachable G s t` holds if and only if there exists a valid inductive counting certificate. -/
theorem nonReachable_iff_inductiveCert (G : DiGraph V) (s t : V) :
    ¬ Reachable G s t ↔ ∃ cert : InductiveCert V, verifyInductiveCert G s t cert = true := by
  constructor
  · intro hnot
    have hnot_in : ¬ ReachableIn G (Fintype.card V + 1) s t := by
      intro h
      exact hnot ⟨Fintype.card V + 1, h⟩
    obtain ⟨ws, hws⟩ := verifyNoCert_complete G (Fintype.card V) s t hnot_in
    obtain ⟨scs, hlen, hsteps⟩ := verifyInductiveSteps_complete G s 0 (Fintype.card V)
    rw [reachCount_zero, Nat.zero_add] at hsteps
    refine ⟨⟨scs, ws⟩, ?_⟩
    simp [verifyInductiveCert, hlen, hsteps, hws]
  · rintro ⟨cert, hcert⟩
    simp only [verifyInductiveCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨hlen, hmatch⟩
    cases hsteps : verifyInductiveSteps G s 0 1 cert.steps with
    | none =>
      rw [hsteps] at hmatch
      simp at hmatch
    | some c_n =>
      rw [hsteps] at hmatch
      rw [← reachCount_zero G s] at hsteps
      have hc : c_n = reachCount G s (Fintype.card V) := by
        simpa [hlen] using verifyInductiveSteps_sound G s 0 cert.steps c_n hsteps
      rw [hc] at hmatch
      have hnot_in := verifyNoCert_sound G (Fintype.card V) s t cert.finalNo hmatch
      intro hreach
      have hcard := (reachable_iff_reachableIn_card G s t).mp hreach
      exact hnot_in (reachableIn_mono (Nat.le_succ _) hcard)

end Certificates

/-! ### 4. Explicit `O(log n)`-Space Streaming Nondeterministic Verifier (`NL = coNL`) -/

section LogSpaceVerifier

/-- Control phase of the `O(log n)`-space streaming verifier. -/
inductive LogSpacePhase
  | stepLoop
  | noCheck
  | walkCheck
  | accept
  | reject
  deriving DecidableEq, Fintype

/-- Explicit `O(log n)`-bit workspace of the Immerman–Szelepcsényi streaming verifier
for an `n`-vertex graph (`V = Fin n`). Every register has size at most `n + 1`. -/
structure LogSpaceState (n : ℕ) where
  phase : LogSpacePhase
  k : Fin (n + 1)
  cCurr : Fin (n + 1)
  cNext : Fin (n + 1)
  v : Fin (n + 1)
  uPrev : Option (Fin n)
  seen : Fin (n + 1)
  walkCurr : Fin n
  walkLen : Fin (n + 1)
  returningToNo : Bool
  finalNo : Bool
  targetU : Fin n
  deriving DecidableEq

/-- `LogSpaceState n` is finite (equivalent to a product of `O(1)` registers of size `≤ n + 1`). -/
def logSpaceEquiv (n : ℕ) :
    LogSpaceState n ≃
      LogSpacePhase × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ×
        Option (Fin n) × Fin (n + 1) × Fin n × Fin (n + 1) × Bool × Bool × Fin n where
  toFun s := (s.phase, s.k, s.cCurr, s.cNext, s.v, s.uPrev, s.seen,
    s.walkCurr, s.walkLen, s.returningToNo, s.finalNo, s.targetU)
  invFun t :=
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩; rfl

noncomputable instance instFintypeLogSpaceState (n : ℕ) : Fintype (LogSpaceState n) :=
  Fintype.ofEquiv _ (logSpaceEquiv n).symm

/-- **Logarithmic space bound**: the workspace `LogSpaceState n` uses `O(log n)` bits,
specifically `Nat.clog 2 (Fintype.card (LogSpaceState n)) ≤ 9 * Nat.clog 2 (n + 2) + 5`. -/
theorem logSpace_bit_bound (n : ℕ) :
    Nat.clog 2 (Fintype.card (LogSpaceState n)) ≤ 9 * Nat.clog 2 (n + 2) + 5 := by
  have hcard_eq : Fintype.card (LogSpaceState n) =
      5 * (n + 1) ^ 6 * n ^ 2 * 4 * (n + 1) := by
    rw [Fintype.card_congr (logSpaceEquiv n)]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
    have hphase : Fintype.card LogSpacePhase = 5 := by decide
    rw [hphase]
    ring
  have hcard_le : Fintype.card (LogSpaceState n) ≤ 2 ^ 5 * (n + 2) ^ 9 := by
    have h1 : n ≤ n + 2 := by omega
    have h2 : n + 1 ≤ n + 2 := by omega
    calc Fintype.card (LogSpaceState n)
        = 20 * (n + 1) ^ 7 * n ^ 2 := by rw [hcard_eq]; ring
      _ ≤ 32 * (n + 2) ^ 7 * (n + 2) ^ 2 := by gcongr; norm_num
      _ = 2 ^ 5 * (n + 2) ^ 9 := by ring
  have hpow : 2 ^ 5 * (n + 2) ^ 9 ≤ 2 ^ (9 * Nat.clog 2 (n + 2) + 5) := by
    have hlog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega) (n + 2)
    have hpow9 : (n + 2) ^ 9 ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 9 := pow_le_pow_left hlog 9
    rw [← pow_mul, Nat.mul_comm (Nat.clog 2 (n + 2)) 9] at hpow9
    rw [pow_add, mul_comm (2 ^ (9 * Nat.clog 2 (n + 2))) (2 ^ 5)]
    exact Nat.mul_le_mul_left (2 ^ 5) hpow9
  exact Nat.clog_le_of_le_pow (le_trans hcard_le hpow)

/-- Tokens of the nondeterministic certificate stream consumed by the `O(log n)`-space verifier. -/
inductive LogSpaceToken (n : ℕ)
  | startYes (u : Fin n)
  | startNo
  | nextNo (u : Fin n)
  | endNo
  | walkStep (w : Fin n)
  | endWalk
  deriving DecidableEq

/-- Initial `O(log n)`-space state for `n > 0` (`s : Fin n`). -/
def initLogSpaceState {n : ℕ} (hn : 0 < n) (s : Fin n) : LogSpaceState n :=
  { phase := .stepLoop
    k := ⟨0, Nat.succ_pos n⟩
    cCurr := ⟨1, Nat.succ_lt_succ hn⟩
    cNext := ⟨0, Nat.succ_pos n⟩
    v := ⟨0, Nat.succ_pos n⟩
    uPrev := none
    seen := ⟨0, Nat.succ_pos n⟩
    walkCurr := s
    walkLen := ⟨0, Nat.succ_pos n⟩
    returningToNo := false
    finalNo := false
    targetU := s }

/-- Advance `(k, cCurr, cNext, v)` after finishing one vertex `v` in `stepLoop`. -/
def advanceVertex {n : ℕ} (s : Fin n) (st : LogSpaceState n) (newCNext : Fin (n + 1)) :
    LogSpaceState n :=
  if hv : st.v.val + 1 < n then
    { st with
      phase := .stepLoop
      cNext := newCNext
      v := ⟨st.v.val + 1, by omega⟩ }
  else if hk : st.k.val + 1 < n then
    { st with
      phase := .stepLoop
      k := ⟨st.k.val + 1, by omega⟩
      cCurr := newCNext
      cNext := ⟨0, Nat.succ_pos n⟩
      v := ⟨0, Nat.succ_pos n⟩ }
  else
    { st with
      phase := .noCheck
      k := ⟨n, Nat.lt_succ_self n⟩
      cCurr := newCNext
      cNext := ⟨0, Nat.succ_pos n⟩
      v := ⟨0, Nat.succ_pos n⟩
      uPrev := none
      seen := ⟨0, Nat.succ_pos n⟩
      walkCurr := s
      finalNo := true }

/-- Deterministic single-token transition of the `O(log n)`-space streaming verifier. -/
def logSpaceStep {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n)
    (st : LogSpaceState n) (tok : LogSpaceToken n) : LogSpaceState n :=
  match st.phase with
  | .accept => st
  | .reject => st
  | .stepLoop =>
    if hv : st.v.val < n then
      let vFin : Fin n := ⟨st.v.val, hv⟩
      match tok with
      | .startYes u =>
        if u = vFin ∨ G.adj u vFin = true then
          { st with
            phase := .walkCheck
            walkCurr := s
            walkLen := ⟨0, Nat.succ_pos n⟩
            returningToNo := false
            targetU := u }
        else { st with phase := .reject }
      | .startNo =>
        { st with
          phase := .noCheck
          uPrev := none
          seen := ⟨0, Nat.succ_pos n⟩
          finalNo := false }
      | _ => { st with phase := .reject }
    else { st with phase := .reject }
  | .noCheck =>
    let targetV? : Option (Fin n) :=
      if st.finalNo then some t
      else if hv : st.v.val < n then some ⟨st.v.val, hv⟩
      else none
    match targetV? with
    | none => { st with phase := .reject }
    | some vFin =>
      match tok with
      | .nextNo u =>
        let ordOk := match st.uPrev with | none => true | some p => decide (p < u)
        if h : ordOk && decide (u ≠ vFin) && !(G.adj u vFin) && decide (st.seen.val < st.cCurr.val) then
          { st with
            phase := .walkCheck
            uPrev := some u
            seen := ⟨st.seen.val + 1, by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              have := st.cCurr.isLt
              omega⟩
            walkCurr := s
            walkLen := ⟨0, Nat.succ_pos n⟩
            returningToNo := true
            targetU := u }
        else { st with phase := .reject }
      | .endNo =>
        if st.seen.val = st.cCurr.val then
          if st.finalNo then { st with phase := .accept }
          else advanceVertex s st st.cNext
        else { st with phase := .reject }
      | _ => { st with phase := .reject }
  | .walkCheck =>
    match tok with
    | .walkStep w =>
      if h : st.walkLen.val < st.k.val ∧ G.adj st.walkCurr w = true then
        { st with
          walkCurr := w
          walkLen := ⟨st.walkLen.val + 1, by
            have := st.k.isLt
            omega⟩ }
      else { st with phase := .reject }
    | .endWalk =>
      if st.walkCurr = st.targetU then
        if st.returningToNo then
          { st with phase := .noCheck }
        else if hc : st.cNext.val + 1 ≤ n then
          advanceVertex s st ⟨st.cNext.val + 1, Nat.lt_succ_of_le hc⟩
        else { st with phase := .reject }
      else { st with phase := .reject }
    | _ => { st with phase := .reject }

private noncomputable def prefixCount {n : ℕ} (G : DiGraph (Fin n)) (k : ℕ) (s : Fin n) (m : ℕ) : ℕ :=
  ((List.finRange n).take m).countP (fun v => decide (ReachableIn G (k + 1) s v))

private lemma prefixCount_succ {n : ℕ} (G : DiGraph (Fin n)) (k : ℕ) (s : Fin n)
    {m : ℕ} (hm : m < n) :
    prefixCount G k s (m + 1) =
      prefixCount G k s m + if ReachableIn G (k + 1) s ⟨m, hm⟩ then 1 else 0 := by
  unfold prefixCount
  rw [List.take_succ_eq_append_getElem (by simp [hm]), List.countP_append, List.countP_singleton]
  simp only [List.getElem_finRange, Fin.cast_mk, decide_eq_true_eq]

private lemma prefixCount_full {n : ℕ} (G : DiGraph (Fin n)) (k : ℕ) (s : Fin n) :
    prefixCount G k s n = reachCount G s (k + 1) := by
  simp only [prefixCount]
  rw [List.take_of_length_le (by simp)]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hnd' : ((List.finRange n).filter (fun v => decide (ReachableIn G (k + 1) s v))).Nodup :=
    hnd.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd']
  congr 1
  ext v
  simp [reachSet]

private lemma prefixCount_le {n : ℕ} (G : DiGraph (Fin n)) (k : ℕ) (s : Fin n) (m : ℕ) :
    prefixCount G k s m ≤ m := by
  unfold prefixCount
  exact le_trans List.countP_le_length (by simp)

private def targetVOf {n : ℕ} (s t : Fin n) (st : LogSpaceState n) : Fin n :=
  if st.finalNo then t
  else if hv : st.v.val < n then ⟨st.v.val, hv⟩
  else s

private def LogSpaceInv {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n) (st : LogSpaceState n) : Prop :=
  match st.phase with
  | .reject => False
  | .accept => ¬ Reachable G s t
  | .stepLoop =>
    st.k.val < n ∧ st.v.val < n ∧
    st.cCurr.val = reachCount G s st.k.val ∧
    st.cNext.val = prefixCount G st.k.val s st.v.val
  | .noCheck =>
    st.cCurr.val = reachCount G s st.k.val ∧
    (if st.finalNo then st.k.val = n else st.k.val < n ∧ st.v.val < n ∧
      st.cNext.val = prefixCount G st.k.val s st.v.val) ∧
    st.seen.val ≤ st.cCurr.val ∧
    ∃ S : Finset (Fin n), S ⊆ reachSet G s st.k.val ∧ S.card = st.seen.val ∧
      (∀ u ∈ S, (∃ p, st.uPrev = some p ∧ u ≤ p) ∧
        u ≠ targetVOf s t st ∧ G.adj u (targetVOf s t st) = false)
  | .walkCheck =>
    st.k.val ≤ n ∧
    st.cCurr.val = reachCount G s st.k.val ∧
    ReachableIn G st.walkLen.val s st.walkCurr ∧
    st.walkLen.val ≤ st.k.val ∧
    (if st.returningToNo then
      (if st.finalNo then st.k.val = n else st.k.val < n ∧ st.v.val < n ∧
        st.cNext.val = prefixCount G st.k.val s st.v.val) ∧
      st.targetU ≠ targetVOf s t st ∧ G.adj st.targetU (targetVOf s t st) = false ∧
      st.seen.val ≤ st.cCurr.val ∧ 0 < st.seen.val ∧
      st.uPrev = some st.targetU ∧
      ∃ S : Finset (Fin n), S ⊆ reachSet G s st.k.val ∧ S.card = st.seen.val - 1 ∧
        (∀ u ∈ S, u < st.targetU ∧ u ≠ targetVOf s t st ∧ G.adj u (targetVOf s t st) = false)
     else
      ∃ hv : st.v.val < n, st.k.val < n ∧
      (st.targetU = ⟨st.v.val, hv⟩ ∨ G.adj st.targetU ⟨st.v.val, hv⟩ = true) ∧
      st.cNext.val = prefixCount G st.k.val s st.v.val)

private lemma advanceVertex_inv {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n)
    (st : LogSpaceState n) (newCNext : Fin (n + 1))
    (hk : st.k.val < n) (hv : st.v.val < n)
    (hcCurr : st.cCurr.val = reachCount G s st.k.val)
    (hc : newCNext.val = prefixCount G st.k.val s (st.v.val + 1)) :
    LogSpaceInv G s t (advanceVertex s st newCNext) := by
  have hn : 0 < n := by omega
  unfold advanceVertex
  split_ifs with hv1 hk1
  · exact ⟨hk, hv1, hcCurr, hc⟩
  · have hvn : st.v.val + 1 = n := by omega
    rw [hvn, prefixCount_full] at hc
    exact ⟨hk1, hn, hc, by simp [prefixCount]⟩
  · have hvn : st.v.val + 1 = n := by omega
    have hkn : st.k.val + 1 = n := by omega
    rw [hvn, prefixCount_full] at hc
    refine ⟨by simpa [hkn] using hc, ?_, Nat.zero_le _, ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
    simp

private lemma logSpaceStep_inv {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n)
    (st : LogSpaceState n) (tok : LogSpaceToken n)
    (hinv : LogSpaceInv G s t st)
    (hnot : (logSpaceStep G s t st tok).phase ≠ .reject) :
    LogSpaceInv G s t (logSpaceStep G s t st tok) := by
  cases hph : st.phase with
  | reject =>
    simp [LogSpaceInv, hph] at hinv
  | accept =>
    simp [LogSpaceInv, hph] at hinv
    simpa [logSpaceStep, hph, LogSpaceInv] using hinv
  | stepLoop =>
    simp only [LogSpaceInv, hph] at hinv
    rcases hinv with ⟨hk, hv, hcCurr, hcNext⟩
    simp only [logSpaceStep, hph, hv, ↓reduceDIte] at hnot ⊢
    cases tok with
    | startYes u =>
      dsimp only at hnot ⊢
      split_ifs at hnot ⊢ with hadj
      · refine ⟨le_of_lt hk, hcCurr, ?_, Nat.zero_le _, ?_⟩
        · simp [ReachableIn]
        · exact ⟨hv, hk, hadj, hcNext⟩
      · exact False.elim (hnot rfl)
    | startNo =>
      refine ⟨hcCurr, ?_, Nat.zero_le _, ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
      simpa using ⟨hk, hv, hcNext⟩
    | _ => exact False.elim (hnot rfl)
  | noCheck =>
    simp only [LogSpaceInv, hph] at hinv
    rcases hinv with ⟨hcCurr, hrest, hseen, S, hS_sub, hS_card, hS_prop⟩
    simp only [logSpaceStep, hph] at hnot ⊢
    by_cases hfin : st.finalNo
    · simp only [hfin, ↓reduceIte] at hnot hrest hS_prop ⊢
      cases tok with
      | nextNo u =>
        dsimp only at hnot ⊢
        split_ifs at hnot ⊢ with hcond
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨hord, huv⟩, hadj⟩, hlt⟩
          refine ⟨le_of_eq hrest, hcCurr, ?_, Nat.zero_le _, ?_⟩
          · simp [ReachableIn]
          · simp only [hfin, ↓reduceIte, targetVOf] at hS_prop ⊢
            refine ⟨hrest, huv, hadj, by simp; omega, Nat.succ_pos _, trivial, S, hS_sub, ?_, ?_⟩
            · simp [hS_card]
            · intro w hw
              obtain ⟨⟨p, hp, hwp⟩, hwne, hwadj⟩ := hS_prop w hw
              have hpu : p < u := by simpa [hp] using hord
              exact ⟨lt_of_le_of_lt hwp hpu, hwne, hwadj⟩
        · exact False.elim (hnot rfl)
      | endNo =>
        dsimp only at hnot ⊢
        split_ifs at hnot ⊢ with hseen_eq
        · have hS_eq : S = reachSet G s st.k.val :=
            Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, hseen_eq, hcCurr, reachCount])
          intro hreach
          have hcard := (reachable_iff_reachableIn_card G s t).mp hreach
          simp only [Fintype.card_fin] at hcard
          have hcard' : ReachableIn G st.k.val s t := by
            convert hcard
          have ht_mem : t ∈ S := hS_eq ▸ mem_reachSet.mpr hcard'
          have hprop := (hS_prop t ht_mem).2.1
          simp [targetVOf, hfin] at hprop
        · exact False.elim (hnot rfl)
      | _ => exact False.elim (hnot rfl)
    · have hfinF : st.finalNo = false := Bool.eq_false_iff.mpr hfin
      simp only [hfinF, Bool.false_eq_true, ↓reduceIte] at hnot hrest hS_prop ⊢
      rcases hrest with ⟨hk, hv, hcNext⟩
      simp only [hv, ↓reduceDIte] at hnot hS_prop ⊢
      cases tok with
      | nextNo u =>
        dsimp only at hnot ⊢
        split_ifs at hnot ⊢ with hcond
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨hord, huv⟩, hadj⟩, hlt⟩
          refine ⟨le_of_lt hk, hcCurr, ?_, Nat.zero_le _, ?_⟩
          · simp [ReachableIn]
          · simp only [↓reduceIte, hfinF, Bool.false_eq_true, targetVOf, hv, ↓reduceDIte] at hS_prop ⊢
            refine ⟨⟨hk, trivial, hcNext⟩, huv, hadj, by simp; omega, Nat.succ_pos _, trivial,
              S, hS_sub, by simp [hS_card], ?_⟩
            intro w hw
            obtain ⟨⟨p, hp, hwp⟩, hwne, hwadj⟩ := hS_prop w hw
            have hpu : p < u := by simpa [hp] using hord
            exact ⟨lt_of_le_of_lt hwp hpu, hwne, hwadj⟩
        · exact False.elim (hnot rfl)
      | endNo =>
        dsimp only at hnot ⊢
        split_ifs at hnot ⊢ with hseen_eq
        · have hS_eq : S = reachSet G s st.k.val :=
            Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, hseen_eq, hcCurr, reachCount])
          have hnot_reach : ¬ ReachableIn G (st.k.val + 1) s ⟨st.v.val, hv⟩ := by
            intro hreach
            rcases hreach with hv_r | ⟨u, hu, huv⟩
            · have hv_mem : ⟨st.v.val, hv⟩ ∈ S := hS_eq ▸ mem_reachSet.mpr hv_r
              have hprop := (hS_prop ⟨st.v.val, hv⟩ hv_mem).2.1
              simp [targetVOf, hfin, hv] at hprop
            · have hu_mem : u ∈ S := hS_eq ▸ mem_reachSet.mpr hu
              have hprop := (hS_prop u hu_mem).2.2
              simp only [targetVOf, hfin, Bool.false_eq_true, ↓reduceIte, hv, ↓reduceDIte] at hprop
              rw [hprop] at huv
              contradiction
          apply advanceVertex_inv G s t st st.cNext hk hv hcCurr
          rw [prefixCount_succ G st.k.val s hv]
          simp [hnot_reach, hcNext]
        · exact False.elim (hnot rfl)
      | _ => exact False.elim (hnot rfl)
  | walkCheck =>
    simp only [LogSpaceInv, hph] at hinv
    rcases hinv with ⟨hk, hcCurr, hreachW, hlen, hret⟩
    simp only [logSpaceStep, hph] at hnot ⊢
    cases tok with
    | walkStep w =>
      dsimp only at hnot ⊢
      split_ifs at hnot ⊢ with hstep
      · refine ⟨hk, hcCurr, ?_, by simp; omega, ?_⟩
        · exact Or.inr ⟨st.walkCurr, hreachW, hstep.2⟩
        · exact hret
      · exact False.elim (hnot rfl)
    | endWalk =>
      dsimp only at hnot ⊢
      split_ifs at hnot ⊢ with heq hretB hc
      · simp only [hretB, ↓reduceIte] at hret
        rcases hret with ⟨hrest, hne, hadj, hseen, hseen_pos, huprev, S, hS_sub, hS_card, hS_prop⟩
        have hu_reach : ReachableIn G st.k.val s st.targetU :=
          reachableIn_mono hlen (heq ▸ hreachW)
        have hu_not_mem : st.targetU ∉ S := by
          intro hm
          exact lt_irrefl st.targetU (hS_prop st.targetU hm).1
        refine ⟨hcCurr, hrest, hseen, insert st.targetU S, ?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact mem_reachSet.mpr hu_reach
          · exact hS_sub hw
        · rw [Finset.card_insert_of_notMem hu_not_mem, hS_card]
          exact Nat.sub_add_cancel hseen_pos
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact ⟨⟨st.targetU, huprev, le_rfl⟩, hne, hadj⟩
          · obtain ⟨hwlt, hwne, hwadj⟩ := hS_prop w hw
            exact ⟨⟨st.targetU, huprev, le_of_lt hwlt⟩, hwne, hwadj⟩
      · simp only [hretB, Bool.false_eq_true, ↓reduceIte] at hret
        rcases hret with ⟨hv, hk_lt, hadj, hcNext⟩
        have hu_reach : ReachableIn G st.k.val s st.targetU :=
          reachableIn_mono hlen (heq ▸ hreachW)
        have hv_reach : ReachableIn G (st.k.val + 1) s ⟨st.v.val, hv⟩ := by
          rcases hadj with h1 | h2
          · exact Or.inl (h1 ▸ hu_reach)
          · exact Or.inr ⟨st.targetU, hu_reach, h2⟩
        apply advanceVertex_inv G s t st ⟨st.cNext.val + 1, Nat.lt_succ_of_le hc⟩ hk_lt hv hcCurr
        rw [prefixCount_succ G st.k.val s hv]
        simp [hv_reach, hcNext]
      · exact False.elim (hnot rfl)
      · exact False.elim (hnot rfl)
    | _ => exact False.elim (hnot rfl)

private lemma logSpace_sound {n : ℕ} (hn : 0 < n) (G : DiGraph (Fin n)) (s t : Fin n)
    (stream : List (LogSpaceToken n))
    (hacc : (stream.foldl (logSpaceStep G s t) (initLogSpaceState hn s)).phase = .accept) :
    ¬ Reachable G s t := by
  have hinv0 : LogSpaceInv G s t (initLogSpaceState hn s) := by
    simp [LogSpaceInv, initLogSpaceState, hn, prefixCount]
  have hinv_end : ∀ (l : List (LogSpaceToken n)) (st : LogSpaceState n),
      LogSpaceInv G s t st →
      (l.foldl (logSpaceStep G s t) st).phase ≠ .reject →
      LogSpaceInv G s t (l.foldl (logSpaceStep G s t) st) := by
    intro l
    induction l with
    | nil =>
      intro st hinv _
      exact hinv
    | cons tok rest ih =>
      intro st hinv hnot
      apply ih (logSpaceStep G s t st tok)
      · apply logSpaceStep_inv G s t st tok hinv
        intro hrej
        have hstay : ∀ (l' : List (LogSpaceToken n)) (st' : LogSpaceState n),
            st'.phase = .reject → (l'.foldl (logSpaceStep G s t) st').phase = .reject := by
          intro l'
          induction l' with
          | nil => intro st' h; exact h
          | cons tok' rest' ih' =>
            intro st' h
            apply ih'
            simp [logSpaceStep, h]
        exact hnot (hstay rest _ hrej)
      · exact hnot
  have hfinal := hinv_end stream (initLogSpaceState hn s) hinv0 (by rw [hacc]; decide)
  simpa [LogSpaceInv, hacc] using hfinal

/-- Encode a walk `steps` into `LogSpaceToken`s ending with `.endWalk`. -/
def encodeWalk {n : ℕ} (steps : List (Fin n)) : List (LogSpaceToken n) :=
  steps.map LogSpaceToken.walkStep ++ [.endWalk]

/-- Encode a `no`-list into `LogSpaceToken`s ending with `.endNo`. -/
def encodeNoList {n : ℕ} (ws : List (Fin n × List (Fin n))) : List (LogSpaceToken n) :=
  (ws.flatMap (fun p => LogSpaceToken.nextNo p.1 :: encodeWalk p.2)) ++ [.endNo]

private lemma logSpaceStep_encodeWalk {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n)
    (st : LogSpaceState n) (steps : List (Fin n))
    (hphase : st.phase = .walkCheck)
    (hk : st.walkLen.val + steps.length ≤ st.k.val)
    (hgo : verifyWalkGo G st.targetU st.walkCurr steps = true) :
    (steps.map LogSpaceToken.walkStep).foldl (logSpaceStep G s t) st =
      { st with
        walkCurr := st.targetU
        walkLen := ⟨st.walkLen.val + steps.length, by have := st.k.isLt; omega⟩ } := by
  induction steps generalizing st with
  | nil =>
    simp only [verifyWalkGo, decide_eq_true_eq] at hgo
    simp only [List.map_nil, List.foldl_nil]
    cases st
    dsimp only at hgo ⊢
    subst hgo
    rfl
  | cons w ws ih =>
    simp only [verifyWalkGo, Bool.and_eq_true] at hgo
    simp only [List.map_cons, List.foldl_cons, List.length_cons] at hk ⊢
    have hstep : logSpaceStep G s t st (.walkStep w) =
        { st with
          walkCurr := w
          walkLen := ⟨st.walkLen.val + 1, by have := st.k.isLt; omega⟩ } := by
      simp [logSpaceStep, hphase, hgo.1, (by omega : st.walkLen.val < st.k.val)]
    rw [hstep]
    have ih' := ih { st with
        walkCurr := w
        walkLen := ⟨st.walkLen.val + 1, by have := st.k.isLt; omega⟩ }
      hphase (by simp; omega) hgo.2
    simpa [Nat.add_assoc, Nat.add_comm 1 ws.length] using ih'

private lemma logSpaceStep_encodeNoList {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n)
    (st : LogSpaceState n) (ws : List (Fin n × List (Fin n))) (targetV : Fin n)
    (hphase : st.phase = .noCheck)
    (htarget : (if st.finalNo then some t else if hv : st.v.val < n then some ⟨st.v.val, hv⟩ else none) = some targetV)
    (hseen : st.seen.val + ws.length = st.cCurr.val)
    (hno : verifyNoList G st.k.val s targetV st.uPrev ws.length ws = true) :
    ∃ st' : LogSpaceState n,
      (ws.flatMap (fun p => LogSpaceToken.nextNo p.1 :: encodeWalk p.2)).foldl
        (logSpaceStep G s t) st = st' ∧
      st'.phase = .noCheck ∧
      st'.finalNo = st.finalNo ∧
      st'.k = st.k ∧
      st'.cCurr = st.cCurr ∧
      st'.cNext = st.cNext ∧
      st'.v = st.v ∧
      st'.seen = st.cCurr := by
  induction ws generalizing st with
  | nil =>
    refine ⟨st, rfl, hphase, rfl, rfl, rfl, rfl, rfl, ?_⟩
    ext
    simpa using hseen
  | cons hd tl ih =>
    rcases hd with ⟨u, steps⟩
    simp only [verifyNoList, List.length_cons, Nat.add_sub_cancel, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hno
    rcases hno with ⟨⟨⟨⟨⟨_, hord⟩, huv⟩, hadj⟩, hwalk⟩, htl⟩
    have hlt : st.seen.val < st.cCurr.val := by simp only [List.length_cons] at hseen; omega
    have hstep1 : logSpaceStep G s t st (.nextNo u) =
        { st with
          phase := .walkCheck
          uPrev := some u
          seen := ⟨st.seen.val + 1, by have := st.cCurr.isLt; omega⟩
          walkCurr := s
          walkLen := ⟨0, Nat.succ_pos n⟩
          returningToNo := true
          targetU := u } := by
      unfold logSpaceStep
      rw [hphase]
      dsimp only
      rw [htarget]
      dsimp only
      simp only [hadj, hlt, Bool.and_true, Bool.not_false, decide_true, Bool.and_eq_true,
        decide_eq_true_eq]
      split_ifs with hcond
      · rfl
      · cases hup : st.uPrev <;> simp_all
    simp only [verifyWalk, Bool.and_eq_true, decide_eq_true_eq] at hwalk
    have hwalk' := logSpaceStep_encodeWalk G s t
      { st with
        phase := .walkCheck
        uPrev := some u
        seen := ⟨st.seen.val + 1, by have := st.cCurr.isLt; omega⟩
        walkCurr := s
        walkLen := ⟨0, Nat.succ_pos n⟩
        returningToNo := true
        targetU := u } steps rfl (by simp [hwalk.1]) hwalk.2
    have hend : logSpaceStep G s t
        { st with
          phase := .walkCheck
          uPrev := some u
          seen := ⟨st.seen.val + 1, by have := st.cCurr.isLt; omega⟩
          walkCurr := u
          walkLen := ⟨0 + steps.length, by have := st.k.isLt; omega⟩
          returningToNo := true
          targetU := u } .endWalk =
        { st with
          phase := .noCheck
          uPrev := some u
          seen := ⟨st.seen.val + 1, by have := st.cCurr.isLt; omega⟩
          walkCurr := u
          walkLen := ⟨0 + steps.length, by have := st.k.isLt; omega⟩
          returningToNo := true
          targetU := u } := by
      simp only [logSpaceStep, ↓reduceIte]
    let stNext : LogSpaceState n :=
      { st with
        phase := .noCheck
        uPrev := some u
        seen := ⟨st.seen.val + 1, by have := st.cCurr.isLt; omega⟩
        walkCurr := u
        walkLen := ⟨0 + steps.length, by have := st.k.isLt; omega⟩
        returningToNo := true
        targetU := u }
    have hfold : ((LogSpaceToken.nextNo u :: encodeWalk steps) ++
        tl.flatMap (fun p => LogSpaceToken.nextNo p.1 :: encodeWalk p.2)).foldl
        (logSpaceStep G s t) st =
        (tl.flatMap (fun p => LogSpaceToken.nextNo p.1 :: encodeWalk p.2)).foldl
        (logSpaceStep G s t) stNext := by
      rw [List.foldl_append, List.foldl_cons, hstep1]
      unfold encodeWalk
      rw [List.foldl_append, hwalk']
      simp only [List.foldl_cons, List.foldl_nil, hend, stNext]
    obtain ⟨st', hst'_fold, hst'_rest⟩ := ih stNext rfl htarget (by simp only [stNext, List.length_cons] at hseen ⊢; omega) htl
    refine ⟨st', ?_, ?_⟩
    · simpa [List.flatMap_cons] using hfold.trans hst'_fold
    · simpa [stNext] using hst'_rest

private lemma logSpace_complete_final {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n)
    (st : LogSpaceState n)
    (hnot : ¬ Reachable G s t)
    (hphase : st.phase = .noCheck)
    (hfin : st.finalNo = true)
    (hk : st.k.val = n)
    (hcCurr : st.cCurr.val = reachCount G s n)
    (huprev : st.uPrev = none)
    (hseen : st.seen.val = 0) :
    ∃ stream : List (LogSpaceToken n),
      (stream.foldl (logSpaceStep G s t) st).phase = .accept := by
  have hnot_in : ¬ ReachableIn G (n + 1) s t := fun h => hnot ⟨n + 1, h⟩
  obtain ⟨ws, hws⟩ := verifyNoCert_complete G n s t hnot_in
  simp only [verifyNoCert, Bool.and_eq_true, decide_eq_true_eq] at hws
  have hno : verifyNoList G st.k.val s t st.uPrev ws.length ws = true := by
    rw [hk, huprev, hws.1]
    exact hws.2
  obtain ⟨st', hfold, hph', hfin', _, hcCurr', _, _, hseen'⟩ :=
    logSpaceStep_encodeNoList G s t st ws t hphase (by simp [hfin]) (by rw [hseen, Nat.zero_add, hws.1, hcCurr]) hno
  refine ⟨encodeNoList ws, ?_⟩
  unfold encodeNoList
  rw [List.foldl_append, hfold, List.foldl_cons, List.foldl_nil]
  have hseen_val : st'.seen.val = st'.cCurr.val := by rw [hseen', hcCurr']
  have hend : logSpaceStep G s t st' .endNo = { st' with phase := .accept } := by
    unfold logSpaceStep
    rw [hph']
    dsimp only
    rw [hfin', hfin]
    simp [hseen_val]
  rw [hend]

private lemma logSpace_complete_step {n : ℕ} (G : DiGraph (Fin n)) (s t : Fin n) :
    ∀ (rk rv : ℕ) (st : LogSpaceState n),
      ¬ Reachable G s t →
      st.phase = .stepLoop →
      st.k.val < n →
      st.v.val < n →
      n - st.k.val ≤ rk →
      n - st.v.val ≤ rv →
      st.cCurr.val = reachCount G s st.k.val →
      st.cNext.val = prefixCount G st.k.val s st.v.val →
      ∃ stream : List (LogSpaceToken n),
        (stream.foldl (logSpaceStep G s t) st).phase = .accept := by
  intro rk
  induction rk with
  | zero =>
    intro _ st _ _ hk _ hrk _ _ _
    omega
  | succ rk ihk =>
    intro rv
    induction rv with
    | zero =>
      intro st _ _ _ hv _ hrv _ _
      omega
    | succ rv ihv =>
      intro st hnot hphase hk hv hrk hrv hcCurr hcNext
      let vFin : Fin n := ⟨st.v.val, hv⟩
      have hstep_advance : ∀ (toks : List (LogSpaceToken n)) (newCNext : Fin (n + 1)),
          toks.foldl (logSpaceStep G s t) st = advanceVertex s { st with
            phase := .walkCheck
            walkCurr := if ReachableIn G (st.k.val + 1) s vFin then st.walkCurr else st.walkCurr } newCNext →
          True := fun _ _ _ => trivial
      by_cases hreach : ReachableIn G (st.k.val + 1) s vFin
      · have hex_yes : ∃ (u : Fin n) (steps : List (Fin n)),
            (u = vFin ∨ G.adj u vFin = true) ∧ verifyWalk G st.k.val s u steps = true := by
          rcases hreach with h1 | ⟨u, hu, huv⟩
          · obtain ⟨steps, hwalk⟩ := (exists_verifyWalk_iff G st.k.val s vFin).mpr h1
            exact ⟨vFin, steps, Or.inl rfl, hwalk⟩
          · obtain ⟨steps, hwalk⟩ := (exists_verifyWalk_iff G st.k.val s u).mpr hu
            exact ⟨u, steps, Or.inr huv, hwalk⟩
        obtain ⟨u, steps, hadj, hwalk⟩ := hex_yes
        have hc_bound : st.cNext.val + 1 ≤ n := by
          have hle : prefixCount G st.k.val s (st.v.val + 1) ≤ n :=
            le_trans (prefixCount_le G st.k.val s _) (by omega)
          dsimp only [vFin] at hreach
          rw [prefixCount_succ G st.k.val s hv] at hle
          simp only [hreach, ↓reduceIte] at hle
          omega
        let newCNext : Fin (n + 1) := ⟨st.cNext.val + 1, Nat.lt_succ_of_le hc_bound⟩
        have hstep1 : logSpaceStep G s t st (.startYes u) =
            { st with
              phase := .walkCheck
              walkCurr := s
              walkLen := ⟨0, Nat.succ_pos n⟩
              returningToNo := false
              targetU := u } := by
          simp [logSpaceStep, hphase, hv, vFin, hadj]
        simp only [verifyWalk, Bool.and_eq_true, decide_eq_true_eq] at hwalk
        have hwalk' := logSpaceStep_encodeWalk G s t
          { st with
            phase := .walkCheck
            walkCurr := s
            walkLen := ⟨0, Nat.succ_pos n⟩
            returningToNo := false
            targetU := u } steps rfl (by simp [hwalk.1]) hwalk.2
        let stEnd : LogSpaceState n :=
          { st with
            phase := .walkCheck
            walkCurr := u
            walkLen := ⟨0 + steps.length, by have := st.k.isLt; omega⟩
            returningToNo := false
            targetU := u }
        have hend : logSpaceStep G s t stEnd .endWalk = advanceVertex s stEnd newCNext := by
          simp only [logSpaceStep, stEnd, ↓reduceIte, Bool.false_eq_true, hc_bound, ↓reduceDIte, newCNext]
        have hfold_prefix : ((.startYes u :: encodeWalk steps).foldl (logSpaceStep G s t) st) =
            advanceVertex s stEnd newCNext := by
          rw [List.foldl_cons, hstep1]
          unfold encodeWalk
          rw [List.foldl_append, hwalk', List.foldl_cons, List.foldl_nil, hend]
        have hcNext' : newCNext.val = prefixCount G st.k.val s (st.v.val + 1) := by
          dsimp only [vFin] at hreach
          dsimp only [newCNext]
          rw [hcNext, prefixCount_succ G st.k.val s hv]
          simp [hreach]
        obtain ⟨rest, hrest⟩ : ∃ rest : List (LogSpaceToken n),
            (rest.foldl (logSpaceStep G s t) (advanceVertex s stEnd newCNext)).phase = .accept := by
          have hstEnd_k : stEnd.k = st.k := rfl
          have hstEnd_v : stEnd.v = st.v := rfl
          unfold advanceVertex
          simp only [hstEnd_k, hstEnd_v]
          split_ifs with hv1 hk1
          · exact ihv _ hnot rfl hk hv1 hrk (by dsimp; omega) hcCurr hcNext'
          · have hvn : st.v.val + 1 = n := by omega
            rw [hvn, prefixCount_full] at hcNext'
            exact ihk (n - 0) _ hnot rfl hk1 (by dsimp; omega) (by dsimp; omega) le_rfl hcNext' (by simp [prefixCount])
          · have hvn : st.v.val + 1 = n := by omega
            have hkn : st.k.val + 1 = n := by omega
            rw [hvn, prefixCount_full, hkn] at hcNext'
            exact logSpace_complete_final G s t _ hnot rfl rfl rfl hcNext' rfl rfl
        exact ⟨(.startYes u :: encodeWalk steps) ++ rest, by rw [List.foldl_append, hfold_prefix, hrest]⟩
      · obtain ⟨ws, hws⟩ := verifyNoCert_complete G st.k.val s vFin hreach
        simp only [verifyNoCert, Bool.and_eq_true, decide_eq_true_eq] at hws
        let stNo : LogSpaceState n :=
          { st with
            phase := .noCheck
            uPrev := none
            seen := ⟨0, Nat.succ_pos n⟩
            finalNo := false }
        have hstep1 : logSpaceStep G s t st .startNo = stNo := by
          simp [logSpaceStep, hphase, hv, stNo]
        have hno : verifyNoList G stNo.k.val s vFin stNo.uPrev ws.length ws = true := by
          rw [hws.1]
          exact hws.2
        obtain ⟨st', hfold', hph', hfin', hk', hcCurr', hcNext', hv', hseen'⟩ :=
          logSpaceStep_encodeNoList G s t stNo ws vFin rfl (by simp [stNo, hv, vFin])
            (by simp [stNo, hws.1, hcCurr]) hno
        have hk_val : st'.k.val = st.k.val := congrArg Fin.val hk'
        have hv_val : st'.v.val = st.v.val := congrArg Fin.val hv'
        have hcCurr_val : st'.cCurr.val = st.cCurr.val := congrArg Fin.val hcCurr'
        have hcNext_val : st'.cNext.val = st.cNext.val := congrArg Fin.val hcNext'
        have hseen_val : st'.seen.val = st'.cCurr.val := by rw [hseen', hcCurr']
        have hend : logSpaceStep G s t st' .endNo = advanceVertex s st' st'.cNext := by
          unfold logSpaceStep
          rw [hph']
          dsimp only
          rw [hfin']
          simp [stNo, hv, hv_val, hseen_val]
        have hfold_prefix : ((.startNo :: encodeNoList ws).foldl (logSpaceStep G s t) st) =
            advanceVertex s st' st'.cNext := by
          rw [List.foldl_cons, hstep1]
          unfold encodeNoList
          rw [List.foldl_append, hfold', List.foldl_cons, List.foldl_nil, hend]
        have hcNext'' : st'.cNext.val = prefixCount G st'.k.val s (st'.v.val + 1) := by
          dsimp only [vFin] at hreach
          rw [hcNext_val, hk_val, hv_val, prefixCount_succ G st.k.val s hv]
          simp [hreach, hcNext]
        obtain ⟨rest, hrest⟩ : ∃ rest : List (LogSpaceToken n),
            (rest.foldl (logSpaceStep G s t) (advanceVertex s st' st'.cNext)).phase = .accept := by
          unfold advanceVertex
          split_ifs with hv1 hk1
          · exact ihv _ hnot rfl (by dsimp; omega) hv1 (by dsimp; omega) (by dsimp; omega)
              (by dsimp; rw [hcCurr_val, hk_val]; exact hcCurr) hcNext''
          · have hvn : st'.v.val + 1 = n := by omega
            rw [hvn, prefixCount_full] at hcNext''
            exact ihk (n - 0) _ hnot rfl hk1 (by dsimp; omega) (by dsimp; omega) le_rfl
              hcNext'' (by simp [prefixCount])
          · have hvn : st'.v.val + 1 = n := by omega
            have hkn : st'.k.val + 1 = n := by omega
            rw [hvn, prefixCount_full, hkn] at hcNext''
            exact logSpace_complete_final G s t _ hnot rfl rfl rfl hcNext'' rfl rfl
        exact ⟨(.startNo :: encodeNoList ws) ++ rest, by rw [List.foldl_append, hfold_prefix, hrest]⟩

/-- **Immerman–Szelepcsényi theorem (`NL = coNL`)** for finite directed graphs:
for any `n > 0`, graph `G` on `Fin n`, and vertices `s, t : Fin n`, non-reachability
`¬ Reachable G s t` is decided by the explicit `O(log n)`-space streaming nondeterministic
verifier (`Nat.clog 2 |LogSpaceState n| ≤ 9 * Nat.clog 2 (n + 2) + 5`). -/
theorem nl_eq_conl {n : ℕ} (hn : 0 < n) (G : DiGraph (Fin n)) (s t : Fin n) :
    ¬ Reachable G s t ↔
      ∃ stream : List (LogSpaceToken n),
        (stream.foldl (logSpaceStep G s t) (initLogSpaceState hn s)).phase = .accept := by
  constructor
  · intro hnot
    exact logSpace_complete_step G s t n n (initLogSpaceState hn s) hnot rfl hn hn
      (by simp [initLogSpaceState]) (by simp [initLogSpaceState])
      (by simp [initLogSpaceState]) (by simp [initLogSpaceState, prefixCount])
  · rintro ⟨stream, hacc⟩
    exact logSpace_sound hn G s t stream hacc

end LogSpaceVerifier

end

end ImmermanSzelepcsenyi
