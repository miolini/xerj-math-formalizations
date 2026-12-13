/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Fitting's Theorem

This file formalizes Fitting's theorem on the join of two normal nilpotent subgroups
of a group `G`.

## Main Results

* `FittingsTheorem.fittings_theorem`: if `M` and `N` are normal nilpotent subgroups of a
  group `G`, then `M ⊔ N` is a normal nilpotent subgroup of `G`, and
  `Group.nilpotencyClass (M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N`.
* `FittingsTheorem.isNilpotent_sup`: `Group.IsNilpotent ↥(M ⊔ N)`.
* `FittingsTheorem.nilpotencyClass_sup_le`:
  `Group.nilpotencyClass ↥(M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N`.
-/

@[expose] public section

namespace FittingsTheorem

open Subgroup

section Helpers

variable {G : Type*} [Group G]

/-- Shifted lower central series: `shiftedLCS H 0 = ⊤`, and `shiftedLCS H (a + 1) = H.lowerCentralSeries a`. -/
private def shiftedLCS (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | a + 1 => H.lowerCentralSeries a

private lemma shiftedLCS_normal (H : Subgroup G) [H.Normal] (a : ℕ) :
    (shiftedLCS H a).Normal := by
  cases a with
  | zero => exact Subgroup.normal_top
  | succ a =>
    change (H.lowerCentralSeries a).Normal
    infer_instance

private lemma commutator_shiftedLCS_le (H : Subgroup G) [H.Normal] (a : ℕ) :
    ⁅shiftedLCS H a, H⁆ ≤ shiftedLCS H (a + 1) := by
  cases a with
  | zero => exact Subgroup.commutator_le_right ⊤ H
  | succ a =>
    change ⁅H.lowerCentralSeries a, H⁆ ≤ H.lowerCentralSeries (a + 1)
    rw [H.lowerCentralSeries_succ a]

private lemma commutator_inf_shiftedLCS_sup_le (M N : Subgroup G) [M.Normal] [N.Normal]
    (a b : ℕ) :
    ⁅shiftedLCS M a ⊓ shiftedLCS N b, M ⊔ N⁆ ≤
      (shiftedLCS M (a + 1) ⊓ shiftedLCS N b) ⊔
        (shiftedLCS M a ⊓ shiftedLCS N (b + 1)) := by
  have := shiftedLCS_normal M a
  have := shiftedLCS_normal N b
  have : (shiftedLCS M a ⊓ shiftedLCS N b).Normal := inferInstance
  rw [Subgroup.commutator_sup_left]
  refine sup_le ?_ ?_
  · refine le_trans ?_ le_sup_left
    refine le_inf ?_ ?_
    · exact (Subgroup.commutator_mono inf_le_left le_rfl).trans (commutator_shiftedLCS_le M a)
    · have := shiftedLCS_normal N b
      exact (Subgroup.commutator_mono inf_le_right le_rfl).trans (Subgroup.commutator_le_left _ _)
  · refine le_trans ?_ le_sup_right
    refine le_inf ?_ ?_
    · have := shiftedLCS_normal M a
      exact (Subgroup.commutator_mono inf_le_left le_rfl).trans (Subgroup.commutator_le_left _ _)
    · exact (Subgroup.commutator_mono inf_le_right le_rfl).trans (commutator_shiftedLCS_le N b)

private lemma commutator_finset_sup_right {ι : Type*} (s : Finset ι) (f : ι → Subgroup G)
    (H : Subgroup G) [H.Normal] :
    ⁅s.sup f, H⁆ = s.sup fun i => ⁅f i, H⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Subgroup.commutator_bot_left]
  | @insert a s has ih =>
    simp only [Finset.sup_insert, Subgroup.commutator_sup_right, ih]

private lemma lowerCentralSeries_sup_le_sup (M N : Subgroup G) [M.Normal] [N.Normal] (k : ℕ) :
    (M ⊔ N).lowerCentralSeries k ≤
      Finset.univ.sup fun a : Fin (k + 2) => shiftedLCS M a.1 ⊓ shiftedLCS N (k + 1 - a.1) := by
  induction k with
  | zero =>
    change M ⊔ N ≤ _
    refine sup_le ?_ ?_
    · refine le_trans ?_ (Finset.le_sup (f := fun a : Fin 2 =>
        shiftedLCS M a.1 ⊓ shiftedLCS N (1 - a.1)) (Finset.mem_univ 1))
      simp [shiftedLCS]
    · refine le_trans ?_ (Finset.le_sup (f := fun a : Fin 2 =>
        shiftedLCS M a.1 ⊓ shiftedLCS N (1 - a.1)) (Finset.mem_univ 0))
      simp [shiftedLCS]
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono ih le_rfl).trans ?_
    rw [commutator_finset_sup_right]
    refine Finset.sup_le fun a _ => ?_
    refine (commutator_inf_shiftedLCS_sup_le M N a.1 (k + 1 - a.1)).trans ?_
    refine sup_le ?_ ?_
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ ⟨a.1 + 1, by omega⟩))
      have hsub : k + 1 + 1 - (a.1 + 1) = k + 1 - a.1 := by omega
      rw [hsub]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ ⟨a.1, by omega⟩))
      have hsub : k + 1 + 1 - a.1 = (k + 1 - a.1) + 1 := by omega
      rw [hsub]

end Helpers

/-- **Fitting's theorem** (Q5455495): if `M` and `N` are normal nilpotent subgroups of a group
`G`, then `M ⊔ N` is a normal nilpotent subgroup of `G`, and its nilpotency class satisfies
`Group.nilpotencyClass ↥(M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N`. -/
public theorem fittings_theorem {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Group.IsNilpotent M] [Group.IsNilpotent N] :
    (M ⊔ N).Normal ∧ Group.IsNilpotent ↥(M ⊔ N) ∧
      Group.nilpotencyClass ↥(M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N := by
  have hnorm : (M ⊔ N).Normal := inferInstance
  let c := Group.nilpotencyClass M
  let d := Group.nilpotencyClass N
  have hM_bot : M.lowerCentralSeries c = ⊥ :=
    lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl
  have hN_bot : N.lowerCentralSeries d = ⊥ :=
    lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl
  have hMN_bot : (M ⊔ N).lowerCentralSeries (c + d) = ⊥ := by
    rw [eq_bot_iff]
    refine (lowerCentralSeries_sup_le_sup M N (c + d)).trans ?_
    refine Finset.sup_le fun a _ => ?_
    by_cases ha : c + 1 ≤ a.1
    · have hMa : shiftedLCS M a.1 = ⊥ := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ha
        rw [hm]
        change M.lowerCentralSeries (m + c) = ⊥
        rw [eq_bot_iff]
        have hanti : Antitone M.lowerCentralSeries := Subgroup.lowerCentralSeries_antitone M
        exact (hanti (Nat.le_add_left c m)).trans hM_bot.le
      rw [hMa, bot_inf_eq]
    · have hb : d + 1 ≤ c + d + 1 - a.1 := by omega
      have hNb : shiftedLCS N (c + d + 1 - a.1) = ⊥ := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hb
        rw [hm]
        change N.lowerCentralSeries (m + d) = ⊥
        rw [eq_bot_iff]
        have hanti : Antitone N.lowerCentralSeries := Subgroup.lowerCentralSeries_antitone N
        exact (hanti (Nat.le_add_left d m)).trans hN_bot.le
      rw [hNb, inf_bot_eq]
  have htop_bot : (⊤ : Subgroup ↥(M ⊔ N)).lowerCentralSeries (c + d) = ⊥ := by
    have hmap : ((⊤ : Subgroup ↥(M ⊔ N)).lowerCentralSeries (c + d)).map (M ⊔ N).subtype = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top, Subgroup.range_subtype, hMN_bot]
    exact (Subgroup.map_eq_bot_iff_of_injective _ (M ⊔ N).subtype_injective).mp hmap
  have hnilp : Group.IsNilpotent ↥(M ⊔ N) :=
    nilpotent_iff_lowerCentralSeries.mpr ⟨c + d, htop_bot⟩
  have hclass : Group.nilpotencyClass ↥(M ⊔ N) ≤ c + d :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp htop_bot
  exact ⟨hnorm, hnilp, hclass⟩

/-- The join of two normal nilpotent subgroups is nilpotent. -/
public theorem isNilpotent_sup {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Group.IsNilpotent M] [Group.IsNilpotent N] :
    Group.IsNilpotent ↥(M ⊔ N) :=
  (fittings_theorem M N).2.1

/-- Nilpotency class bound for the join of two normal nilpotent subgroups. -/
public theorem nilpotencyClass_sup_le {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Group.IsNilpotent M] [Group.IsNilpotent N] :
    Group.nilpotencyClass ↥(M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N :=
  (fittings_theorem M N).2.2

end FittingsTheorem
