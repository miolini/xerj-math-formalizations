module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Fitting's Theorem

This file formalizes **Fitting's theorem** in group theory:

* `FittingTheorem.isNilpotent_sup`: if `M, N : Subgroup G` are nilpotent normal subgroups of `G`,
  then their join `M ⊔ N` is nilpotent (`Group.IsNilpotent (M ⊔ N)`).
* `FittingTheorem.nilpotencyClass_sup_le`: sharp nilpotency class bound
  `Group.nilpotencyClass (M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N`.
* `FittingTheorem.isNilpotent_finset_sup`: any finite join of nilpotent normal subgroups is
  nilpotent and normal.
* `FittingTheorem.fittingSubgroup`: the Fitting subgroup `F(G)` (the join of all nilpotent
  normal subgroups of `G`).
* `FittingTheorem.le_fittingSubgroup` / `FittingTheorem.fittingSubgroup_normal_and_isNilpotent`:
  for every finite group `G`, `fittingSubgroup G` is the unique largest nilpotent normal
  subgroup of `G`.
-/

namespace FittingTheorem

private def lcsImg {G : Type*} [Group G] (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => H.lowerCentralSeries n

private lemma lcsImg_one {G : Type*} [Group G] (H : Subgroup G) : lcsImg H 1 = H := by
  simp [lcsImg]

private lemma lcsImg_succ_succ {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    lcsImg H (n + 2) = ⁅lcsImg H (n + 1), H⁆ := by
  simp only [lcsImg, Subgroup.lowerCentralSeries_succ]

private lemma lcsImg_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    ∀ n : ℕ, (lcsImg H n).Normal
  | 0 => inferInstanceAs (⊤ : Subgroup G).Normal
  | 1 => by rw [lcsImg_one]; infer_instance
  | n + 2 => by
      rw [lcsImg_succ_succ]
      have : (lcsImg H (n + 1)).Normal := lcsImg_normal H (n + 1)
      exact Subgroup.commutator_normal (lcsImg H (n + 1)) H

private lemma commutator_lcsImg_le {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    ∀ n : ℕ, ⁅lcsImg H n, H⁆ ≤ lcsImg H (n + 1)
  | 0 => by
      rw [lcsImg, lcsImg_one]
      exact Subgroup.commutator_le_right (⊤ : Subgroup G) H
  | n + 1 => by
      rw [lcsImg_succ_succ]

private lemma lowerCentralSeries_eq_bot_iff_nilpotencyClass_le {G : Type*} [Group G]
    (H : Subgroup G) [Group.IsNilpotent H] {n : ℕ} :
    H.lowerCentralSeries n = ⊥ ↔ Group.nilpotencyClass H ≤ n := by
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
  rw [← Subgroup.map_subtype_inj, Subgroup.map_bot, Subgroup.top_subtype_lowerCentralSeries]

private lemma lcsImg_eq_bot_of_ge {G : Type*} [Group G] (H : Subgroup G) [Group.IsNilpotent H]
    {n : ℕ} (hn : Group.nilpotencyClass H + 1 ≤ n) : lcsImg H n = ⊥ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : Group.nilpotencyClass H ≤ k := by omega
  exact (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le H).mpr hk

private lemma commutator_finset_sup_left {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    (f : ι → Subgroup G) (N : Subgroup G) [N.Normal] (hf : ∀ i ∈ s, (f i).Normal) :
    ⁅s.sup f, N⁆ ≤ s.sup (fun i => ⁅f i, N⁆) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Subgroup.commutator_sup_right]
    refine sup_le_sup_left ?_ _
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma lcsImg_sup_le {G : Type*} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal] :
    ∀ k : ℕ, lcsImg (M ⊔ N) (k + 1) ≤
      (Finset.range (k + 2)).sup (fun i => lcsImg M i ⊓ lcsImg N (k + 1 - i))
  | 0 => by
      rw [lcsImg_one]
      refine sup_le ?_ ?_
      · refine le_trans ?_ (Finset.le_sup (f := fun i => lcsImg M i ⊓ lcsImg N (1 - i))
          (Finset.mem_range.mpr (by omega : 1 < 2)))
        simp [lcsImg]
      · refine le_trans ?_ (Finset.le_sup (f := fun i => lcsImg M i ⊓ lcsImg N (1 - i))
          (Finset.mem_range.mpr (by omega : 0 < 2)))
        simp [lcsImg]
  | k + 1 => by
      have hMN : (M ⊔ N).Normal := Subgroup.sup_normal M N
      rw [lcsImg_succ_succ]
      have hih := lcsImg_sup_le M N k
      refine le_trans (Subgroup.commutator_mono hih le_rfl) ?_
      have hnorm : ∀ i ∈ Finset.range (k + 2), (lcsImg M i ⊓ lcsImg N (k + 1 - i)).Normal := by
        intro i _
        have := lcsImg_normal M i
        have := lcsImg_normal N (k + 1 - i)
        infer_instance
      refine le_trans (commutator_finset_sup_left (Finset.range (k + 2))
        (fun i => lcsImg M i ⊓ lcsImg N (k + 1 - i)) (M ⊔ N) hnorm) ?_
      rw [Finset.sup_le_iff]
      intro i hi
      have hi' : i < k + 2 := Finset.mem_range.mp hi
      have hni : (lcsImg M i ⊓ lcsImg N (k + 1 - i)).Normal := hnorm i hi
      rw [Subgroup.commutator_sup_left]
      refine sup_le ?_ ?_
      · have h1 : ⁅lcsImg M i ⊓ lcsImg N (k + 1 - i), M⁆ ≤ lcsImg M (i + 1) :=
          (Subgroup.commutator_mono inf_le_left le_rfl).trans (commutator_lcsImg_le M i)
        have h2 : ⁅lcsImg M i ⊓ lcsImg N (k + 1 - i), M⁆ ≤ lcsImg N (k + 1 - i) := by
          have := lcsImg_normal N (k + 1 - i)
          exact (Subgroup.commutator_mono inf_le_right le_rfl).trans
            (Subgroup.commutator_le_left (lcsImg N (k + 1 - i)) M)
        have h2' : ⁅lcsImg M i ⊓ lcsImg N (k + 1 - i), M⁆ ≤ lcsImg N (k + 1 + 1 - (i + 1)) := by
          have hsub : k + 1 + 1 - (i + 1) = k + 1 - i := by omega
          simpa [hsub] using h2
        refine le_trans (le_inf h1 h2') ?_
        exact Finset.le_sup (f := fun j => lcsImg M j ⊓ lcsImg N (k + 1 + 1 - j))
          (Finset.mem_range.mpr (by omega))
      · have h1 : ⁅lcsImg M i ⊓ lcsImg N (k + 1 - i), N⁆ ≤ lcsImg M i := by
          have := lcsImg_normal M i
          exact (Subgroup.commutator_mono inf_le_left le_rfl).trans
            (Subgroup.commutator_le_left (lcsImg M i) N)
        have h2 : ⁅lcsImg M i ⊓ lcsImg N (k + 1 - i), N⁆ ≤ lcsImg N (k + 1 - i + 1) :=
          (Subgroup.commutator_mono inf_le_right le_rfl).trans (commutator_lcsImg_le N (k + 1 - i))
        have h2' : ⁅lcsImg M i ⊓ lcsImg N (k + 1 - i), N⁆ ≤ lcsImg N (k + 1 + 1 - i) := by
          have hsub : k + 1 + 1 - i = k + 1 - i + 1 := by omega
          simpa [hsub] using h2
        refine le_trans (le_inf h1 h2') ?_
        exact Finset.le_sup (f := fun j => lcsImg M j ⊓ lcsImg N (k + 1 + 1 - j))
          (Finset.mem_range.mpr (by omega))

private lemma lowerCentralSeries_sup_eq_bot {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Group.IsNilpotent M] [Group.IsNilpotent N] :
    (M ⊔ N).lowerCentralSeries (Group.nilpotencyClass M + Group.nilpotencyClass N) = ⊥ := by
  have hle := lcsImg_sup_le M N (Group.nilpotencyClass M + Group.nilpotencyClass N)
  have hbot : (Finset.range (Group.nilpotencyClass M + Group.nilpotencyClass N + 2)).sup
      (fun i => lcsImg M i ⊓ lcsImg N (Group.nilpotencyClass M + Group.nilpotencyClass N + 1 - i)) =
      ⊥ := by
    rw [Finset.sup_eq_bot_iff]
    intro i hi
    have hi' : i < Group.nilpotencyClass M + Group.nilpotencyClass N + 2 := Finset.mem_range.mp hi
    by_cases h : Group.nilpotencyClass M + 1 ≤ i
    · rw [lcsImg_eq_bot_of_ge M h, bot_inf_eq]
    · have hN : Group.nilpotencyClass N + 1 ≤
          Group.nilpotencyClass M + Group.nilpotencyClass N + 1 - i := by omega
      rw [lcsImg_eq_bot_of_ge N hN, inf_bot_eq]
  rw [hbot, le_bot_iff] at hle
  exact hle

public section

/-- **Fitting's theorem**:
If `M` and `N` are nilpotent normal subgroups of a group `G`, then their join `M ⊔ N` is
nilpotent. -/
theorem isNilpotent_sup {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Group.IsNilpotent M] [Group.IsNilpotent N] :
    Group.IsNilpotent (M ⊔ N : Subgroup G) :=
  (Subgroup.isNilpotent_iff_lowerCentralSeries (M ⊔ N)).mpr
    ⟨Group.nilpotencyClass M + Group.nilpotencyClass N, lowerCentralSeries_sup_eq_bot M N⟩

/-- **Fitting's theorem (sharp nilpotency class bound)**:
If `M` and `N` are nilpotent normal subgroups of `G`, then
`Group.nilpotencyClass (M ⊔ N) ≤ Group.nilpotencyClass M + Group.nilpotencyClass N`. -/
theorem nilpotencyClass_sup_le {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Group.IsNilpotent M] [Group.IsNilpotent N] :
    have : Group.IsNilpotent (M ⊔ N : Subgroup G) := isNilpotent_sup M N
    Group.nilpotencyClass (M ⊔ N : Subgroup G) ≤
      Group.nilpotencyClass M + Group.nilpotencyClass N := by
  have : Group.IsNilpotent (M ⊔ N : Subgroup G) := isNilpotent_sup M N
  exact (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (M ⊔ N)).mp
    (lowerCentralSeries_sup_eq_bot M N)

/-- Any finite join of nilpotent normal subgroups of `G` is normal and nilpotent. -/
theorem isNilpotent_finset_sup {G ι : Type*} [Group G] (s : Finset ι) (f : ι → Subgroup G)
    (hnorm : ∀ i ∈ s, (f i).Normal) (hnilp : ∀ i ∈ s, Group.IsNilpotent (f i)) :
    (s.sup f).Normal ∧ Group.IsNilpotent (s.sup f : Subgroup G) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨inferInstance, inferInstance⟩
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    obtain ⟨hs_norm, hs_nilp⟩ := ih
      (fun i hi => hnorm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hnilp i (Finset.mem_insert_of_mem hi))
    have ha_norm : (f a).Normal := hnorm a (Finset.mem_insert_self a s)
    have ha_nilp : Group.IsNilpotent (f a) := hnilp a (Finset.mem_insert_self a s)
    exact ⟨Subgroup.sup_normal (f a) (s.sup f), isNilpotent_sup (f a) (s.sup f)⟩

/-- The **Fitting subgroup** `F(G)` of a group `G`, defined as the join of all nilpotent normal
subgroups of `G`. -/
def fittingSubgroup (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- Every nilpotent normal subgroup of `G` is contained in the Fitting subgroup `F(G)`. -/
theorem le_fittingSubgroup {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [Group.IsNilpotent N] :
    N ≤ fittingSubgroup G :=
  le_sSup ⟨inferInstance, inferInstance⟩

/-- For any finite group `G`, the Fitting subgroup `F(G)` is normal and nilpotent (and hence
the unique largest nilpotent normal subgroup of `G`). -/
theorem fittingSubgroup_normal_and_isNilpotent (G : Type*) [Group G] [Finite G] :
    (fittingSubgroup G).Normal ∧ Group.IsNilpotent (fittingSubgroup G) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ Group.IsNilpotent N)
  have hEq : fittingSubgroup G = S.sup id := by
    unfold fittingSubgroup
    apply le_antisymm
    · refine sSup_le ?_
      rintro N ⟨hN1, hN2⟩
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN1, hN2⟩)
    · rw [Finset.sup_le_iff]
      intro N hN
      obtain ⟨_, hN1, hN2⟩ := Finset.mem_filter.mp hN
      exact le_sSup ⟨hN1, hN2⟩
  rw [hEq]
  exact isNilpotent_finset_sup S id
    (fun N hN => (Finset.mem_filter.mp hN).2.1)
    (fun N hN => (Finset.mem_filter.mp hN).2.2)

end

end FittingTheorem
