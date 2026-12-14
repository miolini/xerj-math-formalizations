module

public import Mathlib

/-!
# Kanamori-McAloon Theorem

This file formalizes the Kanamori-McAloon theorem (finite regressive Ramsey theorem):
for every `n, k : ℕ`, there exists `N : ℕ` such that every regressive coloring
`f : Finset ℕ → ℕ` (satisfying `f s < s.min' hs` whenever `s.card = n`, `s.Nonempty`,
and `0 < s.min' hs`) admits a min-homogeneous subset `H ⊆ Finset.range N` of
cardinality at least `k`.

The proof proceeds via:
1. Infinite Ramsey's theorem for `n`-element subsets of `ℕ` and finite colorings `Fin c`.
2. Infinite regressive Ramsey's theorem by iterating the infinite Ramsey theorem.
3. König's lemma / compactness on the finitely-branching tree of bad regressive colorings
   on `Finset.range N`.
-/

@[expose] public section

namespace KanamoriMcAloon

/-- A coloring `f : Finset ℕ → ℕ` is regressive on `n`-element sets if `f s < min s`
for every `n`-element nonempty `s` with `0 < min s`. -/
def IsRegressive (n : ℕ) (f : Finset ℕ → ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = n → (hs : s.Nonempty) → 0 < s.min' hs → f s < s.min' hs

/-- A finite set `H : Finset ℕ` is min-homogeneous for `f` on `n`-element subsets if
`f s = f t` whenever `s, t ∈ H.powersetCard n` have the same minimum element. -/
def IsMinHomogeneous (n : ℕ) (f : Finset ℕ → ℕ) (H : Finset ℕ) : Prop :=
  ∀ s ∈ H.powersetCard n, ∀ t ∈ H.powersetCard n,
    ∀ (hs : s.Nonempty) (ht : t.Nonempty), s.min' hs = t.min' ht → f s = f t

/-- An infinite set `I : Set ℕ` is min-homogeneous for `f` on `n`-element subsets if
`f s = f t` whenever `s, t` are `n`-element subsets of `I` with the same minimum element. -/
def SetMinHomogeneous (n : ℕ) (f : Finset ℕ → ℕ) (I : Set ℕ) : Prop :=
  ∀ s t : Finset ℕ, ↑s ⊆ I → ↑t ⊆ I → s.card = n → t.card = n →
    ∀ (hs : s.Nonempty) (ht : t.Nonempty), s.min' hs = t.min' ht → f s = f t

private lemma infinite_inter_gt (I : Set ℕ) (hI : I.Infinite) (m : ℕ) :
    (I ∩ { x : ℕ | m < x }).Infinite := by
  have h_sub : I \ Finset.range (m + 1) ⊆ I ∩ { x : ℕ | m < x } := by
    intro x ⟨hxI, hx_not⟩
    refine ⟨hxI, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hx_not
    exact hx_not
  exact (hI.sdiff (Finset.finite_toSet _)).mono h_sub

private lemma infinite_subset_nonempty (I : Set ℕ) (hI : I.Infinite) : I.Nonempty :=
  hI.nonempty

/-- Infinite Ramsey's theorem for `n`-element subsets of `ℕ` and finite colors `Fin c`. -/
theorem infinite_ramsey : ∀ (n c : ℕ) (I : Set ℕ), I.Infinite →
    ∀ (f : Finset ℕ → Fin c),
      ∃ J ⊆ I, J.Infinite ∧ ∃ col : Fin c,
        ∀ s : Finset ℕ, ↑s ⊆ J → s.card = n → f s = col := by
  intro n
  induction n with
  | zero =>
    intro c I hI f
    refine ⟨I, Set.Subset.rfl, hI, f ∅, fun s _ hs => ?_⟩
    rw [Finset.card_eq_zero.mp hs]
  | succ n ih =>
    intro c I hI f
    -- Build a nested sequence of infinite subsets `J k` and elements `m k ∈ J k`.
    let step : { J : Set ℕ // J ⊆ I ∧ J.Infinite } →
        Σ' (m : ℕ) (col : Fin c) (J' : { J : Set ℕ // J ⊆ I ∧ J.Infinite }),
          m ∈ J'.1 → False := by
      intro ⟨J, hJI, hJ_inf⟩
      classical
      let m := hJ_inf.nonempty.some
      let J_gt : Set ℕ := J ∩ { x : ℕ | m < x }
      have hJ_gt_inf : J_gt.Infinite := infinite_inter_gt J hJ_inf m
      have h_rec := ih c J_gt hJ_gt_inf (fun s => f (insert m s))
      let J' := Classical.choose h_rec
      have hJ'_spec := Classical.choose_spec h_rec
      let col := Classical.choose hJ'_spec.2.2
      exact ⟨m, col, ⟨J', hJ'_spec.1.trans (Set.inter_subset_left.trans hJI), hJ'_spec.2.1⟩,
        fun hm => by
          have hm_gt := (hJ'_spec.1 hm).2
          exact Nat.lt_irrefl m hm_gt⟩
    -- Actually package the full specification cleanly in a subtype.
    let State := { J : Set ℕ // J ⊆ I ∧ J.Infinite }
    let Next (S : State) :=
      { d : ℕ × Fin c × State //
        d.1 ∈ S.1 ∧
        d.2.2.1 ⊆ S.1 ∩ { x : ℕ | d.1 < x } ∧
        ∀ s : Finset ℕ, ↑s ⊆ d.2.2.1 → s.card = n → f (insert d.1 s) = d.2.1 }
    have hNext : ∀ S : State, Nonempty (Next S) := by
      intro ⟨J, hJI, hJ_inf⟩
      obtain ⟨m, hmJ⟩ := hJ_inf.nonempty
      have hJ_gt_inf : (J ∩ { x : ℕ | m < x }).Infinite := infinite_inter_gt J hJ_inf m
      obtain ⟨J', hJ'_sub, hJ'_inf, col, hJ'_mono⟩ := ih c _ hJ_gt_inf (fun s => f (insert m s))
      exact ⟨⟨(m, col, ⟨J', hJ'_sub.trans (Set.inter_subset_left.trans hJI), hJ'_inf⟩),
        hmJ, hJ'_sub, hJ'_mono⟩⟩
    let chooseNext (S : State) : Next S := Classical.choice (hNext S)
    let seq : ℕ → Σ S : State, Next S :=
      Nat.rec
        (⟨⟨I, Set.Subset.rfl, hI⟩, chooseNext ⟨I, Set.Subset.rfl, hI⟩⟩)
        (fun _ prev => ⟨prev.2.1.2.2, chooseNext prev.2.1.2.2⟩)
    let m (k : ℕ) : ℕ := (seq k).2.1.1
    let col (k : ℕ) : Fin c := (seq k).2.1.2.1
    let S (k : ℕ) : State := (seq k).1
    have hm_mem : ∀ k, m k ∈ (S k).1 := fun k => (seq k).2.2.1
    have hS_succ : ∀ k, (S (k + 1)).1 ⊆ (S k).1 ∩ { x : ℕ | m k < x } :=
      fun k => (seq k).2.2.2.1
    have hm_mono : ∀ k₁ k₂, k₁ < k₂ → m k₁ < m k₂ ∧ m k₂ ∈ (S (k₁ + 1)).1 := by
      intro k₁ k₂ hk
      induction k₂ with
      | zero => omega
      | succ k₂ ihk =>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · obtain ⟨_, hk₂_mem⟩ := ihk hlt
          have h_mem_next : m (k₂ + 1) ∈ (S (k₂ + 1)).1 := hm_mem (k₂ + 1)
          have h_in_k₂ : m (k₂ + 1) ∈ (S k₂).1 ∩ { x : ℕ | m k₂ < x } := hS_succ k₂ h_mem_next
          -- Show S (k₂ + 1) ⊆ S (k₁ + 1) by induction on k₂ - k₁.
          have h_sub : ∀ d, (S (k₁ + 1 + d)).1 ⊆ (S (k₁ + 1)).1 := by
            intro d
            induction d with
            | zero => exact Set.Subset.rfl
            | succ d ihd => exact (hS_succ (k₁ + 1 + d)).trans (Set.inter_subset_left.trans ihd)
          have h_eq : k₂ + 1 = k₁ + 1 + (k₂ - k₁) := by omega
          have hk₂1_in : m (k₂ + 1) ∈ (S (k₁ + 1)).1 := h_sub (k₂ - k₁) (h_eq ▸ h_mem_next)
          have hk₂1_gt : m k₁ < m (k₁ + 1) → m k₁ < m (k₂ + 1) := by
            intro _
            -- `m (k₂ + 1) ∈ (S (k₁ + 1)).1 ⊆ {x | m k₁ < x}`
            exact (hS_succ k₁ hk₂1_in).2
          exact ⟨hk₂1_gt ((hS_succ k₁ (hm_mem (k₁ + 1))).2), hk₂1_in⟩
        · have h_mem : m (k₁ + 1) ∈ (S (k₁ + 1)).1 := hm_mem (k₁ + 1)
          exact ⟨(hS_succ k₁ h_mem).2, h_mem⟩
    have h_col_inf : ∃ c₀ : Fin c, { k : ℕ | col k = c₀ }.Infinite := by
      have h_ne : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
      by_contra h_none
      push Not at h_none
      have h_fin : (Set.univ : Set ℕ).Finite := by
        have h_eq : (Set.univ : Set ℕ) = ⋃ c₀ : Fin c, { k : ℕ | col k = c₀ } := by
          ext k; simp
        rw [h_eq]
        exact Set.finite_iUnion h_none
      exact h_ne h_fin
    obtain ⟨c₀, hc₀_inf⟩ := h_col_inf
    let J : Set ℕ := m '' { k : ℕ | col k = c₀ }
    have hm_inj : Function.Injective m := by
      intro k₁ k₂ heq
      rcases lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd heq (Nat.ne_of_lt (hm_mono k₁ k₂ h).1)
      · exact h
      · exact absurd heq.symm (Nat.ne_of_lt (hm_mono k₂ k₁ h).1)
    refine ⟨J, ?_, hc₀_inf.image (hm_inj.injOn), c₀, ?_⟩
    · rintro x ⟨k, _, rfl⟩
      exact (S k).2.1 (hm_mem k)
    · intro s hsJ hscard
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ := s.min' hs_ne
      have hx₀_mem : x₀ ∈ J := hsJ (Finset.min'_mem s hs_ne)
      obtain ⟨k₀, hk₀_col, hk₀_eq⟩ := hx₀_mem
      have hs_eq : s = insert (m k₀) (s.erase x₀) := by
        rw [hk₀_eq, Finset.insert_erase (Finset.min'_mem s hs_ne)]
      have hs'_card : (s.erase x₀).card = n := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem s hs_ne), hscard]; simp
      have hs'_sub : ↑(s.erase x₀) ⊆ (seq k₀).2.1.2.2.1 := by
        intro y hy
        have hy_erase : y ∈ s.erase x₀ := hy
        have hy_s : y ∈ s := Finset.mem_of_mem_erase hy_erase
        have hy_ne : y ≠ x₀ := Finset.ne_of_mem_erase hy_erase
        have hy_ge : x₀ ≤ y := Finset.min'_le s y hy_s
        have hy_gt : m k₀ < y := hk₀_eq ▸ lt_of_le_of_ne hy_ge hy_ne.symm
        obtain ⟨k₁, _, hk₁_eq⟩ := hsJ hy_s
        have hk₀_lt_k₁ : k₀ < k₁ := by
          by_contra hle
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · exact Nat.lt_irrefl _ (hk₁_eq ▸ hy_gt)
          · exact Nat.lt_asymm (hm_mono k₁ k₀ hlt).1 (hk₁_eq ▸ hy_gt)
        have hm₁_mem := (hm_mono k₀ k₁ hk₀_lt_k₁).2
        rw [← hk₁_eq]
        exact hm₁_mem
      rw [hs_eq]
      exact ((seq k₀).2.2.2.2 (s.erase x₀) hs'_sub hs'_card).trans hk₀_col

/-- Infinite regressive Ramsey theorem: every regressive coloring `f : Finset ℕ → ℕ`
on `n`-element subsets admits an infinite min-homogeneous set `I : Set ℕ`. -/
theorem infinite_regressive_ramsey (n : ℕ) (f : Finset ℕ → ℕ) (hf : IsRegressive n f) :
    ∃ I : Set ℕ, I.Infinite ∧ SetMinHomogeneous n f I := by
  cases n with
  | zero =>
    refine ⟨Set.univ, Set.infinite_univ, fun s t _ _ hscard _ hs _ _ => ?_⟩
    exact absurd hscard (by have := Finset.card_pos.mpr hs; omega)
  | succ n =>
    let I₀ : Set ℕ := { x : ℕ | 0 < x }
    have hI₀ : I₀.Infinite := (Set.univ_inter I₀) ▸ infinite_inter_gt Set.univ Set.infinite_univ 0
    let State := { J : Set ℕ // J ⊆ I₀ ∧ J.Infinite }
    let Next (S : State) :=
      { d : ℕ × State //
        d.1 ∈ S.1 ∧
        d.2.1 ⊆ S.1 ∩ { x : ℕ | d.1 < x } ∧
        ∃ col : ℕ, ∀ s : Finset ℕ, ↑s ⊆ d.2.1 → s.card = n → f (insert d.1 s) = col }
    have hNext : ∀ S : State, Nonempty (Next S) := by
      classical
      intro ⟨J, hJI₀, hJ_inf⟩
      obtain ⟨m, hmJ⟩ := hJ_inf.nonempty
      have hm_pos : 0 < m := hJI₀ hmJ
      have hJ_gt_inf : (J ∩ { x : ℕ | m < x }).Infinite := infinite_inter_gt J hJ_inf m
      let g : Finset ℕ → Fin m := fun s =>
        if hs : (s : Set ℕ) ⊆ J ∩ { x : ℕ | m < x } ∧ s.card = n then
          ⟨f (insert m s), by
            have hs_ne : (insert m s).Nonempty := Finset.insert_nonempty m s
            have hmin : (insert m s).min' hs_ne = m := by
              apply le_antisymm
              · exact Finset.min'_le _ _ (Finset.mem_insert_self m s)
              · apply Finset.le_min'
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact le_rfl
                · exact le_of_lt (hs.1 hys).2
            have hm_not : m ∉ s := fun hm_in => Nat.lt_irrefl m (hs.1 hm_in).2
            have hcard : (insert m s).card = n + 1 := by
              rw [Finset.card_insert_of_notMem hm_not, hs.2]
            have hlt := hf (insert m s) hcard hs_ne (hmin.symm ▸ hm_pos)
            rwa [hmin] at hlt⟩
        else ⟨0, hm_pos⟩
      obtain ⟨J', hJ'_sub, hJ'_inf, col, hJ'_mono⟩ := infinite_ramsey n m _ hJ_gt_inf g
      refine ⟨⟨(m, ⟨J', hJ'_sub.trans (Set.inter_subset_left.trans hJI₀), hJ'_inf⟩),
        hmJ, hJ'_sub, col.1, fun s hs_sub hs_card => ?_⟩⟩
      have hs_gt : ↑s ⊆ J ∩ { x : ℕ | m < x } := hs_sub.trans hJ'_sub
      have h_eq := congrArg Fin.val (hJ'_mono s hs_sub hs_card)
      dsimp only [g] at h_eq
      rwa [dite_eq_left ⟨hs_gt, hs_card⟩] at h_eq
    let chooseNext (S : State) : Next S := Classical.choice (hNext S)
    let seq : ℕ → Σ S : State, Next S :=
      Nat.rec
        (⟨⟨I₀, Set.Subset.rfl, hI₀⟩, chooseNext ⟨I₀, Set.Subset.rfl, hI₀⟩⟩)
        (fun _ prev => ⟨prev.2.1.2, chooseNext prev.2.1.2⟩)
    let m (k : ℕ) : ℕ := (seq k).2.1.1
    let S (k : ℕ) : State := (seq k).1
    have hm_mem : ∀ k, m k ∈ (S k).1 := fun k => (seq k).2.2.1
    have hS_succ : ∀ k, (S (k + 1)).1 ⊆ (S k).1 ∩ { x : ℕ | m k < x } :=
      fun k => (seq k).2.2.2.1
    have hm_mono : ∀ k₁ k₂, k₁ < k₂ → m k₁ < m k₂ ∧ m k₂ ∈ (S (k₁ + 1)).1 := by
      intro k₁ k₂ hk
      induction k₂ with
      | zero => omega
      | succ k₂ ihk =>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · obtain ⟨_, hk₂_mem⟩ := ihk hlt
          have h_mem_next : m (k₂ + 1) ∈ (S (k₂ + 1)).1 := hm_mem (k₂ + 1)
          have h_sub : ∀ d, (S (k₁ + 1 + d)).1 ⊆ (S (k₁ + 1)).1 := by
            intro d
            induction d with
            | zero => exact Set.Subset.rfl
            | succ d ihd => exact (hS_succ (k₁ + 1 + d)).trans (Set.inter_subset_left.trans ihd)
          have h_eq : k₂ + 1 = k₁ + 1 + (k₂ - k₁) := by omega
          have hk₂1_in : m (k₂ + 1) ∈ (S (k₁ + 1)).1 := h_sub (k₂ - k₁) (h_eq ▸ h_mem_next)
          exact ⟨(hS_succ k₁ hk₂1_in).2, hk₂1_in⟩
        · have h_mem : m (k₁ + 1) ∈ (S (k₁ + 1)).1 := hm_mem (k₁ + 1)
          exact ⟨(hS_succ k₁ h_mem).2, h_mem⟩
    have hm_inj : Function.Injective m := by
      intro k₁ k₂ heq
      rcases lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd heq (Nat.ne_of_lt (hm_mono k₁ k₂ h).1)
      · exact h
      · exact absurd heq.symm (Nat.ne_of_lt (hm_mono k₂ k₁ h).1)
    refine ⟨Set.range m, Set.infinite_range_of_injective hm_inj, ?_⟩
    intro s t hsI htI hscard htcard hs ht hmin
    have hs_min_mem : s.min' hs ∈ Set.range m := hsI (Finset.min'_mem s hs)
    have ht_min_mem : t.min' ht ∈ Set.range m := htI (Finset.min'_mem t ht)
    obtain ⟨k, hk_eq⟩ := hs_min_mem
    obtain ⟨col, hcol⟩ := (seq k).2.2.2.2
    have h_eval : ∀ (u : Finset ℕ) (hu : u.Nonempty), ↑u ⊆ Set.range m → u.card = n + 1 →
        u.min' hu = m k → f u = col := by
      intro u hu huI hucard humin
      have hu_eq : u = insert (m k) (u.erase (u.min' hu)) := by
        rw [← humin, Finset.insert_erase (Finset.min'_mem u hu)]
      have hu'_card : (u.erase (u.min' hu)).card = n := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem u hu), hucard]; simp
      have hu'_sub : ↑(u.erase (u.min' hu)) ⊆ (seq k).2.1.2.1 := by
        intro y hy
        have hy_u : y ∈ u := Finset.mem_of_mem_erase hy
        have hy_ne : y ≠ u.min' hu := Finset.ne_of_mem_erase hy
        have hy_gt : m k < y := humin ▸ lt_of_le_of_ne (Finset.min'_le u y hy_u) hy_ne.symm
        obtain ⟨k₁, hk₁_eq⟩ := huI hy_u
        have hk_lt : k < k₁ := by
          by_contra hle
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · exact Nat.lt_irrefl _ (hk₁_eq ▸ hy_gt)
          · exact Nat.lt_asymm (hm_mono k₁ k hlt).1 (hk₁_eq ▸ hy_gt)
        rw [← hk₁_eq]
        exact (hm_mono k k₁ hk_lt).2
      rw [hu_eq]
      exact hcol (u.erase (u.min' hu)) hu'_sub hu'_card
    exact (h_eval s hs hsI hscard hk_eq.symm).trans (h_eval t ht htI htcard (hmin.symm.trans hk_eq.symm)).symm

/-- **Kanamori-McAloon theorem (1982)**: for every `n, k : ℕ`, there exists `N : ℕ`
such that every regressive coloring `f : Finset ℕ → ℕ` on `n`-element subsets has a
min-homogeneous subset `H ⊆ Finset.range N` with `k ≤ H.card`. -/
theorem kanamori_mcaloon (n k : ℕ) :
    ∃ N : ℕ, ∀ f : Finset ℕ → ℕ, IsRegressive n f →
      ∃ H : Finset ℕ, H ⊆ Finset.range N ∧ k ≤ H.card ∧ IsMinHomogeneous n f H := by
  cases n with
  | zero =>
    refine ⟨k, fun f _ => ⟨Finset.range k, Finset.Subset.rfl, by simp, fun s hs _ _ hne _ _ => ?_⟩⟩
    exact absurd (Finset.mem_powersetCard.mp hs).2 (by have := Finset.card_pos.mpr hne; omega)
  | succ n =>
    classical
    by_contra h_neg
    push Not at h_neg
    -- Work on `Finset.Ico 1 (N + 1)` so every nonempty subset has `0 < s.min'`.
    let PartialColoring (N : ℕ) :=
      { c : (s : (Finset.Ico 1 (N + 1)).powersetCard (n + 1)) → ℕ //
        (∀ s (hs : s.1.Nonempty), c s < s.1.min' hs) ∧
        ¬ ∃ H : Finset ℕ, H ⊆ Finset.Ico 1 (N + 1) ∧ k ≤ H.card ∧
          IsMinHomogeneous (n + 1)
            (fun s => if hs : s ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) then c ⟨s, hs⟩ else 0) H }
    have h_nonempty : ∀ N, Nonempty (PartialColoring N) := by
      intro N
      obtain ⟨f, hf_reg, hf_bad⟩ := h_neg (N + 1)
      refine ⟨⟨fun s => f s.1, ?_, ?_⟩⟩
      · intro s hs
        have hs_mem := (Finset.mem_powersetCard.mp s.2).1 (Finset.min'_mem s.1 hs)
        have hpos : 0 < s.1.min' hs := (Finset.mem_Ico.mp hs_mem).1
        exact hf_reg s.1 (Finset.mem_powersetCard.mp s.2).2 hs hpos
      · rintro ⟨H, hHN, hHk, hH_hom⟩
        apply hf_bad H (hHN.trans (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)) hHk
        intro s hs t ht hsn htn hmin
        have hsN : s ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hs).1.trans hHN, (Finset.mem_powersetCard.mp hs).2⟩
        have htN : t ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp ht).1.trans hHN, (Finset.mem_powersetCard.mp ht).2⟩
        have h_eq := hH_hom s hs t ht hsn htn hmin
        dsimp only at h_eq
        rwa [dite_eq_left hsN, dite_eq_left htN] at h_eq
    have h_finite : ∀ N, Finite (PartialColoring N) := by
      intro N
      let inj : PartialColoring N → ((s : (Finset.Ico 1 (N + 1)).powersetCard (n + 1)) → Fin (N + 1)) :=
        fun ⟨c, hc_reg, _⟩ s =>
          ⟨c s, by
            have hs : s.1.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; omega)
            have h1 := hc_reg s hs
            have h2 : s.1.min' hs < N + 1 :=
              (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp s.2).1 (Finset.min'_mem s.1 hs))).2
            omega⟩
      have hinj : Function.Injective inj := by
        rintro ⟨c₁, h1, h1'⟩ ⟨c₂, h2, h2'⟩ heq
        ext s
        exact congrArg Fin.val (congrFun heq s)
      exact Finite.of_injective inj hinj
    let restrict {M N : ℕ} (hMN : M ≤ N) (c : PartialColoring N) : PartialColoring M :=
      ⟨fun s => c.1 ⟨s.1, Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp s.2).1.trans (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hMN 1)),
         (Finset.mem_powersetCard.mp s.2).2⟩⟩,
       fun s hs => c.2.1 _ hs,
       fun ⟨H, hHM, hHk, hH_hom⟩ => c.2.2 ⟨H, hHM.trans (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hMN 1)), hHk, fun s hs t ht hsn htn hmin => by
         have hsM : s ∈ (Finset.Ico 1 (M + 1)).powersetCard (n + 1) :=
           Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hs).1.trans hHM, (Finset.mem_powersetCard.mp hs).2⟩
         have htM : t ∈ (Finset.Ico 1 (M + 1)).powersetCard (n + 1) :=
           Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp ht).1.trans hHM, (Finset.mem_powersetCard.mp ht).2⟩
         have hsN : s ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
           Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hsM).1.trans (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hMN 1)), (Finset.mem_powersetCard.mp hsM).2⟩
         have htN : t ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
           Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp htM).1.trans (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hMN 1)), (Finset.mem_powersetCard.mp htM).2⟩
         have h_eq := hH_hom s hs t ht hsn htn hmin
         dsimp only at h_eq
         rw [dite_eq_left hsM, dite_eq_left htM] at h_eq
         simpa only [dite_eq_left hsN, dite_eq_left htN] using h_eq⟩⟩
    let HasExt (N : ℕ) (c : PartialColoring N) : Prop :=
      ∀ M, (hNM : N ≤ M) → ∃ d : PartialColoring M, restrict hNM d = c
    have h0_ext : ∃ c : PartialColoring 0, HasExt 0 c := by
      have := h_finite 0
      let : Fintype (PartialColoring 0) := Fintype.ofFinite _
      by_contra h_none
      dsimp only [HasExt] at h_none
      push Not at h_none
      choose M hM_le0 hM using h_none
      let M_max := Finset.univ.sup M
      obtain ⟨d⟩ := h_nonempty M_max
      let c₀ := restrict (Nat.zero_le M_max) d
      have hM_le : M c₀ ≤ M_max := Finset.le_sup (Finset.mem_univ c₀)
      have h_restrict_eq : restrict (hM_le0 c₀) (restrict hM_le d) = c₀ := by
        ext s; rfl
      exact hM c₀ (restrict hM_le d) h_restrict_eq
    have h_step : ∀ N (c : PartialColoring N), HasExt N c →
        ∃ c' : PartialColoring (N + 1), restrict (Nat.le_succ N) c' = c ∧ HasExt (N + 1) c' := by
      intro N c hc
      have := h_finite (N + 1)
      let : Fintype (PartialColoring (N + 1)) := Fintype.ofFinite _
      by_contra h_none
      dsimp only [HasExt] at h_none
      push Not at h_none
      let S := Finset.univ.filter (fun c' : PartialColoring (N + 1) => restrict (Nat.le_succ N) c' = c)
      have h_bad : ∀ c' ∈ S, ∃ M, ∃ (hNM : N + 1 ≤ M), ∀ d : PartialColoring M, restrict hNM d ≠ c' := by
        intro c' hc'
        have hc'_eq : restrict (Nat.le_succ N) c' = c := (Finset.mem_filter.mp hc').2
        exact h_none c' hc'_eq
      choose M hNM hM using h_bad
      let M_max := S.attach.sup (fun x => M x.1 x.2)
      let M_big := max (N + 1) M_max
      obtain ⟨d, hd_eq⟩ := hc M_big (Nat.le_trans (Nat.le_succ N) (le_max_left _ _))
      let c' := restrict (le_max_left (N + 1) M_max) d
      have hc'_mem : c' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext s
        exact congrArg (fun (x : PartialColoring N) => x.1 s) hd_eq⟩
      have hM_le : M c' hc'_mem ≤ M_big :=
        le_trans (Finset.le_sup (f := fun x : S => M x.1 x.2) (Finset.mem_attach S ⟨c', hc'_mem⟩)) (le_max_right _ _)
      exact hM c' hc'_mem (restrict hM_le d) (by ext s; rfl)
    let ExtPair (N : ℕ) := { c : PartialColoring N // HasExt N c }
    let seq : ∀ N, ExtPair N :=
      Nat.rec ⟨h0_ext.choose, h0_ext.choose_spec⟩
        (fun N prev =>
          let h := h_step N prev.1 prev.2
          ⟨h.choose, h.choose_spec.2⟩)
    have h_coh : ∀ {M N : ℕ} (hMN : M ≤ N), restrict hMN (seq N).1 = (seq M).1 := by
      intro M N hMN
      induction N with
      | zero =>
        obtain rfl : M = 0 := Nat.le_zero.mp hMN
        rfl
      | succ N ih =>
        rcases Nat.lt_or_eq_of_le hMN with hlt | rfl
        · have h_succ : restrict (Nat.le_succ N) (seq (N + 1)).1 = (seq N).1 :=
            (h_step N (seq N).1 (seq N).2).choose_spec.1
          have h_ih := ih (Nat.le_of_lt_succ hlt)
          ext s
          have hsN : s.1 ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
            Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp s.2).1.trans (Finset.Ico_subset_Ico_right (Nat.add_le_add_right (Nat.le_of_lt_succ hlt) 1)), (Finset.mem_powersetCard.mp s.2).2⟩
          have h1 := congrArg (fun x => x.1 ⟨s.1, hsN⟩) h_succ
          have h2 := congrArg (fun x => x.1 s) h_ih
          exact h1.trans h2
        · rfl
    let F : Finset ℕ → ℕ := fun s =>
      if hs : s.Nonempty then
        if h_sub : s ⊆ Finset.Ico 1 (s.max' hs + 1) then
          if hcard : s.card = n + 1 then
            (seq (s.max' hs)).1.1 ⟨s, Finset.mem_powersetCard.mpr ⟨h_sub, hcard⟩⟩
          else 0
        else 0
      else 0
    have hF_reg : IsRegressive (n + 1) F := by
      intro s hscard hs hpos
      dsimp only [F]
      rw [dite_eq_left hs]
      split_ifs with h_sub
      · exact (seq (s.max' hs)).1.2.1 _ hs
      · exact hpos
    obtain ⟨I, hI_inf, hI_hom⟩ := infinite_regressive_ramsey (n + 1) F hF_reg
    -- Pick `k` elements of `I ∩ {x | 0 < x}`.
    have hI_pos_inf : (I ∩ { x : ℕ | 0 < x }).Infinite := infinite_inter_gt I hI_inf 0
    obtain ⟨H, hHI, hHcard⟩ := hI_pos_inf.exists_subset_card_eq k
    let N := H.sup id
    have hHN : H ⊆ Finset.Ico 1 (N + 1) := by
      intro x hx
      refine Finset.mem_Ico.mpr ⟨(hHI hx).2, ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    apply (seq N).1.2.2 ⟨H, hHN, le_of_eq hHcard.symm, ?_⟩
    intro s hs t ht hsn htn hmin
    have hsN : s ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hs).1.trans hHN, (Finset.mem_powersetCard.mp hs).2⟩
    have htN : t ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1) :=
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp ht).1.trans hHN, (Finset.mem_powersetCard.mp ht).2⟩
    have h_eval : ∀ u (huN : u ∈ (Finset.Ico 1 (N + 1)).powersetCard (n + 1)),
        (seq N).1.1 ⟨u, huN⟩ = F u := by
      intro u huN
      have hu_ne : u.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp huN).2]; omega)
      have hu_sub : u ⊆ Finset.Ico 1 (u.max' hu_ne + 1) := by
        intro x hx
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp huN).1 hx)).1,
          Nat.lt_succ_of_le (Finset.le_max' u x hx)⟩
      have hu_le : u.max' hu_ne ≤ N := by
        have := (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp huN).1 (Finset.max'_mem u hu_ne))).2
        omega
      have h_eq := congrArg (fun x => x.1 ⟨u, Finset.mem_powersetCard.mpr ⟨hu_sub, (Finset.mem_powersetCard.mp huN).2⟩⟩)
        (h_coh hu_le)
      dsimp only [F]
      rw [dite_eq_left hu_ne, dite_eq_left hu_sub, dite_eq_left (Finset.mem_powersetCard.mp huN).2]
      exact h_eq
    dsimp only
    rw [dite_eq_left hsN, dite_eq_left htN, h_eval s hsN, h_eval t htN]
    exact hI_hom s t (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hs).1 |>.trans (fun x hx => (hHI hx).1))
      (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp ht).1 |>.trans (fun x hx => (hHI hx).1))
      (Finset.mem_powersetCard.mp hs).2 (Finset.mem_powersetCard.mp ht).2 hsn htn hmin

end KanamoriMcAloon
