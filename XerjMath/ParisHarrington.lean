/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Paris-Harrington Theorem

This file formalizes the **Paris-Harrington theorem** (1977), the strengthened finite Ramsey
theorem that is true in standard arithmetic but unprovable in Peano Arithmetic.

## Main Results

- `ParisHarrington.infinite_ramsey`: The infinite Ramsey theorem for `k`-element subsets of an
  infinite set `S ⊆ ℕ` with finitely many colors.
- `ParisHarrington.paris_harrington`: For all `k m : ℕ` and every nonempty finite color type `C`,
  there exists `N : ℕ` such that every `C`-coloring of the `k`-element subsets of
  `Finset.range N` admits a monochromatic subset `H ⊆ Finset.range N` with `m ≤ H.card` and
  `H.min' hH ≤ H.card` (relative largeness).
- `ParisHarrington.paris_harrington_nat`: The `Fin r` specialization for `0 < r`.
-/

open Set Finset

public section

namespace ParisHarrington

/-- A set `H ⊆ ℕ` is `k`-monochromatic for a coloring `c : Finset ℕ → C` if all `k`-element
finite subsets of `H` receive the same color. -/
def IsMonochromatic {C : Type*} (k : ℕ) (c : Finset ℕ → C) (H : Set ℕ) : Prop :=
  ∃ color : C, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ H → s.card = k → c s = color

/-- A finite set `H : Finset ℕ` is `k`-monochromatic for `c : Finset ℕ → C` if all `k`-element
subsets of `H` receive the same color. -/
def IsMonochromaticFinset {C : Type*} (k : ℕ) (c : Finset ℕ → C) (H : Finset ℕ) : Prop :=
  ∃ color : C, ∀ s ⊆ H, s.card = k → c s = color

/-- **Infinite Ramsey's Theorem**: For every `k : ℕ`, every finite nonempty color type `C`, every
infinite set `S ⊆ ℕ`, and every coloring `c : Finset ℕ → C`, there exists an infinite subset
`H ⊆ S` that is `k`-monochromatic for `c`. -/
theorem infinite_ramsey {C : Type*} [Finite C] [Nonempty C] :
    ∀ (k : ℕ) (S : Set ℕ), S.Infinite → ∀ (c : Finset ℕ → C),
      ∃ H : Set ℕ, H ⊆ S ∧ H.Infinite ∧ IsMonochromatic k c H
  | 0, S, hS, c => by
    refine ⟨S, Subset.rfl, hS, c ∅, fun s _ hs => ?_⟩
    rw [Finset.card_eq_zero.mp hs]
  | k + 1, S, hS, c => by
    -- Build a decreasing chain of infinite sets `S_i`, elements `x_i ∈ S_i` with `x_i < S_{i+1}`,
    -- and colors `col_i` such that `s ↦ c (insert x_i s)` is constant `col_i` on `S_{i+1}`.
    have step : ∀ (T : Set ℕ), T.Infinite →
        ∃ (x : ℕ) (T' : Set ℕ) (col : C),
          x ∈ T ∧ T' ⊆ T ∧ T'.Infinite ∧ (∀ y ∈ T', x < y) ∧
            (∀ s : Finset ℕ, (s : Set ℕ) ⊆ T' → s.card = k → c (insert x s) = col) := by
      intro T hT
      obtain ⟨x, hx⟩ := hT.nonempty
      let T_gt : Set ℕ := T ∩ {y | x < y}
      have hT_gt : T_gt.Infinite := by
        have hdiff : T \ T_gt ⊆ (Finset.range (x + 1) : Set ℕ) := by
          intro y hy
          simp only [Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq, not_and, not_lt, T_gt] at hy
          simp only [Finset.mem_coe, Finset.mem_range]
          have := hy.2 hy.1
          omega
        exact (hT.sdiff ((Finset.finite_toSet _).subset hdiff)).mono
          fun y hy => by by_contra h; exact hy.2 ⟨hy.1, h⟩
      obtain ⟨T', hT'sub, hT'inf, col, hcol⟩ :=
        infinite_ramsey k T_gt hT_gt (fun s => c (insert x s))
      exact ⟨x, T', col, hx, hT'sub.trans inter_subset_left, hT'inf,
        fun y hy => (hT'sub hy).2, hcol⟩
    -- Define the sequence `(x_i, T_i, col_i)` by recursion on `i`.
    let State := { T : Set ℕ // T.Infinite }
    let next (st : State) : ℕ × State × C :=
      let h := Classical.choose_spec (step st.1 st.2)
      let x := Classical.choose (step st.1 st.2)
      let T' := Classical.choose h
      let h2 := Classical.choose_spec h
      let col := Classical.choose h2
      ⟨x, ⟨T', (Classical.choose_spec h2).2.2.1⟩, col⟩
    let seq : ℕ → ℕ × State × C := Nat.rec
      (next ⟨S, hS⟩)
      (fun _ prev => next prev.2.1)
    -- Actually easier: define `stateSeq : ℕ → State` first so `seq i` is `next (stateSeq i)`.
    let stateSeq : ℕ → State := Nat.rec ⟨S, hS⟩ (fun _ st => (next st).2.1)
    let x (i : ℕ) : ℕ := (next (stateSeq i)).1
    let col (i : ℕ) : C := (next (stateSeq i)).2.2
    have hstate_sub : ∀ i, (stateSeq (i + 1)).1 ⊆ (stateSeq i).1 := by
      intro i
      dsimp only [stateSeq, next]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (stateSeq i).1 (stateSeq i).2)))).2.1
    have hstate_sub_le : ∀ {i j : ℕ}, i ≤ j → (stateSeq j).1 ⊆ (stateSeq i).1 := by
      intro i j hij
      induction hij with
      | refl => exact Subset.rfl
      | step _ ih => exact (hstate_sub _).trans ih
    have hx_mem : ∀ i, x i ∈ (stateSeq i).1 := by
      intro i
      dsimp only [x, next]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (stateSeq i).1 (stateSeq i).2)))).1
    have hx_lt_next : ∀ i, ∀ y ∈ (stateSeq (i + 1)).1, x i < y := by
      intro i y hy
      dsimp only [x, stateSeq, next] at hy ⊢
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (stateSeq i).1 (stateSeq i).2)))).2.2.2.1 y hy
    have hcol_spec : ∀ i, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ (stateSeq (i + 1)).1 →
        s.card = k → c (insert (x i) s) = col i := by
      intro i
      dsimp only [x, col, stateSeq, next]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (stateSeq i).1 (stateSeq i).2)))).2.2.2.2
    have hx_strictMono : StrictMono x := by
      intro i j hij
      have hmem : x j ∈ (stateSeq (i + 1)).1 :=
        hstate_sub_le hij (hx_mem j)
      exact hx_lt_next i (x j) hmem
    -- By pigeonhole, some color appears infinitely often among `col i`.
    obtain ⟨color, hI_inf⟩ := Finite.exists_infinite_fiber col
    let I : Set ℕ := col ⁻¹' {color}
    let H : Set ℕ := x '' I
    refine ⟨H, ?_, Set.Infinite.image hx_strictMono.injective.injOn (Set.infinite_coe_iff.mp hI_inf), color, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact hstate_sub_le (Nat.zero_le i) (hx_mem i)
    · intro s hsH hscard
      have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
      let a := s.min' hsne
      have ha_mem : a ∈ s := Finset.min'_mem s hsne
      have haH : a ∈ H := hsH ha_mem
      rcases haH with ⟨i, hiI, hai⟩
      have h_erase_sub : ((s.erase a : Finset ℕ) : Set ℕ) ⊆ (stateSeq (i + 1)).1 := by
        intro b hb
        simp only [Finset.mem_coe, Finset.mem_erase] at hb
        have hbH : b ∈ H := hsH hb.2
        rcases hbH with ⟨j, _, rfl⟩
        have ha_lt_b : a < x j := lt_of_le_of_ne (Finset.min'_le s (x j) hb.2) hb.1.symm
        have hij : i < j := hx_strictMono.lt_iff_lt.mp (hai.symm ▸ ha_lt_b)
        exact hstate_sub_le hij (hx_mem j)
      have h_erase_card : (s.erase a).card = k := by
        rw [Finset.card_erase_of_mem ha_mem, hscard]
        omega
      have h_ins : insert (x i) (s.erase a) = s := by
        rw [hai, Finset.insert_erase ha_mem]
      rw [← h_ins, hcol_spec i (s.erase a) h_erase_sub h_erase_card]
      exact hiI

/-- **Paris-Harrington Theorem**: For every `k m : ℕ` and every finite nonempty color type `C`,
there exists `N : ℕ` such that every coloring `c : Finset ℕ → C` admits a monochromatic finite
subset `H ⊆ Finset.range N` with `m ≤ H.card` and `H.min' hH ≤ H.card`. -/
theorem paris_harrington (k m : ℕ) {C : Type*} [Finite C] [Nonempty C] :
    ∃ N : ℕ, ∀ c : Finset ℕ → C,
      ∃ (H : Finset ℕ) (hH : H.Nonempty),
        H ⊆ Finset.range N ∧ m ≤ H.card ∧ H.min' hH ≤ H.card ∧
          IsMonochromaticFinset k c H := by
  classical
  by_contra h_neg
  push Not at h_neg
  -- For every `N`, there is a counterexample coloring `bad N : Finset ℕ → C`.
  choose bad hbad using h_neg
  -- Build a nested sequence of infinite sets `A_n ⊆ ℕ` of indices on which `bad N` agrees
  -- on `(Finset.range n).powersetCard k`.
  have stepA : ∀ (n : ℕ) (A : Set ℕ), A.Infinite →
      ∃ A' : Set ℕ, A' ⊆ A ∧ A'.Infinite ∧
        ∃ g : (Finset.range n).powersetCard k → C,
          ∀ N ∈ A', ∀ s : (Finset.range n).powersetCard k, bad N s.1 = g s := by
    intro n A hA
    let restr (N : ℕ) : (Finset.range n).powersetCard k → C := fun s => bad N s.1
    have : Finite ((Finset.range n).powersetCard k → C) := inferInstance
    -- Pigeonhole on `A` into the finite type `(Finset.range n).powersetCard k → C`.
    have h_ex : ∃ g : (Finset.range n).powersetCard k → C, (A ∩ restr ⁻¹' {g}).Infinite := by
      by_contra h_all
      push Not at h_all
      have h_fin_union : (⋃ g : (Finset.range n).powersetCard k → C, A ∩ restr ⁻¹' {g}).Finite :=
        Set.finite_iUnion h_all
      have hA_eq : A = ⋃ g : (Finset.range n).powersetCard k → C, A ∩ restr ⁻¹' {g} := by
        ext N
        simp only [mem_iUnion, mem_inter_iff, Set.mem_preimage]
        exact ⟨fun hN => ⟨restr N, hN, rfl⟩, fun ⟨_, hN, _⟩ => hN⟩
      exact hA (hA_eq ▸ h_fin_union)
    obtain ⟨g, hg⟩ := h_ex
    exact ⟨A ∩ restr ⁻¹' {g}, inter_subset_left, hg, g, fun N hN s => congrFun hN.2 s⟩
  let AState := { A : Set ℕ // A.Infinite }
  let nextA (n : ℕ) (st : AState) : AState :=
    ⟨Classical.choose (stepA n st.1 st.2),
      (Classical.choose_spec (stepA n st.1 st.2)).2.1⟩
  let Aseq : ℕ → AState := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ nextA
  have hAseq_sub : ∀ n, (Aseq (n + 1)).1 ⊆ (Aseq n).1 := by
    intro n
    exact (Classical.choose_spec (stepA n (Aseq n).1 (Aseq n).2)).1
  have hAseq_sub_le : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → (Aseq n₂).1 ⊆ (Aseq n₁).1 := by
    intro n₁ n₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact (hAseq_sub _).trans ih
  have hAseq_agree : ∀ n, ∀ N₁ ∈ (Aseq (n + 1)).1, ∀ N₂ ∈ (Aseq (n + 1)).1,
      ∀ s : Finset ℕ, s ⊆ Finset.range n → s.card = k → bad N₁ s = bad N₂ s := by
    intro n N₁ hN₁ N₂ hN₂ s hs hscard
    obtain ⟨g, hg⟩ := (Classical.choose_spec (stepA n (Aseq n).1 (Aseq n).2)).2.2
    have hs_mem : s ∈ (Finset.range n).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hs, hscard⟩
    rw [hg N₁ hN₁ ⟨s, hs_mem⟩, hg N₂ hN₂ ⟨s, hs_mem⟩]
  -- Define the limit coloring `c_inf : Finset ℕ → C` using `Aseq (s.sup (· + 1) + 1)`.
  let c_inf (s : Finset ℕ) : C :=
    bad ((Aseq (s.sup (· + 1) + 1)).2.nonempty.some) s
  -- On `Finset.range n`, `c_inf` agrees with `bad N` for any `N ∈ (Aseq (n + 1)).1`.
  have hc_inf_agree : ∀ n, ∀ N ∈ (Aseq (n + 1)).1,
      ∀ s : Finset ℕ, s ⊆ Finset.range n → s.card = k → c_inf s = bad N s := by
    intro n N hN s hs hscard
    let n₀ := s.sup (· + 1)
    have hn₀_le : n₀ ≤ n := by
      refine Finset.sup_le fun x hx => ?_
      exact Finset.mem_range.mp (hs hx)
    have hs_sub_n₀ : s ⊆ Finset.range n₀ := by
      intro x hx
      rw [Finset.mem_range]
      exact lt_of_lt_of_le (Nat.lt_succ_self x) (Finset.le_sup (f := (· + 1)) hx)
    have hN_in : N ∈ (Aseq (n₀ + 1)).1 := hAseq_sub_le (Nat.succ_le_succ hn₀_le) hN
    have hM_in : (Aseq (n₀ + 1)).2.nonempty.some ∈ (Aseq (n₀ + 1)).1 :=
      (Aseq (n₀ + 1)).2.nonempty.some_mem
    exact hAseq_agree n₀ _ hM_in N hN_in s hs_sub_n₀ hscard
  -- Apply infinite Ramsey to `c_inf` on `Set.univ`.
  obtain ⟨H_inf, _, hH_inf, col, hH_mono⟩ := infinite_ramsey k Set.univ Set.infinite_univ c_inf
  obtain ⟨a₀, ha₀⟩ := hH_inf.nonempty
  have hH_diff_inf : (H_inf \ {a₀}).Infinite := hH_inf.sdiff (Set.finite_singleton a₀)
  obtain ⟨H', hH'_sub, hH'_card⟩ := hH_diff_inf.exists_subset_card_eq (max m a₀)
  let H : Finset ℕ := insert a₀ H'
  have ha₀_not_mem : a₀ ∉ H' := fun h => (hH'_sub h).2 rfl
  have hH_sub_inf : (H : Set ℕ) ⊆ H_inf := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, H] at hx
    rcases hx with rfl | hx
    · exact ha₀
    · exact (hH'_sub hx).1
  have hH_ne : H.Nonempty := ⟨a₀, Finset.mem_insert_self a₀ H'⟩
  have hH_card_ge : max m a₀ ≤ H.card := by
    rw [Finset.card_insert_of_notMem ha₀_not_mem, hH'_card]
    omega
  have hm_le_H : m ≤ H.card := (le_max_left m a₀).trans hH_card_ge
  have hmin_le_H : H.min' hH_ne ≤ H.card :=
    (Finset.min'_le H a₀ (Finset.mem_insert_self a₀ H')).trans ((le_max_right m a₀).trans hH_card_ge)
  -- Embed `H` into `Finset.range N` for some `N ∈ (Aseq (n + 1)).1` with `n ≤ N`.
  let n : ℕ := H.sup (· + 1)
  have hH_sub_n : H ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self x) (Finset.le_sup (f := (· + 1)) hx))
  obtain ⟨N, hN_mem, hN_ge⟩ := (Aseq (n + 1)).2.exists_gt n
  have hH_sub_N : H ⊆ Finset.range N :=
    hH_sub_n.trans (Finset.range_mono (le_of_lt hN_ge))
  have hH_mono_badN : IsMonochromaticFinset k (bad N) H := by
    refine ⟨col, fun s hsH hscard => ?_⟩
    have hs_sub_n : s ⊆ Finset.range n := hsH.trans hH_sub_n
    rw [← hc_inf_agree n N hN_mem s hs_sub_n hscard]
    exact hH_mono s ((Finset.coe_subset.mpr hsH).trans hH_sub_inf) hscard
  exact hbad N H hH_ne hH_sub_N hm_le_H hmin_le_H hH_mono_badN

/-- Specialization of `paris_harrington` to `r`-colorings (`0 < r`). -/
theorem paris_harrington_nat (k r m : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ c : Finset ℕ → Fin r,
      ∃ (H : Finset ℕ) (hH : H.Nonempty),
        H ⊆ Finset.range N ∧ m ≤ H.card ∧ H.min' hH ≤ H.card ∧
          IsMonochromaticFinset k c H := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact paris_harrington k m

end ParisHarrington
