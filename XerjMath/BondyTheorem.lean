module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace BondyTheorem

/-- **Bondy's theorem** (subset version):
Given a nonempty finite set `S : Finset X` and a family `F : Finset (Finset X)` of subsets
of `S` with `F.card ≤ S.card`, there exists an element `x ∈ S` such that removing `x` from
each member of `F` preserves distinctness (`A ↦ A.erase x` is injective on `F`). -/
theorem bondy_finset {X : Type*} [DecidableEq X] (S : Finset X) (hS : S.Nonempty)
    (F : Finset (Finset X)) (hsub : ∀ A ∈ F, A ⊆ S) (hcard : F.card ≤ S.card) :
    ∃ x ∈ S, Set.InjOn (fun A : Finset X => A.erase x) (F : Set (Finset X)) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S F with
  | ind n ih =>
    by_cases hF1 : F.card ≤ 1
    · obtain ⟨y, hy⟩ := hS
      refine ⟨y, hy, fun A hA B hB _ => ?_⟩
      exact Finset.card_le_one.mp hF1 A hA B hB
    · have hF2 : 2 ≤ F.card := by omega
      have hS2 : 2 ≤ S.card := by omega
      obtain ⟨y, hy⟩ := hS
      by_cases hsep : Set.InjOn (fun A : Finset X => A.erase y) (F : Set (Finset X))
      · exact ⟨y, hy, hsep⟩
      · simp only [Set.InjOn, Finset.mem_coe, not_forall, exists_prop] at hsep
        obtain ⟨A₀, hA₀, B₀, hB₀, heq₀, hne₀⟩ := hsep
        let S' := S.erase y
        let F' := F.image (fun A => A.erase y)
        have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hy
        have hS'_ne : S'.Nonempty := by
          rw [← Finset.card_pos, hS'_card]
          omega
        have hsub' : ∀ A' ∈ F', A' ⊆ S' := by
          intro A' hA'
          rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
          exact Finset.erase_subset_erase y (hsub A hA)
        have hF'_eq : F' = (F.erase A₀).image (fun A => A.erase y) := by
          ext C
          simp only [F', Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨A, hA, rfl⟩
            by_cases hAA₀ : A = A₀
            · refine ⟨B₀, ⟨Ne.symm hne₀, hB₀⟩, ?_⟩
              rw [hAA₀, heq₀]
            · exact ⟨A, ⟨hAA₀, hA⟩, rfl⟩
          · rintro ⟨A, ⟨_, hA⟩, rfl⟩
            exact ⟨A, hA, rfl⟩
        have hcard' : F'.card ≤ S'.card := by
          calc F'.card
              = ((F.erase A₀).image (fun A => A.erase y)).card := by rw [hF'_eq]
            _ ≤ (F.erase A₀).card := Finset.card_image_le
            _ = F.card - 1 := Finset.card_erase_of_mem hA₀
            _ ≤ S.card - 1 := Nat.sub_le_sub_right hcard 1
            _ = S'.card := hS'_card.symm
        have hlt : S'.card < n := by omega
        obtain ⟨x, hxS', hx_inj⟩ := ih S'.card hlt S' hS'_ne F' hsub' hcard' rfl
        have hxy : x ≠ y := (Finset.mem_erase.mp hxS').1
        have hxS : x ∈ S := (Finset.mem_erase.mp hxS').2
        refine ⟨x, hxS, fun A hA B hB hAB => ?_⟩
        dsimp at hAB
        have hAy : A.erase y ∈ F' := Finset.mem_image_of_mem _ hA
        have hBy : B.erase y ∈ F' := Finset.mem_image_of_mem _ hB
        have herase : (A.erase y).erase x = (B.erase y).erase x := by
          ext w
          have hABw : w ∈ A.erase x ↔ w ∈ B.erase x := by rw [hAB]
          simp only [Finset.mem_erase] at hABw ⊢
          tauto
        have heq_y : A.erase y = B.erase y := hx_inj hAy hBy herase
        ext z
        by_cases hzy : z = y
        · subst hzy
          have hzx : z ≠ x := fun h => hxy h.symm
          rw [← Finset.mem_erase.trans (and_iff_right hzx), hAB,
            Finset.mem_erase.trans (and_iff_right hzx)]
        · rw [← Finset.mem_erase.trans (and_iff_right hzy), heq_y,
            Finset.mem_erase.trans (and_iff_right hzy)]

/-- **Bondy's theorem** (ground-type version):
Given a nonempty finite type `X` and a family `F : Finset (Finset X)` with
`F.card ≤ Fintype.card X`, there exists `x : X` such that `A ↦ A.erase x` is
injective on `F` (equivalently `(F.image (fun A => A.erase x)).card = F.card`). -/
theorem bondy_theorem {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (F : Finset (Finset X)) (hcard : F.card ≤ Fintype.card X) :
    ∃ x : X, Set.InjOn (fun A : Finset X => A.erase x) (F : Set (Finset X)) ∧
      (F.image (fun A => A.erase x)).card = F.card := by
  have hS : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
  have hsub : ∀ A ∈ F, A ⊆ (Finset.univ : Finset X) := fun A _ => Finset.subset_univ A
  have hcard' : F.card ≤ (Finset.univ : Finset X).card := by simpa using hcard
  obtain ⟨x, _, h_inj⟩ := bondy_finset Finset.univ hS F hsub hcard'
  exact ⟨x, h_inj, Finset.card_image_of_injOn h_inj⟩

end BondyTheorem
