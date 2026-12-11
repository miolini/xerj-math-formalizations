module

public import Mathlib.Basic.Finite.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Schur's theorem

This file proves Schur's theorem (`Q1786292` in the Xerj Math observatory / Mathlib 1000+ list):
for any finite coloring of the positive integers, there exists a monochromatic solution to
`x + y = z` within a finite initial segment `{1, ..., N}` depending only on the number of colors.

* `Combinatorics.schur_theorem_of_finite`: general version for any `[Finite α]` of colors.
* `Combinatorics.schur_theorem`: standard version for `r`-colorings `c : ℕ → Fin r`.
-/

namespace Schur

private lemma exists_monochromatic_triangle.{u} :
    ∀ n : ℕ, ∃ N : ℕ, 2 ≤ N ∧
      ∀ (α : Type u) [Fintype α], Fintype.card α = n →
        ∀ (S : Finset ℕ), N ≤ S.card → ∀ (f : ℕ → ℕ → α),
          ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, a < b ∧ b < d ∧ f a b = f b d ∧ f b d = f a d
  | 0 => by
    refine ⟨2, le_rfl, fun α _ hcard S hS f => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, _⟩ := hne
    exact (Fintype.card_eq_zero_iff.mp hcard).elim (f a a)
  | n + 1 => by
    classical
    obtain ⟨N, hN2, ih⟩ := exists_monochromatic_triangle n
    refine ⟨(n + 1) * N + 2, by omega, fun α _ hcard S hS f => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v : ℕ := S.min' hne
    have hv_mem : v ∈ S := Finset.min'_mem S hne
    let S' : Finset ℕ := S.erase v
    have hS'_card : (n + 1) * N < S'.card := by
      rw [Finset.card_erase_of_mem hv_mem]
      omega
    have hmaps : ∀ u ∈ S', f v u ∈ (Finset.univ : Finset α) := fun _ _ => Finset.mem_univ _
    have hmul : (Finset.univ : Finset α).card * N < S'.card := by
      simpa [Finset.card_univ, hcard] using hS'_card
    obtain ⟨k, _, hk_card⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hmul
    let T : Finset ℕ := S'.filter (fun u => f v u = k)
    have hT_card : N ≤ T.card := le_of_lt hk_card
    have hT_sub : T ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset v S)
    have hv_lt : ∀ u ∈ T, v < u := by
      intro u hu
      have hu' : u ∈ S' := (Finset.mem_filter.mp hu).1
      have hne_vu : u ≠ v := (Finset.mem_erase.mp hu').1
      have hle : v ≤ u := Finset.min'_le S u (Finset.mem_erase.mp hu').2
      exact lt_of_le_of_ne hle hne_vu.symm
    by_cases hmono : ∃ a ∈ T, ∃ b ∈ T, a < b ∧ f a b = k
    · obtain ⟨a, ha, b, hb, hab, hfab⟩ := hmono
      have hfa : f v a = k := (Finset.mem_filter.mp ha).2
      have hfb : f v b = k := (Finset.mem_filter.mp hb).2
      exact ⟨v, hv_mem, a, hT_sub ha, b, hT_sub hb, hv_lt a ha, hab,
        hfa.trans hfab.symm, hfab.trans hfb.symm⟩
    · push Not at hmono
      have hT_two : 1 < T.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hT_two
      have hne_k : ∃ c : α, c ≠ k := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨f x y, hmono x hx y hy hlt⟩
        · exact ⟨f y x, hmono y hy x hx hgt⟩
      obtain ⟨c₀, hc₀⟩ := hne_k
      let g : ℕ → ℕ → {c : α // c ≠ k} := fun a b =>
        if h : f a b ≠ k then ⟨f a b, h⟩ else ⟨c₀, hc₀⟩
      have hcard' : Fintype.card {c : α // c ≠ k} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      obtain ⟨a, ha, b, hb, d, hd, hab, hbd, h1, h2⟩ := ih {c : α // c ≠ k} hcard' T hT_card g
      have hfab : f a b ≠ k := hmono a ha b hb hab
      have hfbd : f b d ≠ k := hmono b hb d hd hbd
      have hfad : f a d ≠ k := hmono a ha d hd (lt_trans hab hbd)
      have h1' : f a b = f b d := by
        have := congrArg Subtype.val h1
        simpa [g, hfab, hfbd] using this
      have h2' : f b d = f a d := by
        have := congrArg Subtype.val h2
        simpa [g, hfbd, hfad] using this
      exact ⟨a, hT_sub ha, b, hT_sub hb, d, hT_sub hd, hab, hbd, h1', h2'⟩

end Schur

public section

namespace Combinatorics

/-- **Schur's theorem** (arbitrary finite color type): for any finite type `α` of colors, there
exists `N : ℕ` such that every coloring `c : ℕ → α` admits positive integers `x, y, z ≤ N` with
`x + y = z` and `c x = c y = c z`. -/
theorem schur_theorem_of_finite (α : Type*) [Finite α] :
    ∃ N : ℕ, ∀ c : ℕ → α, ∃ x y z : ℕ,
      1 ≤ x ∧ 1 ≤ y ∧ x + y = z ∧ z ≤ N ∧ c x = c y ∧ c y = c z := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨N, _, hN⟩ := Schur.exists_monochromatic_triangle (Fintype.card α)
  refine ⟨N, fun c => ?_⟩
  let S : Finset ℕ := Finset.range (N + 1)
  have hS : N ≤ S.card := by
    rw [Finset.card_range]
    omega
  obtain ⟨a, ha, b, hb, d, hd, hab, hbd, h1, h2⟩ :=
    hN α rfl S hS (fun u v => c (v - u))
  rw [Finset.mem_range] at ha hb hd
  refine ⟨b - a, d - b, d - a, by omega, by omega, by omega, by omega, h1, h2⟩

/-- **Schur's theorem**: for every `r : ℕ`, there exists `N : ℕ` such that every `r`-coloring
`c : ℕ → Fin r` admits positive integers `x, y, z ≤ N` with `x + y = z` and `c x = c y = c z`. -/
theorem schur_theorem (r : ℕ) :
    ∃ N : ℕ, ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
      1 ≤ x ∧ 1 ≤ y ∧ x + y = z ∧ z ≤ N ∧ c x = c y ∧ c y = c z :=
  schur_theorem_of_finite (Fin r)

end Combinatorics

end
