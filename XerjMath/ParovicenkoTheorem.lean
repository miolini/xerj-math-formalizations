/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Parovicenko's theorem

This file formalizes Parovicenko's theorem (`Q7139570`): under the continuum hypothesis, any two
Parovicenko Boolean algebras are isomorphic, and `𝒫(ℕ)/fin` is a Parovicenko Boolean algebra (so
the Stone space `βℕ \ ℕ` is determined up to homeomorphism by its algebra of clopen sets).

A *Parovicenko Boolean algebra* is a Boolean algebra `α` of cardinality `𝔠` which is atomless,
has the countable separation property (if `S`, `T` are countable and `s ≤ t` for all `s ∈ S`,
`t ∈ T`, then some `c` lies between them; equivalently the Stone space is an `F`-space) and is
`σ`-closed (every decreasing sequence of nonzero elements has a nonzero lower bound; equivalently
every nonempty `G_δ` of the Stone space has nonempty interior).

## Main results

* `ParovicenkoTheorem.IsParovicenko`: the algebraic Parovicenko conditions.
* `ParovicenkoTheorem.AlmostSets`: the Boolean algebra `𝒫(ℕ)/fin`, realised as germs of
  predicates along `Filter.cofinite`.
* `ParovicenkoTheorem.isParovicenko_almostSets`: `𝒫(ℕ)/fin` is Parovicenko.
* `ParovicenkoTheorem.exists_embedding_of_countable`: every countable Boolean algebra embeds in
  every Parovicenko algebra (indeed in any algebra with the three order-theoretic properties).
* `ParovicenkoTheorem.parovicenko_theorem`: under `ℵ₁ = 𝔠`, two Parovicenko algebras are
  isomorphic.
-/

namespace ParovicenkoTheorem

universe u

@[expose] public section

variable {α : Type*} [BooleanAlgebra α]

/-- The three order-theoretic Parovicenko conditions on a Boolean algebra: atomless, countable
separation, and `σ`-closedness. -/
structure ParoProps (α : Type*) [BooleanAlgebra α] : Prop where
  atomless : ∀ a : α, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a
  separation : ∀ S T : Set α, S.Countable → T.Countable → (∀ s ∈ S, ∀ t ∈ T, s ≤ t) →
    ∃ c, (∀ s ∈ S, s ≤ c) ∧ ∀ t ∈ T, c ≤ t
  sigma_closed : ∀ u : ℕ → α, (∀ n, u (n + 1) ≤ u n) → (∀ n, u n ≠ ⊥) →
    ∃ z, z ≠ ⊥ ∧ ∀ n, z ≤ u n

/-- A Parovicenko Boolean algebra: nontrivial, of cardinality `𝔠`, atomless, with the countable
separation property, and `σ`-closed. -/
structure IsParovicenko (α : Type*) [BooleanAlgebra α] : Prop where
  toParoProps : ParoProps α
  nontrivial : Nontrivial α
  card_eq : Cardinal.mk α = Cardinal.continuum

namespace ParoProps

variable (h : ParoProps α)
include h

/-- A nonzero element has a nonzero part which does not swallow any of countably many given
nonzero elements. -/
theorem exists_subpart (w : α) (hw : w ≠ ⊥) (r : ℕ → α) (hr : ∀ l, r l ≠ ⊥) :
    ∃ d, d ≠ ⊥ ∧ d ≤ w ∧ ∀ l, r l ⊓ dᶜ ≠ ⊥ := by
  have step : ∀ (e r' : α), e ≠ ⊥ → r' ≠ ⊥ → ∃ e', e' ≠ ⊥ ∧ e' ≤ e ∧ r' ⊓ e'ᶜ ≠ ⊥ := by
    intro e r' he hr'
    by_cases hd : e ⊓ r' = ⊥
    · refine ⟨e, he, le_rfl, ?_⟩
      have : r' ≤ eᶜ := by
        rw [le_compl_iff_disjoint_right, disjoint_iff, inf_comm]; exact hd
      rwa [inf_eq_left.mpr this]
    · obtain ⟨x, hx0, hxt⟩ := h.atomless (e ⊓ r') hd
      refine ⟨x, hx0.ne', hxt.le.trans inf_le_left, fun hcon => ?_⟩
      have : r' ≤ x := by
        rw [← sdiff_eq, sdiff_eq_bot_iff] at hcon
        exact hcon
      exact hxt.not_ge ((inf_le_right).trans this)
  choose! F hF using step
  let e : ℕ → {x : α // x ≠ ⊥} := fun n =>
    Nat.rec ⟨w, hw⟩ (fun k ek => ⟨F ek.1 (r k), (hF ek.1 (r k) ek.2 (hr k)).1⟩) n
  have he_succ : ∀ n, (e (n + 1)).1 = F (e n).1 (r n) := fun n => rfl
  have he_dec : ∀ n, (e (n + 1)).1 ≤ (e n).1 := fun n => by
    rw [he_succ]; exact (hF _ _ (e n).2 (hr n)).2.1
  obtain ⟨z, hz0, hz⟩ := h.sigma_closed (fun n => (e n).1) he_dec (fun n => (e n).2)
  refine ⟨z, hz0, hz 0, fun l => ?_⟩
  intro hcon
  have h1 : r l ⊓ (e (l + 1)).1ᶜ ≠ ⊥ := by
    rw [he_succ]; exact (hF _ _ (e l).2 (hr l)).2.2
  apply h1
  have : r l ⊓ (e (l + 1)).1ᶜ ≤ r l ⊓ zᶜ := inf_le_inf_left _ (compl_le_compl (hz (l + 1)))
  exact le_bot_iff.mp (this.trans hcon.le)

/-- Disjoint refinement: nonzero elements `z k` contain pairwise disjoint nonzero parts. -/
theorem exists_disjoint_refinement (z : ℕ → α) (hz : ∀ k, z k ≠ ⊥) :
    ∃ d : ℕ → α, (∀ k, d k ≠ ⊥ ∧ d k ≤ z k) ∧ ∀ k l, k ≠ l → d k ⊓ d l = ⊥ := by
  let Inv : ℕ → α → Prop := fun k D => ∀ l, k ≤ l → z l ⊓ Dᶜ ≠ ⊥
  have step : ∀ (k : ℕ) (D : {D : α // Inv k D}), ∃ D' : {D : α // Inv (k + 1) D}, ∃ d : α,
      d ≠ ⊥ ∧ d ≤ z k ∧ D'.1 = D.1 ⊔ d ∧ d ⊓ D.1 = ⊥ := by
    intro k D
    have hk : z k ⊓ D.1ᶜ ≠ ⊥ := D.2 k le_rfl
    obtain ⟨d, hd0, hdw, hdr⟩ := h.exists_subpart (z k ⊓ D.1ᶜ) hk
      (fun l => z (k + 1 + l) ⊓ D.1ᶜ) (fun l => D.2 _ (by omega))
    refine ⟨⟨D.1 ⊔ d, ?_⟩, d, hd0, hdw.trans inf_le_left, rfl, ?_⟩
    · intro l hl
      have := hdr (l - (k + 1))
      have e : k + 1 + (l - (k + 1)) = l := by omega
      rw [e] at this
      rw [compl_sup]
      intro hc
      apply this
      rw [← hc]
      ac_rfl
    · have : d ≤ D.1ᶜ := hdw.trans inf_le_right
      rw [inf_comm]
      exact disjoint_iff.mp (le_compl_iff_disjoint_left.mp this)
  choose F dd hdd using step
  let st : ∀ k, {D : α // Inv k D} := fun k =>
    Nat.rec (motive := fun k => {D : α // Inv k D})
      ⟨⊥, fun l _ => by simpa using hz l⟩ (fun k D => F k D) k
  have hst : ∀ k, (st (k + 1)).1 = (st k).1 ⊔ dd k (st k) := fun k => (hdd k (st k)).2.2.1
  refine ⟨fun k => dd k (st k), fun k => ⟨(hdd k (st k)).1, (hdd k (st k)).2.1⟩, ?_⟩
  have hmono : ∀ k l, k ≤ l → (st k).1 ≤ (st l).1 := by
    intro k l hkl
    induction hkl with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (by rw [hst]; exact le_sup_left)
  have hle : ∀ k l, k < l → dd k (st k) ≤ (st l).1 := by
    intro k l hkl
    exact (le_sup_right.trans_eq (hst k).symm).trans (hmono _ _ (Nat.succ_le_of_lt hkl))
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h1 | h1
  · have h2 : dd k (st k) ≤ (st l).1 := hle k l h1
    have h3 := (hdd l (st l)).2.2.2
    refine le_bot_iff.mp ?_
    calc dd k (st k) ⊓ dd l (st l) ≤ (st l).1 ⊓ dd l (st l) := inf_le_inf_right _ h2
      _ = ⊥ := by rw [inf_comm]; exact h3
  · have h2 : dd l (st l) ≤ (st k).1 := hle l k h1
    have h3 := (hdd k (st k)).2.2.2
    rw [inf_comm]
    refine le_bot_iff.mp ?_
    calc dd l (st l) ⊓ dd k (st k) ≤ (st k).1 ⊓ dd k (st k) := inf_le_inf_right _ h2
      _ = ⊥ := by rw [inf_comm]; exact h3

/-- Realising a *free* cut: given countable ideals `I`, `J` (closed under finite joins, mutually
disjoint) and countably many elements `f` not covered by `i ⊔ j` for any `i ∈ I`, `j ∈ J`, there is
an element `y` above `I`, disjoint from `J`, and splitting every `f`. -/
theorem exists_free_cut (I J F : Set α) (hI : I.Countable) (hJ : J.Countable) (hF : F.Countable)
    (hI0 : ⊥ ∈ I) (hJ0 : ⊥ ∈ J)
    (hIsup : ∀ i ∈ I, ∀ i' ∈ I, i ⊔ i' ∈ I) (hJsup : ∀ j ∈ J, ∀ j' ∈ J, j ⊔ j' ∈ J)
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i ⊓ j = ⊥)
    (hfree : ∀ f ∈ F, ∀ i ∈ I, ∀ j ∈ J, f ⊓ iᶜ ⊓ jᶜ ≠ ⊥) :
    ∃ y, (∀ i ∈ I, i ≤ y) ∧ (∀ j ∈ J, y ⊓ j = ⊥) ∧ ∀ f ∈ F, f ⊓ y ≠ ⊥ ∧ f ⊓ yᶜ ≠ ⊥ := by
  have hle_compl : ∀ a b : α, a ⊓ b = ⊥ → a ≤ bᶜ := fun a b hab => by
    rw [le_compl_iff_disjoint_right]; exact disjoint_iff.mpr hab
  by_cases hFne : F.Nonempty
  · obtain ⟨ι, hι⟩ := hI.exists_eq_range ⟨⊥, hI0⟩
    obtain ⟨κ, hκ⟩ := hJ.exists_eq_range ⟨⊥, hJ0⟩
    obtain ⟨g, hg⟩ := hF.exists_eq_range hFne
    let Is : ℕ → α := fun n => (Finset.range (n + 1)).sup ι
    let Js : ℕ → α := fun n => (Finset.range (n + 1)).sup κ
    have hIs : ∀ n, Is n ∈ I := fun n =>
      Finset.sup_induction (p := (· ∈ I)) hI0 hIsup (fun b _ => hι ▸ ⟨b, rfl⟩)
    have hJs : ∀ n, Js n ∈ J := fun n =>
      Finset.sup_induction (p := (· ∈ J)) hJ0 hJsup (fun b _ => hκ ▸ ⟨b, rfl⟩)
    have hIsmono : ∀ n, Is n ≤ Is (n + 1) := fun n =>
      Finset.sup_mono (Finset.range_subset_range.mpr (Nat.le_succ _))
    have hJsmono : ∀ n, Js n ≤ Js (n + 1) := fun n =>
      Finset.sup_mono (Finset.range_subset_range.mpr (Nat.le_succ _))
    have hIsge : ∀ m, ι m ≤ Is m := fun m =>
      Finset.le_sup (f := ι) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hJsge : ∀ m, κ m ≤ Js m := fun m =>
      Finset.le_sup (f := κ) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hgF : ∀ k, g k ∈ F := fun k => hg ▸ ⟨k, rfl⟩
    have hz : ∀ k, ∃ z, z ≠ ⊥ ∧ ∀ n, z ≤ g k ⊓ (Is n)ᶜ ⊓ (Js n)ᶜ := by
      intro k
      refine h.sigma_closed (fun n => g k ⊓ (Is n)ᶜ ⊓ (Js n)ᶜ) (fun n => ?_)
        (fun n => hfree _ (hgF k) _ (hIs n) _ (hJs n))
      exact inf_le_inf (inf_le_inf_left _ (compl_le_compl (hIsmono n)))
        (compl_le_compl (hJsmono n))
    choose z hz0 hz using hz
    have hzg : ∀ k, z k ≤ g k := fun k => (hz k 0).trans (inf_le_left.trans inf_le_left)
    have hzI : ∀ k, ∀ i ∈ I, z k ⊓ i = ⊥ := by
      intro k i hi
      rw [hι] at hi
      obtain ⟨m, rfl⟩ := hi
      have h1 : z k ≤ (Is m)ᶜ := (hz k m).trans (inf_le_left.trans inf_le_right)
      refine le_bot_iff.mp ((inf_le_inf h1 (hIsge m)).trans ?_)
      rw [inf_comm, inf_compl_self]
    have hzJ : ∀ k, ∀ j ∈ J, z k ⊓ j = ⊥ := by
      intro k j hj
      rw [hκ] at hj
      obtain ⟨m, rfl⟩ := hj
      have h1 : z k ≤ (Js m)ᶜ := (hz k m).trans inf_le_right
      refine le_bot_iff.mp ((inf_le_inf h1 (hJsge m)).trans ?_)
      rw [inf_comm, inf_compl_self]
    obtain ⟨d, hd, hdd⟩ := h.exists_disjoint_refinement z hz0
    choose p hp using fun k => h.atomless (d k) (hd k).1
    let q : ℕ → α := fun k => d k ⊓ (p k)ᶜ
    have hq0 : ∀ k, q k ≠ ⊥ := by
      intro k hk
      have : d k ≤ p k := by
        have hk' : d k ⊓ (p k)ᶜ = ⊥ := hk
        rw [← sdiff_eq, sdiff_eq_bot_iff] at hk'
        exact hk'
      exact (hp k).2.not_ge this
    have hdz : ∀ k, d k ≤ z k := fun k => (hd k).2
    have hpd : ∀ k, p k ≤ d k := fun k => (hp k).2.le
    have hqd : ∀ k, q k ≤ d k := fun k => inf_le_left
    obtain ⟨c, hc1, hc2⟩ := h.separation (I ∪ Set.range p) ((fun j => jᶜ) '' J ∪ Set.range
        (fun k => (q k)ᶜ)) (hI.union (Set.countable_range _))
        ((hJ.image _).union (Set.countable_range _)) (by
      rintro s (hs | ⟨k, rfl⟩) t (⟨j, hj, rfl⟩ | ⟨l, rfl⟩)
      · exact hle_compl _ _ (hIJ s hs j hj)
      · refine hle_compl _ _ ?_
        refine le_bot_iff.mp ?_
        calc s ⊓ q l ≤ s ⊓ z l := inf_le_inf_left _ ((hqd l).trans (hdz l))
          _ = ⊥ := by rw [inf_comm]; exact hzI l s hs
      · refine hle_compl _ _ ?_
        refine le_bot_iff.mp ?_
        calc p k ⊓ j ≤ z k ⊓ j := inf_le_inf_right _ ((hpd k).trans (hdz k))
          _ = ⊥ := hzJ k j hj
      · refine hle_compl _ _ ?_
        by_cases hkl : k = l
        · subst hkl
          refine le_bot_iff.mp ?_
          calc p k ⊓ q k = (p k ⊓ d k) ⊓ (p k)ᶜ := (inf_assoc _ _ _).symm
            _ ≤ p k ⊓ (p k)ᶜ := inf_le_inf_right _ inf_le_left
            _ = ⊥ := inf_compl_self _
        · refine le_bot_iff.mp ?_
          calc p k ⊓ q l ≤ d k ⊓ d l := inf_le_inf (hpd k) (hqd l)
            _ = ⊥ := hdd k l hkl)
    refine ⟨c, fun i hi => hc1 i (Or.inl hi), fun j hj => ?_, ?_⟩
    · have := hc2 jᶜ (Or.inl ⟨j, hj, rfl⟩)
      exact (le_bot_iff.mp (by
        calc c ⊓ j ≤ jᶜ ⊓ j := inf_le_inf_right _ this
          _ = ⊥ := by rw [inf_comm, inf_compl_self]))
    · intro f hf
      rw [hg] at hf
      obtain ⟨k, rfl⟩ := hf
      refine ⟨fun hcon => (hp k).1.ne' ?_, fun hcon => hq0 k ?_⟩
      · have h1 : p k ≤ g k ⊓ c := le_inf ((hpd k).trans ((hdz k).trans (hzg k)))
          (hc1 _ (Or.inr ⟨k, rfl⟩))
        exact le_bot_iff.mp (h1.trans hcon.le)
      · have h2 : c ≤ (q k)ᶜ := hc2 _ (Or.inr ⟨k, rfl⟩)
        have h3 : q k ≤ cᶜ := by simpa using compl_le_compl h2
        have h1 : q k ≤ g k ⊓ cᶜ := le_inf ((hqd k).trans ((hdz k).trans (hzg k))) h3
        exact le_bot_iff.mp (h1.trans hcon.le)
  · have hF0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
    obtain ⟨c, hc1, hc2⟩ := h.separation I ((fun j => jᶜ) '' J) hI (hJ.image _) (by
      rintro s hs t ⟨j, hj, rfl⟩
      exact hle_compl _ _ (hIJ s hs j hj))
    refine ⟨c, hc1, fun j hj => ?_, by simp [hF0]⟩
    have := hc2 jᶜ ⟨j, hj, rfl⟩
    refine le_bot_iff.mp ?_
    calc c ⊓ j ≤ jᶜ ⊓ j := inf_le_inf_right _ this
      _ = ⊥ := by rw [inf_comm, inf_compl_self]

end ParoProps

/-! ### Normal forms over a pivot element -/

/-- The element `(a ⊓ x) ⊔ (b ⊓ xᶜ)`: the general member of the algebra generated by an algebra
`C` and `x`, where `a, b ∈ C`. -/
def nf (x a b : α) : α := (a ⊓ x) ⊔ (b ⊓ xᶜ)

theorem eq_of_inf_eq (x u v : α) (h1 : u ⊓ x = v ⊓ x) (h2 : u ⊓ xᶜ = v ⊓ xᶜ) : u = v := by
  calc u = u ⊓ (x ⊔ xᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    _ = (u ⊓ x) ⊔ (u ⊓ xᶜ) := inf_sup_left _ _ _
    _ = (v ⊓ x) ⊔ (v ⊓ xᶜ) := by rw [h1, h2]
    _ = v ⊓ (x ⊔ xᶜ) := (inf_sup_left _ _ _).symm
    _ = v := by rw [sup_compl_eq_top, inf_top_eq]

theorem nf_inf_left (x a b : α) : nf x a b ⊓ x = a ⊓ x := by
  have h1 : (a ⊓ x) ⊓ x = a ⊓ x := by rw [inf_assoc, inf_idem]
  have h2 : (b ⊓ xᶜ) ⊓ x = ⊥ := by rw [inf_assoc, inf_comm xᶜ x, inf_compl_self, inf_bot_eq]
  unfold nf
  rw [inf_sup_right, h1, h2, sup_bot_eq]

theorem nf_inf_compl (x a b : α) : nf x a b ⊓ xᶜ = b ⊓ xᶜ := by
  have h1 : (b ⊓ xᶜ) ⊓ xᶜ = b ⊓ xᶜ := by rw [inf_assoc, inf_idem]
  have h2 : (a ⊓ x) ⊓ xᶜ = ⊥ := by rw [inf_assoc, inf_compl_self, inf_bot_eq]
  unfold nf
  rw [inf_sup_right, h1, h2, bot_sup_eq]

theorem nf_inf (x a b a' b' : α) : nf x a b ⊓ nf x a' b' = nf x (a ⊓ a') (b ⊓ b') := by
  apply eq_of_inf_eq x
  · rw [inf_inf_distrib_right, nf_inf_left, nf_inf_left, nf_inf_left]
    exact (inf_inf_distrib_right _ _ _).symm
  · rw [inf_inf_distrib_right, nf_inf_compl, nf_inf_compl, nf_inf_compl]
    exact (inf_inf_distrib_right _ _ _).symm

theorem nf_sup (x a b a' b' : α) : nf x a b ⊔ nf x a' b' = nf x (a ⊔ a') (b ⊔ b') := by
  apply eq_of_inf_eq x
  · rw [inf_sup_right, nf_inf_left, nf_inf_left, nf_inf_left, inf_sup_right]
  · rw [inf_sup_right, nf_inf_compl, nf_inf_compl, nf_inf_compl, inf_sup_right]

theorem nf_bot (x : α) : nf x ⊥ ⊥ = ⊥ := by simp [nf]

theorem nf_top (x : α) : nf x ⊤ ⊤ = ⊤ := by simp [nf]

theorem nf_compl (x a b : α) : (nf x a b)ᶜ = nf x aᶜ bᶜ := by
  symm
  rw [eq_compl_iff_isCompl, isCompl_iff, disjoint_iff, codisjoint_iff, nf_inf, nf_sup,
    compl_inf_self, compl_inf_self, compl_sup_eq_top, compl_sup_eq_top, nf_bot, nf_top]
  exact ⟨rfl, rfl⟩

theorem nf_self (x a : α) : nf x a a = a := by
  rw [nf, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

theorem inf_le_inf_iff_aux (x u v : α) : u ⊓ x ≤ v ⊓ x ↔ u ⊓ vᶜ ⊓ x = ⊥ := by
  rw [le_inf_iff, and_iff_left inf_le_right, ← sdiff_eq_bot_iff, sdiff_eq, inf_right_comm]

theorem le_iff_inf_compl (u v : α) : u ≤ v ↔ u ⊓ vᶜ = ⊥ := by
  rw [← sdiff_eq_bot_iff, sdiff_eq]

theorem nf_eq_iff (x a b a' b' : α) :
    nf x a b = nf x a' b' ↔ a ⊓ x = a' ⊓ x ∧ b ⊓ xᶜ = b' ⊓ xᶜ := by
  constructor
  · intro h
    exact ⟨by rw [← nf_inf_left x a b, h, nf_inf_left], by rw [← nf_inf_compl x a b, h,
      nf_inf_compl]⟩
  · rintro ⟨h1, h2⟩
    unfold nf
    rw [h1, h2]

/-! ### Partial isomorphisms and their extension -/

section PartialIso

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- A partial isomorphism between Boolean algebras, presented as the graph of an isomorphism
between a subalgebra of `A` and a subalgebra of `B`. -/
structure IsPIso (R : Set (A × B)) : Prop where
  inj : ∀ {a b a' b'}, (a, b) ∈ R → (a', b') ∈ R → (a = a' ↔ b = b')
  bot : ((⊥ : A), (⊥ : B)) ∈ R
  inf : ∀ {a b a' b'}, (a, b) ∈ R → (a', b') ∈ R → (a ⊓ a', b ⊓ b') ∈ R
  sup : ∀ {a b a' b'}, (a, b) ∈ R → (a', b') ∈ R → (a ⊔ a', b ⊔ b') ∈ R
  compl : ∀ {a b}, (a, b) ∈ R → (aᶜ, bᶜ) ∈ R

namespace IsPIso

variable {R : Set (A × B)} (hR : IsPIso R)
include hR

theorem bot_iff {a b} (h : (a, b) ∈ R) : a = ⊥ ↔ b = ⊥ := hR.inj h hR.bot

theorem le_iff {a b a' b'} (h : (a, b) ∈ R) (h' : (a', b') ∈ R) : a ≤ a' ↔ b ≤ b' := by
  rw [← inf_eq_left, ← inf_eq_left]
  exact hR.inj (hR.inf h h') h

theorem top : ((⊤ : A), (⊤ : B)) ∈ R := by simpa using hR.compl hR.bot

/-- The swapped partial isomorphism. -/
theorem swap : IsPIso (Prod.swap '' R) := by
  have mem : ∀ {b : B} {a : A}, (b, a) ∈ Prod.swap '' R ↔ (a, b) ∈ R := by
    intro b a
    constructor
    · rintro ⟨⟨a', b'⟩, h, he⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h
    · intro h
      exact ⟨(a, b), h, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b a b' a' h h'
    rw [mem] at h h'
    exact (hR.inj h h').symm
  · rw [mem]; exact hR.bot
  · intro b a b' a' h h'
    rw [mem] at h h' ⊢
    exact hR.inf h h'
  · intro b a b' a' h h'
    rw [mem] at h h' ⊢
    exact hR.sup h h'
  · intro b a h
    rw [mem] at h ⊢
    exact hR.compl h

end IsPIso

/-- A directed union of partial isomorphisms is a partial isomorphism. -/
theorem IsPIso.sUnion_of_directed {𝓡 : Set (Set (A × B))} (hne : 𝓡.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) 𝓡) (h : ∀ R ∈ 𝓡, IsPIso R) : IsPIso (⋃₀ 𝓡) := by
  have two : ∀ {p q : A × B}, p ∈ ⋃₀ 𝓡 → q ∈ ⋃₀ 𝓡 → ∃ R ∈ 𝓡, p ∈ R ∧ q ∈ R := by
    rintro p q ⟨R1, h1, hp⟩ ⟨R2, h2, hq⟩
    obtain ⟨R3, h3, h13, h23⟩ := hdir R1 h1 R2 h2
    exact ⟨R3, h3, h13 hp, h23 hq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b a' b' hp hq
    obtain ⟨R, hR, hp', hq'⟩ := two hp hq
    exact (h R hR).inj hp' hq'
  · obtain ⟨R, hR⟩ := hne
    exact ⟨R, hR, (h R hR).bot⟩
  · intro a b a' b' hp hq
    obtain ⟨R, hR, hp', hq'⟩ := two hp hq
    exact ⟨R, hR, (h R hR).inf hp' hq'⟩
  · intro a b a' b' hp hq
    obtain ⟨R, hR, hp', hq'⟩ := two hp hq
    exact ⟨R, hR, (h R hR).sup hp' hq'⟩
  · rintro a b ⟨R, hR, hp⟩
    exact ⟨R, hR, (h R hR).compl hp⟩

/-- `y` has over `R` the same "emptiness pattern" against the domain of `R` as `x`. -/
def IsCut (R : Set (A × B)) (x : A) (y : B) : Prop :=
  ∀ {a b}, (a, b) ∈ R → (a ⊓ x = ⊥ ↔ b ⊓ y = ⊥)

theorem IsPIso.inf_eq_iff {R : Set (A × B)} (hR : IsPIso R) {x : A} {y : B} (hc : IsCut R x y)
    {a b a' b'} (h : (a, b) ∈ R) (h' : (a', b') ∈ R) :
    a ⊓ x = a' ⊓ x ↔ b ⊓ y = b' ⊓ y := by
  have key : ∀ {a b a' b'}, (a, b) ∈ R → (a', b') ∈ R →
      (a ⊓ x ≤ a' ⊓ x ↔ b ⊓ y ≤ b' ⊓ y) := by
    intro a b a' b' h h'
    rw [inf_le_inf_iff_aux, inf_le_inf_iff_aux]
    exact hc (hR.inf h (hR.compl h'))
  rw [le_antisymm_iff, le_antisymm_iff, key h h', key h' h]

/-- Extending a partial isomorphism along a compatible pair `(x, y)`. -/
theorem IsPIso.extend_of_cut {R : Set (A × B)} (hR : IsPIso R) {x : A} {y : B}
    (h1 : IsCut R x y) (h2 : IsCut R xᶜ yᶜ) :
    ∃ R' : Set (A × B), R ⊆ R' ∧ IsPIso R' ∧ (x, y) ∈ R' ∧
      (R.Countable → R'.Countable) := by
  let R' : Set (A × B) := {p | ∃ a1 b1 a2 b2, (a1, b1) ∈ R ∧ (a2, b2) ∈ R ∧
    p = (nf x a1 a2, nf y b1 b2)}
  refine ⟨R', ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    exact ⟨a, b, a, b, h, h, by rw [nf_self, nf_self]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ ⟨a1, b1, a2, b2, h1', h2', hp⟩ ⟨a1', b1', a2', b2', h1'', h2'', hq⟩
      simp only [Prod.mk.injEq] at hp hq
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨rfl, rfl⟩ := hq
      rw [nf_eq_iff, nf_eq_iff, hR.inf_eq_iff h1 h1' h1'', hR.inf_eq_iff h2 h2' h2'']
    · exact ⟨⊥, ⊥, ⊥, ⊥, hR.bot, hR.bot, by rw [nf_bot, nf_bot]⟩
    · rintro _ _ _ _ ⟨a1, b1, a2, b2, h1', h2', hp⟩ ⟨a1', b1', a2', b2', h1'', h2'', hq⟩
      simp only [Prod.mk.injEq] at hp hq
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨_, _, _, _, hR.inf h1' h1'', hR.inf h2' h2'', by rw [nf_inf, nf_inf]⟩
    · rintro _ _ _ _ ⟨a1, b1, a2, b2, h1', h2', hp⟩ ⟨a1', b1', a2', b2', h1'', h2'', hq⟩
      simp only [Prod.mk.injEq] at hp hq
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨_, _, _, _, hR.sup h1' h1'', hR.sup h2' h2'', by rw [nf_sup, nf_sup]⟩
    · rintro _ _ ⟨a1, b1, a2, b2, h1', h2', hp⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨_, _, _, _, hR.compl h1', hR.compl h2', by rw [nf_compl, nf_compl]⟩
  · exact ⟨⊤, ⊤, ⊥, ⊥, hR.top, hR.bot, by simp [nf]⟩
  · intro hc
    refine ((hc.prod hc).image
      (fun q : (A × B) × (A × B) => (nf x q.1.1 q.2.1, nf y q.1.2 q.2.2))).mono ?_
    rintro p ⟨a1, b1, a2, b2, h1', h2', rfl⟩
    exact ⟨((a1, b1), (a2, b2)), ⟨h1', h2'⟩, rfl⟩

/-- Existence of a compatible `y` in a target algebra with the Parovicenko properties. -/
theorem IsPIso.exists_cut {R : Set (A × B)} (hR : IsPIso R) (hc : R.Countable)
    (hB : ParoProps B) (x : A) : ∃ y : B, IsCut R x y ∧ IsCut R xᶜ yᶜ := by
  classical
  let Free : A → Prop := fun a => ∀ a1 b1 a2 b2, (a1, b1) ∈ R → a1 ≤ x → (a2, b2) ∈ R →
    a2 ⊓ x = ⊥ → a ⊓ a1ᶜ ⊓ a2ᶜ ≠ ⊥
  let I : Set B := {b | ∃ a, (a, b) ∈ R ∧ a ≤ x}
  let J : Set B := {b | ∃ a, (a, b) ∈ R ∧ a ⊓ x = ⊥}
  let F : Set B := {b | ∃ a, (a, b) ∈ R ∧ Free a}
  have hcnt : ∀ S : Set B, (∀ b ∈ S, ∃ a, (a, b) ∈ R) → S.Countable := fun S hS =>
    (hc.image Prod.snd).mono (fun b hb => by
      obtain ⟨a, ha⟩ := hS b hb
      exact ⟨(a, b), ha, rfl⟩)
  have hI : I.Countable := hcnt _ (fun b ⟨a, h, _⟩ => ⟨a, h⟩)
  have hJ : J.Countable := hcnt _ (fun b ⟨a, h, _⟩ => ⟨a, h⟩)
  have hF : F.Countable := hcnt _ (fun b ⟨a, h, _⟩ => ⟨a, h⟩)
  have hI0 : (⊥ : B) ∈ I := ⟨⊥, hR.bot, bot_le⟩
  have hJ0 : (⊥ : B) ∈ J := ⟨⊥, hR.bot, bot_inf_eq _⟩
  have hIsup : ∀ i ∈ I, ∀ i' ∈ I, i ⊔ i' ∈ I := by
    rintro b1 ⟨a1, h1, h1x⟩ b2 ⟨a2, h2, h2x⟩
    exact ⟨a1 ⊔ a2, hR.sup h1 h2, sup_le h1x h2x⟩
  have hJsup : ∀ j ∈ J, ∀ j' ∈ J, j ⊔ j' ∈ J := by
    rintro b1 ⟨a1, h1, h1x⟩ b2 ⟨a2, h2, h2x⟩
    exact ⟨a1 ⊔ a2, hR.sup h1 h2, by rw [inf_sup_right, h1x, h2x, sup_bot_eq]⟩
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i ⊓ j = ⊥ := by
    rintro i ⟨a1, h1, h1x⟩ j ⟨a2, h2, h2x⟩
    have : a1 ⊓ a2 = ⊥ := by
      refine le_bot_iff.mp ?_
      calc a1 ⊓ a2 ≤ x ⊓ a2 := inf_le_inf_right _ h1x
        _ = ⊥ := by rw [inf_comm]; exact h2x
    exact (hR.bot_iff (hR.inf h1 h2)).mp this
  have hfree : ∀ f ∈ F, ∀ i ∈ I, ∀ j ∈ J, f ⊓ iᶜ ⊓ jᶜ ≠ ⊥ := by
    rintro f ⟨a, ha, hfr⟩ i ⟨a1, h1, h1x⟩ j ⟨a2, h2, h2x⟩ h0
    have hmem : (a ⊓ a1ᶜ ⊓ a2ᶜ, f ⊓ iᶜ ⊓ jᶜ) ∈ R :=
      hR.inf (hR.inf ha (hR.compl h1)) (hR.compl h2)
    exact hfr a1 i a2 j h1 h1x h2 h2x ((hR.bot_iff hmem).mpr h0)
  obtain ⟨y, hyI, hyJ, hyF⟩ := hB.exists_free_cut I J F hI hJ hF hI0 hJ0 hIsup hJsup hIJ hfree
  have decomp : ∀ {a : A}, ¬ Free a → ∃ a1 b1 a2 b2, (a1, b1) ∈ R ∧ a1 ≤ x ∧ (a2, b2) ∈ R ∧
      a2 ⊓ x = ⊥ ∧ a ≤ a1 ⊔ a2 := by
    intro a hfr
    unfold Free at hfr
    push Not at hfr
    obtain ⟨a1, b1, a2, b2, h1, h1x, h2, h2x, hcov⟩ := hfr
    refine ⟨a1, b1, a2, b2, h1, h1x, h2, h2x, ?_⟩
    rw [le_iff_inf_compl, compl_sup, ← inf_assoc]
    exact hcov
  have hyI' : ∀ a b, (a, b) ∈ R → a ≤ x → b ≤ y := fun a b hab hax => hyI b ⟨a, hab, hax⟩
  have hyJ' : ∀ a b, (a, b) ∈ R → a ⊓ x = ⊥ → b ⊓ y = ⊥ := by
    intro a b hab h
    rw [inf_comm]
    exact hyJ b ⟨a, hab, h⟩
  have E1 : IsCut R x y := by
    unfold IsCut
    intro a b hab
    refine ⟨hyJ' a b hab, fun hby => ?_⟩
    by_contra hne
    by_cases hfr : Free a
    · exact (hyF b ⟨a, hab, hfr⟩).1 hby
    · obtain ⟨a1, b1, a2, b2, h1, h1x, h2, h2x, hle⟩ := decomp hfr
      have hax : a ⊓ x ≤ a1 := by
        calc a ⊓ x ≤ (a1 ⊔ a2) ⊓ x := inf_le_inf_right _ hle
          _ = a1 ⊓ x ⊔ a2 ⊓ x := inf_sup_right _ _ _
          _ = a1 ⊓ x := by rw [h2x, sup_bot_eq]
          _ ≤ a1 := inf_le_left
      have hnz : a ⊓ a1 ≠ ⊥ := fun h0 =>
        hne (le_bot_iff.mp ((le_inf inf_le_left hax).trans h0.le))
      have hb1 : b1 ≤ y := hyI' a1 b1 h1 h1x
      have hbnz : b ⊓ b1 ≠ ⊥ := fun h0 => hnz ((hR.bot_iff (hR.inf hab h1)).mpr h0)
      refine hbnz (le_bot_iff.mp ?_)
      calc b ⊓ b1 ≤ b ⊓ y := inf_le_inf_left _ hb1
        _ = ⊥ := hby
  have E2 : IsCut R xᶜ yᶜ := by
    unfold IsCut
    intro a b hab
    constructor
    · intro h
      have hax : a ≤ x := (le_iff_inf_compl a x).mpr h
      have hby : b ≤ y := hyI' a b hab hax
      exact (le_iff_inf_compl b y).mp hby
    · intro hby
      by_contra hne
      by_cases hfr : Free a
      · exact (hyF b ⟨a, hab, hfr⟩).2 hby
      · obtain ⟨a1, b1, a2, b2, h1, h1x, h2, h2x, hle⟩ := decomp hfr
        have hax : a ⊓ xᶜ ≤ a2 := by
          calc a ⊓ xᶜ ≤ (a1 ⊔ a2) ⊓ xᶜ := inf_le_inf_right _ hle
            _ = a1 ⊓ xᶜ ⊔ a2 ⊓ xᶜ := inf_sup_right _ _ _
            _ = a2 ⊓ xᶜ := by rw [(le_iff_inf_compl a1 x).mp h1x, bot_sup_eq]
            _ ≤ a2 := inf_le_left
        have hnz : a ⊓ a2 ≠ ⊥ := fun h0 =>
          hne (le_bot_iff.mp ((le_inf inf_le_left hax).trans h0.le))
        have hb2 : b2 ≤ yᶜ := by
          rw [le_compl_iff_disjoint_right, disjoint_iff]
          exact hyJ' a2 b2 h2 h2x
        have hbnz : b ⊓ b2 ≠ ⊥ := fun h0 => hnz ((hR.bot_iff (hR.inf hab h2)).mpr h0)
        refine hbnz (le_bot_iff.mp ?_)
        calc b ⊓ b2 ≤ b ⊓ yᶜ := inf_le_inf_left _ hb2
          _ = ⊥ := hby
  exact ⟨y, E1, E2⟩

/-- One-sided extension: a countable partial isomorphism into a `ParoProps` algebra can be
extended so that any prescribed element of the source lies in its domain. -/
theorem IsPIso.extend_forth {R : Set (A × B)} (hR : IsPIso R) (hc : R.Countable)
    (hB : ParoProps B) (x : A) :
    ∃ R' : Set (A × B), R ⊆ R' ∧ IsPIso R' ∧ R'.Countable ∧ ∃ y, (x, y) ∈ R' := by
  obtain ⟨y, h1, h2⟩ := hR.exists_cut hc hB x
  obtain ⟨R', hsub, hR', hxy, hcnt⟩ := hR.extend_of_cut h1 h2
  exact ⟨R', hsub, hR', hcnt hc, y, hxy⟩

/-- Two-sided extension (back and forth). -/
theorem IsPIso.extend_both {R : Set (A × B)} (hR : IsPIso R) (hc : R.Countable)
    (hA : ParoProps A) (hB : ParoProps B) (a : A) (b : B) :
    ∃ R' : Set (A × B), R ⊆ R' ∧ IsPIso R' ∧ R'.Countable ∧ (∃ y, (a, y) ∈ R') ∧
      ∃ x, (x, b) ∈ R' := by
  obtain ⟨R1, h1, hR1, hc1, y, hy⟩ := hR.extend_forth hc hB a
  obtain ⟨S, hS, hSiso, hSc, x, hx⟩ := hR1.swap.extend_forth (hc1.image _) hA b
  refine ⟨Prod.swap '' S, ?_, hSiso.swap, hSc.image _, ?_, ?_⟩
  · intro p hp
    exact ⟨Prod.swap p, hS ⟨p, h1 hp, rfl⟩, by simp⟩
  · refine ⟨y, ⟨(y, a), hS ⟨(a, y), hy, rfl⟩, rfl⟩⟩
  · exact ⟨x, ⟨(b, x), hx, rfl⟩⟩

/-- The trivial partial isomorphism `{(⊥, ⊥), (⊤, ⊤)}`. -/
theorem isPIso_base [Nontrivial A] [Nontrivial B] :
    IsPIso ({((⊥ : A), (⊥ : B)), ((⊤ : A), (⊤ : B))} : Set (A × B)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b a' b' (h | h) (h' | h') <;>
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;> simp
  · simp
  · rintro a b a' b' (h | h) (h' | h') <;>
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;> simp
  · rintro a b a' b' (h | h) (h' | h') <;>
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;> simp
  · rintro a b (h | h) <;>
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp

end PartialIso

/-! ### Embedding countable algebras and the back-and-forth isomorphism -/

section Constructions

/-- Every countable nontrivial Boolean algebra embeds into every nontrivial Boolean algebra
satisfying the Parovicenko order conditions. -/
theorem exists_embedding_of_countable {D : Type*} [BooleanAlgebra D] [Countable D] [Nontrivial D]
    {E : Type*} [BooleanAlgebra E] [Nontrivial E] (hE : ParoProps E) :
    ∃ f : BoundedLatticeHom D E, Function.Injective f := by
  classical
  obtain ⟨d, hd⟩ := exists_surjective_nat D
  let P : Set (D × E) → Prop := fun R => IsPIso R ∧ R.Countable
  have step : ∀ (n : ℕ) (R : {R : Set (D × E) // P R}),
      ∃ R' : {R : Set (D × E) // P R}, R.1 ⊆ R'.1 ∧ ∃ y, (d n, y) ∈ R'.1 := by
    intro n R
    obtain ⟨R', h1, h2, h3, y, hy⟩ := R.2.1.extend_forth R.2.2 hE (d n)
    exact ⟨⟨R', h2, h3⟩, h1, y, hy⟩
  choose F hF using step
  let base : {R : Set (D × E) // P R} :=
    ⟨{((⊥ : D), (⊥ : E)), ((⊤ : D), (⊤ : E))}, isPIso_base, (Set.toFinite _).countable⟩
  let seq : ℕ → {R : Set (D × E) // P R} := fun n =>
    Nat.rec (motive := fun _ => {R : Set (D × E) // P R}) base (fun k R => F k R) n
  have seq_succ : ∀ n, seq (n + 1) = F n (seq n) := fun n => rfl
  have mono : ∀ n m, n ≤ m → (seq n).1 ⊆ (seq m).1 := by
    intro n m hnm
    induction hnm with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (by rw [seq_succ]; exact (hF _ _).1)
  have hIso : IsPIso (⋃₀ Set.range fun n => (seq n).1) := by
    refine IsPIso.sUnion_of_directed ⟨_, ⟨0, rfl⟩⟩ ?_ ?_
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      rcases le_total n m with h | h
      · exact ⟨_, ⟨m, rfl⟩, mono n m h, subset_rfl⟩
      · exact ⟨_, ⟨n, rfl⟩, subset_rfl, mono m n h⟩
    · rintro _ ⟨n, rfl⟩
      exact (seq n).2.1
  have htotal : ∀ a : D, ∃ b : E, (a, b) ∈ ⋃₀ Set.range fun n => (seq n).1 := by
    intro a
    obtain ⟨n, rfl⟩ := hd a
    obtain ⟨y, hy⟩ := (hF n (seq n)).2
    exact ⟨y, _, ⟨n + 1, rfl⟩, by show (d n, y) ∈ (seq (n + 1)).1; rw [seq_succ]; exact hy⟩
  choose f hf using htotal
  have key : ∀ a b, (a, b) ∈ ⋃₀ Set.range (fun n => (seq n).1) → b = f a := fun a b h =>
    (hIso.inj h (hf a)).mp rfl
  refine ⟨{ toFun := f, map_sup' := ?_, map_inf' := ?_, map_top' := ?_, map_bot' := ?_ }, ?_⟩
  · intro a a'
    exact (key _ _ (hIso.sup (hf a) (hf a'))).symm
  · intro a a'
    exact (key _ _ (hIso.inf (hf a) (hf a'))).symm
  · exact (key _ _ hIso.top).symm
  · exact (key _ _ hIso.bot).symm
  · intro a a' h
    exact (hIso.inj (hf a) (hf a')).mpr h

/-- Back-and-forth: two Boolean algebras with the Parovicenko order conditions which are indexed
by a well-order with countable initial segments are isomorphic. -/
theorem exists_orderIso_of_wellOrder {A B T : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] [LinearOrder T] [WellFoundedLT T]
    (hT : ∀ α : T, (Set.Iio α).Countable) (hA : ParoProps A) (hB : ParoProps B)
    (eA : A ≃ T) (eB : B ≃ T) : Nonempty (A ≃o B) := by
  classical
  let base : Set (A × B) := {((⊥ : A), (⊥ : B)), ((⊤ : A), (⊤ : B))}
  have hbase : IsPIso base := isPIso_base
  have hbasec : base.Countable := (Set.toFinite _).countable
  let extStep : Set (A × B) → A → B → Set (A × B) := fun R a b =>
    if h : IsPIso R ∧ R.Countable then Classical.choose (h.1.extend_both h.2 hA hB a b) else R
  have ext_spec : ∀ R a b, IsPIso R → R.Countable →
      R ⊆ extStep R a b ∧ IsPIso (extStep R a b) ∧ (extStep R a b).Countable ∧
        (∃ y, (a, y) ∈ extStep R a b) ∧ ∃ x, (x, b) ∈ extStep R a b := by
    intro R a b h1 h2
    have e : extStep R a b = Classical.choose (h1.extend_both h2 hA hB a b) := by
      simp [extStep, h1, h2]
    rw [e]
    exact Classical.choose_spec (h1.extend_both h2 hA hB a b)
  let step : (α : T) → ((β : T) → β < α → Set (A × B)) → Set (A × B) := fun α ih =>
    extStep (⋃₀ (insert base {S | ∃ β, ∃ h : β < α, S = ih β h})) (eA.symm α) (eB.symm α)
  let Rseq : T → Set (A × B) := (wellFounded_lt (α := T)).fix step
  have hRseq : ∀ α, Rseq α = step α (fun β _ => Rseq β) := fun α =>
    (wellFounded_lt (α := T)).fix_eq step α
  let U : T → Set (A × B) := fun α => ⋃₀ (insert base {S | ∃ β, ∃ _ : β < α, S = Rseq β})
  have memU : ∀ β γ, β < γ → Rseq β ⊆ U γ := fun β γ h =>
    Set.subset_sUnion_of_mem (S := insert base {S | ∃ β, ∃ _ : β < γ, S = Rseq β})
      (Set.mem_insert_of_mem _ ⟨β, h, rfl⟩)
  have baseU : ∀ γ, base ⊆ U γ := fun γ =>
    Set.subset_sUnion_of_mem (S := insert base {S | ∃ β, ∃ _ : β < γ, S = Rseq β})
      (Set.mem_insert _ _)
  have hP : ∀ α, IsPIso (Rseq α) ∧ (Rseq α).Countable ∧ U α ⊆ Rseq α ∧
      (∃ y, (eA.symm α, y) ∈ Rseq α) ∧ ∃ x, (x, eB.symm α) ∈ Rseq α := by
    intro α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      have hbaseU : ∀ β, β < α → base ⊆ Rseq β := fun β hβ =>
        (baseU β).trans (ih β hβ).2.2.1
      have hmono : ∀ β γ, β < γ → γ < α → Rseq β ⊆ Rseq γ := fun β γ hβγ hγ =>
        (memU β γ hβγ).trans (ih γ hγ).2.2.1
      have hUiso : IsPIso (U α) := by
        refine IsPIso.sUnion_of_directed
          (𝓡 := insert base {S | ∃ β, ∃ _ : β < α, S = Rseq β}) ⟨base, Set.mem_insert _ _⟩ ?_ ?_
        · rintro X hX Y hY
          have hX0 := hX
          have hY0 := hY
          rcases hX with rfl | ⟨β, hβ, rfl⟩
          · rcases hY with rfl | ⟨γ, hγ, rfl⟩
            · exact ⟨_, hX0, subset_rfl, subset_rfl⟩
            · exact ⟨_, hY0, hbaseU γ hγ, subset_rfl⟩
          · rcases hY with rfl | ⟨γ, hγ, rfl⟩
            · exact ⟨_, hX0, subset_rfl, hbaseU β hβ⟩
            · rcases lt_trichotomy β γ with h | h | h
              · exact ⟨_, hY0, hmono β γ h hγ, subset_rfl⟩
              · subst h; exact ⟨_, hX0, subset_rfl, subset_rfl⟩
              · exact ⟨_, hX0, subset_rfl, hmono γ β h hβ⟩
        · rintro R (rfl | ⟨β, hβ, rfl⟩)
          · exact hbase
          · exact (ih β hβ).1
      have hUc : (U α).Countable := by
        refine Set.Countable.sUnion ?_ ?_
        · refine Set.Countable.insert _ ((( hT α).image Rseq).mono ?_)
          rintro S ⟨β, hβ, rfl⟩
          exact ⟨β, hβ, rfl⟩
        · rintro R (rfl | ⟨β, hβ, rfl⟩)
          · exact hbasec
          · exact (ih β hβ).2.1
      have e : Rseq α = extStep (U α) (eA.symm α) (eB.symm α) := hRseq α
      obtain ⟨h1, h2, h3, h4, h5⟩ := ext_spec (U α) (eA.symm α) (eB.symm α) hUiso hUc
      rw [← e] at h1 h2 h3 h4 h5
      exact ⟨h2, h3, h1, h4, h5⟩
  have hmonoAll : ∀ β γ, β ≤ γ → Rseq β ⊆ Rseq γ := by
    intro β γ h
    rcases h.lt_or_eq with h | rfl
    · exact (memU β γ h).trans (hP γ).2.2.1
    · exact subset_rfl
  have hIso : IsPIso (⋃₀ Set.range Rseq) := by
    have : Nonempty T := ⟨eA ⊥⟩
    refine IsPIso.sUnion_of_directed (𝓡 := Set.range Rseq)
      ⟨_, ⟨Classical.arbitrary T, rfl⟩⟩ ?_ ?_
    · rintro _ ⟨β, rfl⟩ _ ⟨γ, rfl⟩
      rcases le_total β γ with h | h
      · exact ⟨_, ⟨γ, rfl⟩, hmonoAll β γ h, subset_rfl⟩
      · exact ⟨_, ⟨β, rfl⟩, subset_rfl, hmonoAll γ β h⟩
    · rintro _ ⟨β, rfl⟩
      exact (hP β).1
  have hdom : ∀ a : A, ∃ b : B, (a, b) ∈ ⋃₀ Set.range Rseq := by
    intro a
    obtain ⟨y, hy⟩ := (hP (eA a)).2.2.2.1
    rw [Equiv.symm_apply_apply] at hy
    exact ⟨y, _, ⟨eA a, rfl⟩, hy⟩
  have hcod : ∀ b : B, ∃ a : A, (a, b) ∈ ⋃₀ Set.range Rseq := by
    intro b
    obtain ⟨x, hx⟩ := (hP (eB b)).2.2.2.2
    rw [Equiv.symm_apply_apply] at hx
    exact ⟨x, _, ⟨eB b, rfl⟩, hx⟩
  choose f hf using hdom
  choose g hg using hcod
  have hfg : ∀ b, f (g b) = b := fun b => (hIso.inj (hf (g b)) (hg b)).mp rfl
  have hgf : ∀ a, g (f a) = a := fun a => (hIso.inj (hg (f a)) (hf a)).mpr rfl
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_⟩⟩
  intro a a'
  exact (hIso.le_iff (hf a) (hf a')).symm

end Constructions

section Cardinality

open Cardinal Ordinal

/-- The order type `ω₁` has countable proper initial segments. -/
theorem countable_Iio_omega_one (α : (ω₁ : Ordinal.{u}).ToType) : (Set.Iio α).Countable := by
  have h1 := Cardinal.countable_Iio_of_lt_omega_one (Ordinal.ToType.toOrd α).2
  have h2 : (Subtype.val ⁻¹' Set.Iio (Ordinal.ToType.toOrd α).1 : Set (Set.Iio (ω₁ : Ordinal))).Countable :=
    h1.preimage Subtype.val_injective
  refine (h2.image Ordinal.ToType.mk).mono ?_
  intro β hβ
  refine ⟨Ordinal.ToType.mk.symm β, ?_, by simp⟩
  have : (Ordinal.ToType.mk.symm β) < Ordinal.ToType.mk.symm α := by
    simpa using hβ
  exact this

/-- Two Boolean algebras with the Parovicenko order conditions and cardinality `ℵ₁` are
isomorphic. -/
theorem exists_orderIso_of_card_aleph_one {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] (hA : ParoProps A) (hB : ParoProps B)
    (hcA : Cardinal.mk A = ℵ₁) (hcB : Cardinal.mk B = ℵ₁) : Nonempty (A ≃o B) := by
  have hT : Cardinal.mk (ω₁ : Ordinal.{u}).ToType = ℵ₁ := by
    rw [Cardinal.mk_toType]; simp
  obtain ⟨eA⟩ := Cardinal.eq.mp (hcA.trans hT.symm)
  obtain ⟨eB⟩ := Cardinal.eq.mp (hcB.trans hT.symm)
  exact exists_orderIso_of_wellOrder countable_Iio_omega_one hA hB eA eB

end Cardinality

/-! ### The algebra `𝒫(ℕ)/fin` -/

section AlmostSets

open Filter

/-- `𝒫(ℕ)/fin`: germs of predicates on `ℕ` along the cofinite filter. Its order is "almost
inclusion": `f ≤ g` iff `f \ g` is finite. -/
abbrev AlmostSets : Type := (Filter.cofinite : Filter ℕ).Germ Prop

namespace AlmostSets

theorem exists_rep (a : AlmostSets) : ∃ f : ℕ → Prop, a = (f : AlmostSets) :=
  Filter.Germ.inductionOn a fun f => ⟨f, rfl⟩

instance : ComplementedLattice AlmostSets where
  exists_isCompl a := by
    obtain ⟨f, rfl⟩ := exists_rep a
    refine ⟨((fun n => ¬ f n : ℕ → Prop) : AlmostSets), ?_, ?_⟩
    · rw [disjoint_iff]
      exact Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun n => by simp)
    · rw [codisjoint_iff]
      exact Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun n => by simp [em])

/-- `𝒫(ℕ)/fin` is a Boolean algebra. -/
noncomputable instance : BooleanAlgebra AlmostSets := DistribLattice.booleanAlgebraOfComplemented AlmostSets

theorem le_iff {f g : ℕ → Prop} : (f : AlmostSets) ≤ g ↔ {n | f n ∧ ¬ g n}.Finite := by
  rw [Filter.Germ.coe_le]
  simp only [Filter.EventuallyLE, Filter.eventually_cofinite]
  have : {x | ¬ f x ≤ g x} = {n | f n ∧ ¬ g n} := by
    ext x
    show ¬ (f x → g x) ↔ f x ∧ ¬ g x
    exact not_imp
  rw [this]

theorem eq_bot_iff {f : ℕ → Prop} : (f : AlmostSets) = ⊥ ↔ {n | f n}.Finite := by
  rw [← le_bot_iff]
  have : (⊥ : AlmostSets) = ((fun _ => False : ℕ → Prop) : AlmostSets) := rfl
  rw [this, le_iff]
  simp

theorem nontrivial : Nontrivial AlmostSets := by
  refine ⟨⊥, ⊤, fun h => ?_⟩
  have h1 : ((fun _ => True : ℕ → Prop) : AlmostSets) = ⊥ := h.symm
  rw [eq_bot_iff] at h1
  exact Set.infinite_univ (by simpa using h1)

theorem atomless : ∀ a : AlmostSets, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a := by
  intro a ha
  obtain ⟨f, rfl⟩ := exists_rep a
  have hS : {n | f n}.Infinite := fun h => ha (eq_bot_iff.mpr h)
  let e := hS.natEmbedding {n | f n}
  let g : ℕ → Prop := fun n => ∃ k, Even k ∧ (e k : ℕ) = n
  have hinj : Function.Injective fun k => (e k : ℕ) := fun k k' h => e.injective (Subtype.ext h)
  have hgf : (g : AlmostSets) ≤ f := by
    rw [le_iff]
    refine Set.Finite.subset Set.finite_empty ?_
    rintro n ⟨⟨k, _, rfl⟩, hn⟩
    exact absurd (e k).2 hn
  have hg0 : (g : AlmostSets) ≠ ⊥ := by
    intro h
    rw [eq_bot_iff] at h
    have hinj2 : Function.Injective fun j : ℕ => (e (2 * j) : ℕ) := fun j j' h' => by
      have := hinj h'
      omega
    refine (Set.infinite_range_of_injective hinj2) (h.subset ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨2 * j, ⟨j, by ring⟩, rfl⟩
  have hgne : (g : AlmostSets) ≠ f := by
    intro h
    have h' : (f : AlmostSets) ≤ g := h ▸ le_rfl
    rw [le_iff] at h'
    have hinj2 : Function.Injective fun j : ℕ => (e (2 * j + 1) : ℕ) := fun j j' h'' => by
      have := hinj h''
      omega
    refine (Set.infinite_range_of_injective hinj2) (h'.subset ?_)
    rintro _ ⟨j, rfl⟩
    refine ⟨(e (2 * j + 1)).2, ?_⟩
    rintro ⟨k, hk, hkj⟩
    have hk2 : k = 2 * j + 1 := hinj hkj
    rcases hk with ⟨m, hm⟩
    omega
  exact ⟨g, bot_lt_iff_ne_bot.mpr hg0, lt_of_le_of_ne hgf hgne⟩

theorem sigma_closed : ∀ u : ℕ → AlmostSets, (∀ n, u (n + 1) ≤ u n) → (∀ n, u n ≠ ⊥) →
    ∃ z, z ≠ ⊥ ∧ ∀ n, z ≤ u n := by
  intro u hdec hne
  choose f hf using fun n => exists_rep (u n)
  have hdec' : ∀ n, {x | f (n + 1) x ∧ ¬ f n x}.Finite := fun n => by
    have := hdec n
    rw [hf, hf] at this
    exact le_iff.mp this
  have hinf : ∀ n, {x | f n x}.Infinite := fun n h => hne n (by rw [hf]; exact eq_bot_iff.mpr h)
  have hchain : ∀ k n, k ≤ n → {x | f n x ∧ ¬ f k x}.Finite := by
    intro k n hkn
    induction hkn with
    | refl => simp
    | @step m _ ih =>
      refine ((hdec' m).union ih).subset ?_
      rintro x ⟨h1, h2⟩
      by_cases hm : f m x
      · exact Or.inr ⟨hm, h2⟩
      · exact Or.inl ⟨h1, hm⟩
  let I : ℕ → Set ℕ := fun n => {x | ∀ k ≤ n, f k x}
  have hI : ∀ n, (I n).Infinite := by
    intro n hfin
    apply hinf n
    have hu : (⋃ k ∈ (Finset.range (n + 1) : Set ℕ), {x | f n x ∧ ¬ f k x}).Finite :=
      (Finset.finite_toSet _).biUnion fun k hk =>
        hchain k n (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    refine (hfin.union hu).subset ?_
    intro x hx
    by_cases h : ∀ k ≤ n, f k x
    · exact Or.inl h
    · push Not at h
      obtain ⟨k, hk, hkx⟩ := h
      exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le hk))) ⟨hx, hkx⟩)
  have hg : ∀ n m, ∃ x ∈ I n, m < x := fun n m => (hI n).exists_gt m
  choose g hgI hgm using hg
  let x : ℕ → ℕ := fun n => Nat.rec (g 0 0) (fun k xk => g (k + 1) xk) n
  have hx_mem : ∀ n, x n ∈ I n := by
    intro n
    cases n with
    | zero => exact hgI 0 0
    | succ k => exact hgI (k + 1) (x k)
  have hx_lt : ∀ n, x n < x (n + 1) := fun n => hgm (n + 1) (x n)
  have hxmono : StrictMono x := strictMono_nat_of_lt_succ hx_lt
  refine ⟨((fun m => ∃ k, x k = m : ℕ → Prop) : AlmostSets), ?_, fun n => ?_⟩
  · rw [Ne, eq_bot_iff]
    intro hfin
    exact Set.infinite_range_of_injective hxmono.injective (hfin.subset (by
      rintro _ ⟨k, rfl⟩
      exact ⟨k, rfl⟩))
  · rw [hf, le_iff]
    refine ((Set.finite_Iio n).image x).subset ?_
    rintro m ⟨⟨k, rfl⟩, hm⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hk
    exact hm (hx_mem k n (not_lt.mp hk))

theorem separation : ∀ S T : Set AlmostSets, S.Countable → T.Countable →
    (∀ s ∈ S, ∀ t ∈ T, s ≤ t) → ∃ c, (∀ s ∈ S, s ≤ c) ∧ ∀ t ∈ T, c ≤ t := by
  intro S T hS hT hST
  by_cases hSe : S.Nonempty
  · by_cases hTe : T.Nonempty
    · obtain ⟨a, ha⟩ := hS.exists_eq_range hSe
      obtain ⟨b, hb⟩ := hT.exists_eq_range hTe
      choose f hf using fun n => exists_rep (a n)
      choose g hg using fun m => exists_rep (b m)
      have hfg : ∀ n m, {x | f n x ∧ ¬ g m x}.Finite := by
        intro n m
        have := hST (a n) (by rw [ha]; exact ⟨n, rfl⟩) (b m) (by rw [hb]; exact ⟨m, rfl⟩)
        rw [hf, hg] at this
        exact le_iff.mp this
      let A : ℕ → Set ℕ := fun n => {x | ∃ i ≤ n, f i x}
      let Bd : ℕ → Set ℕ := fun n => {x | ∀ j ≤ n, g j x}
      let F : ℕ → Set ℕ := fun n => {x | x ∈ A n ∧ x ∉ Bd n}
      have hF : ∀ n, (F n).Finite := by
        intro n
        have hu : (⋃ i ∈ (Finset.range (n + 1) : Set ℕ), ⋃ j ∈ (Finset.range (n + 1) : Set ℕ),
            {x | f i x ∧ ¬ g j x}).Finite :=
          (Finset.finite_toSet _).biUnion fun i _ =>
            (Finset.finite_toSet _).biUnion fun j _ => hfg i j
        refine hu.subset ?_
        rintro x ⟨⟨i, hi, hix⟩, hxB⟩
        have : ∃ j ≤ n, ¬ g j x := by
          by_contra h
          push Not at h
          exact hxB h
        obtain ⟨j, hj, hjx⟩ := this
        exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
          (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
            ⟨hix, hjx⟩)
      let H : ℕ → Set ℕ := fun n => {x | ∃ k ≤ n, x ∈ F k}
      have hH : ∀ n, (H n).Finite := by
        intro n
        refine ((Finset.finite_toSet (Finset.range (n + 1))).biUnion fun k _ => hF k).subset ?_
        rintro x ⟨k, hk, hx⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hx
      refine ⟨((fun x => ∃ n, x ∈ A n ∧ x ∉ H n : ℕ → Prop) : AlmostSets), ?_, ?_⟩
      · intro s hs
        rw [ha] at hs
        obtain ⟨i, rfl⟩ := hs
        rw [hf, le_iff]
        refine (hH i).subset ?_
        rintro x ⟨hx, hxc⟩
        by_contra hxH
        exact hxc ⟨i, ⟨i, le_rfl, hx⟩, hxH⟩
      · intro t ht
        rw [hb] at ht
        obtain ⟨j, rfl⟩ := ht
        rw [hg, le_iff]
        refine (hF j).subset ?_
        rintro x ⟨⟨n, hxA, hxH⟩, hxg⟩
        have hxB : ∀ m, j ≤ m → x ∉ Bd m := fun m hm hB => hxg (hB j hm)
        rcases le_or_gt n j with h | h
        · obtain ⟨i, hi, hix⟩ := hxA
          exact ⟨⟨i, hi.trans h, hix⟩, hxB j le_rfl⟩
        · exact absurd ⟨n, le_rfl, ⟨hxA, hxB n h.le⟩⟩ hxH
    · refine ⟨⊤, fun s _ => le_top, fun t ht => absurd ⟨t, ht⟩ hTe⟩
  · refine ⟨⊥, fun s hs => absurd ⟨s, hs⟩ hSe, fun t _ => bot_le⟩

theorem card_le : Cardinal.mk AlmostSets ≤ Cardinal.continuum := by
  have hsurj : Function.Surjective
      (fun s : Set ℕ => ((fun n => n ∈ s : ℕ → Prop) : AlmostSets)) := by
    intro a
    obtain ⟨f, rfl⟩ := exists_rep a
    exact ⟨{n | f n}, rfl⟩
  calc Cardinal.mk AlmostSets ≤ Cardinal.mk (Set ℕ) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.continuum := by
      rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]

theorem continuum_le_card : Cardinal.continuum ≤ Cardinal.mk AlmostSets := by
  let S : ℝ → Set ℕ := fun x => Set.range fun n : ℕ => Encodable.encode (n, ⌊(2 : ℝ) ^ n * x⌋)
  have hSinf : ∀ x, (S x).Infinite := by
    intro x
    refine Set.infinite_range_of_injective ?_
    intro n m h
    exact (Prod.mk.inj (Encodable.encode_injective h)).1
  have hinter : ∀ x y : ℝ, x ≠ y → (S x ∩ S y).Finite := by
    intro x y hxy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / |x - y|) (one_lt_two : (1 : ℝ) < 2)
    have hN' : 1 < (2 : ℝ) ^ N * |x - y| := by
      rw [div_lt_iff₀ hpos] at hN
      exact hN
    have hdiff : ∀ n, N ≤ n → ⌊(2 : ℝ) ^ n * x⌋ ≠ ⌊(2 : ℝ) ^ n * y⌋ := by
      intro n hn h
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
      have h2 : (2 : ℝ) ^ n * |x - y| = |(2 : ℝ) ^ n * x - (2 : ℝ) ^ n * y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      have h3 : (2 : ℝ) ^ N * |x - y| ≤ (2 : ℝ) ^ n * |x - y| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hpos.le
      linarith
    refine ((Set.finite_Iio N).image fun n => Encodable.encode (n, ⌊(2 : ℝ) ^ n * x⌋)).subset ?_
    rintro p ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    have hpair := Encodable.encode_injective hm
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hnm, hfl⟩ := hpair
    refine ⟨n, ?_, rfl⟩
    by_contra hn
    refine hdiff n (not_lt.mp hn) ?_
    rw [← hfl, hnm]
  have hinj : Function.Injective
      (fun x : ℝ => ((fun n => n ∈ S x : ℕ → Prop) : AlmostSets)) := by
    intro x y hxy
    by_contra hne
    have h1 : ((fun n => n ∈ S x : ℕ → Prop) : AlmostSets) ≤ (fun n => n ∈ S y) := hxy.le
    rw [le_iff] at h1
    refine hSinf x ((h1.union (hinter x y hne)).subset ?_)
    intro n hn
    by_cases hy : n ∈ S y
    · exact Or.inr ⟨hn, hy⟩
    · exact Or.inl ⟨hn, hy⟩
  calc Cardinal.continuum = Cardinal.mk ℝ := Cardinal.mk_real.symm
    _ ≤ Cardinal.mk AlmostSets := Cardinal.mk_le_of_injective hinj

/-- `𝒫(ℕ)/fin` is a Parovicenko Boolean algebra. -/
theorem isParovicenko : IsParovicenko AlmostSets where
  toParoProps := ⟨atomless, separation, sigma_closed⟩
  nontrivial := nontrivial
  card_eq := le_antisymm card_le continuum_le_card

end AlmostSets

end AlmostSets

/-- **Parovicenko's theorem** (assuming the Continuum Hypothesis `𝔠 = ℵ₁`):
any two Parovicenko Boolean algebras in the same universe are order-isomorphic. -/
theorem parovicenko_theorem {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1)
    (hA : IsParovicenko A) (hB : IsParovicenko B) :
    Nonempty (A ≃o B) := by
  have : Nontrivial A := hA.nontrivial
  have : Nontrivial B := hB.nontrivial
  exact exists_orderIso_of_card_aleph_one hA.toParoProps hB.toParoProps
    (hA.card_eq.trans hCH) (hB.card_eq.trans hCH)

/-- **Parovicenko's theorem** for `𝒫(ℕ)/fin`: assuming `𝔠 = ℵ₁`, every Parovicenko
Boolean algebra in `Type 0` is order-isomorphic to `AlmostSets`. -/
theorem parovicenko_iso_almostSets {A : Type} [BooleanAlgebra A]
    (hCH : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1)
    (hA : IsParovicenko A) :
    Nonempty (A ≃o AlmostSets) :=
  parovicenko_theorem hCH hA AlmostSets.isParovicenko

end

end ParovicenkoTheorem
