module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Zassenhaus butterfly lemma and Schreier refinement theorem

This file proves the Zassenhaus butterfly lemma and the Schreier refinement theorem
(`Q7432872` in the Xerj Math observatory) for arbitrary groups `G`:

* `Subgroup.zassenhaus_normal_left`: if `A' ⊴ A` and `B' ⊴ B`, then
  `A' ⊔ (A ⊓ B')` is normal in `A' ⊔ (A ⊓ B)`.
* `Subgroup.zassenhaus_normal_right`: if `A' ⊴ A` and `B' ⊴ B`, then
  `B' ⊔ (A' ⊓ B)` is normal in `B' ⊔ (A ⊓ B)`.
* `Subgroup.zassenhaus_butterfly`: the **Zassenhaus butterfly lemma**, giving an explicit
  group isomorphism
  `↥(A' ⊔ (A ⊓ B)) ⧸ (A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)) ≃*`
  `↥(B' ⊔ (A ⊓ B)) ⧸ (B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B))`.
* `Subgroup.schreier_refinement`: **Schreier's refinement theorem** — any two subnormal
  series of a group `G` from `⊥` to `⊤` admit subnormal refinements of the same length
  whose quotient factors are pairwise isomorphic up to a permutation.
-/

namespace SchreierRefinement

variable {G : Type*} [Group G]

private lemma mem_sup_eq_mul {A' A K : Subgroup G}
    (hA' : A' ≤ A) (hN : (A'.subgroupOf A).Normal) (hK : K ≤ A) {x : G}
    (hx : x ∈ A' ⊔ K) : ∃ a' ∈ A', ∃ k ∈ K, x = a' * k := by
  have hconj : ∀ k ∈ K, ∀ a' ∈ A', k * a' * k⁻¹ ∈ A' := by
    intro k hk a' ha'
    have hmem : (⟨k, hK hk⟩ : A) * ⟨a', hA' ha'⟩ * (⟨k, hK hk⟩ : A)⁻¹ ∈ A'.subgroupOf A :=
      hN.conj_mem ⟨a', hA' ha'⟩ ha' ⟨k, hK hk⟩
    exact hmem
  let S : Subgroup G :=
    { carrier := {g : G | ∃ a' ∈ A', ∃ k ∈ K, g = a' * k}
      one_mem' := ⟨1, A'.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, k₁, hk₁, rfl⟩ ⟨a₂, ha₂, k₂, hk₂, rfl⟩
        refine ⟨a₁ * (k₁ * a₂ * k₁⁻¹), A'.mul_mem ha₁ (hconj k₁ hk₁ a₂ ha₂),
          k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨a', ha', k, hk, rfl⟩
        refine ⟨k⁻¹ * a'⁻¹ * k, ?_, k⁻¹, K.inv_mem hk, ?_⟩
        · simpa [inv_inv] using hconj k⁻¹ (K.inv_mem hk) a'⁻¹ (A'.inv_mem ha')
        · group }
  have hle : A' ⊔ K ≤ S := sup_le
    (fun a' ha' => ⟨a', ha', 1, K.one_mem, (mul_one a').symm⟩)
    (fun k hk => ⟨1, A'.one_mem, k, hk, (one_mul k).symm⟩)
  exact hle hx

private lemma normal_sup_inf_of_normal {A' A B' B : Subgroup G}
    (hA' : A' ≤ A) (hNA : (A'.subgroupOf A).Normal)
    (hB' : B' ≤ B) (hNB : (B'.subgroupOf B).Normal) :
    ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))).Normal := by
  have hle : A' ⊔ (A ⊓ B') ≤ A' ⊔ (A ⊓ B) := sup_le_sup_left (inf_le_inf_left A hB') A'
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hle]
  refine sup_le ?_ ?_
  · exact le_trans le_sup_left Subgroup.le_normalizer
  · intro g hg
    rw [Subgroup.mem_normalizer_iff'']
    intro x
    have hconj_mem : ∀ h ∈ A ⊓ B, ∀ y ∈ A' ⊔ (A ⊓ B'), h * y * h⁻¹ ∈ A' ⊔ (A ⊓ B') := by
      intro h hh y hy
      obtain ⟨a', ha', k, hk, rfl⟩ := mem_sup_eq_mul hA' hNA inf_le_left hy
      have ha'_conj : h * a' * h⁻¹ ∈ A' := by
        have hmem : (⟨h, hh.1⟩ : A) * ⟨a', hA' ha'⟩ * (⟨h, hh.1⟩ : A)⁻¹ ∈ A'.subgroupOf A :=
          hNA.conj_mem ⟨a', hA' ha'⟩ ha' ⟨h, hh.1⟩
        exact hmem
      have hk_conj : h * k * h⁻¹ ∈ A ⊓ B' := by
        refine ⟨A.mul_mem (A.mul_mem hh.1 hk.1) (A.inv_mem hh.1), ?_⟩
        have hmem : (⟨h, hh.2⟩ : B) * ⟨k, hB' hk.2⟩ * (⟨h, hh.2⟩ : B)⁻¹ ∈ B'.subgroupOf B :=
          hNB.conj_mem ⟨k, hB' hk.2⟩ hk.2 ⟨h, hh.2⟩
        exact hmem
      have heq : h * (a' * k) * h⁻¹ = (h * a' * h⁻¹) * (h * k * h⁻¹) := by group
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha'_conj) (Subgroup.mem_sup_right hk_conj)
    constructor
    · intro hx
      have := hconj_mem g⁻¹ ((A ⊓ B).inv_mem hg) x hx
      simpa [mul_assoc] using this
    · intro hx
      have := hconj_mem g hg (g⁻¹ * x * g) hx
      simpa [mul_assoc] using this

private lemma normal_inf_sup_inf {A' A B' B : Subgroup G}
    (hA' : A' ≤ A) (hNA : (A'.subgroupOf A).Normal)
    (hB' : B' ≤ B) (hNB : (B'.subgroupOf B).Normal) :
    (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)).Normal := by
  have hle : (A' ⊓ B) ⊔ (A ⊓ B') ≤ A ⊓ B :=
    sup_le (inf_le_inf_right B hA') (inf_le_inf_left A hB')
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hle]
  intro g hg
  rw [Subgroup.mem_normalizer_iff'']
  have hconj_gen : ∀ h ∈ A ⊓ B, ∀ y ∈ (A' ⊓ B) ⊔ (A ⊓ B'),
      h * y * h⁻¹ ∈ (A' ⊓ B) ⊔ (A ⊓ B') := by
    intro h hh y hy
    have hN1 : ((A' ⊓ B).subgroupOf (A ⊓ B)).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (inf_le_inf_right B hA')]
      intro u hu
      rw [Subgroup.mem_normalizer_iff'']
      intro z
      constructor
      · intro hz
        have h1 : (⟨u⁻¹, A.inv_mem hu.1⟩ : A) * ⟨z, hA' hz.1⟩ * (⟨u⁻¹, A.inv_mem hu.1⟩ : A)⁻¹ ∈
            A'.subgroupOf A := hNA.conj_mem _ hz.1 ⟨u⁻¹, A.inv_mem hu.1⟩
        have h1' : u⁻¹ * z * u ∈ A' := by simpa [Subgroup.mem_subgroupOf, inv_inv] using h1
        exact ⟨h1', B.mul_mem (B.mul_mem (B.inv_mem hu.2) hz.2) hu.2⟩
      · intro hz
        have h1 : (⟨u, hu.1⟩ : A) * ⟨u⁻¹ * z * u, hA' hz.1⟩ * (⟨u, hu.1⟩ : A)⁻¹ ∈ A'.subgroupOf A :=
          hNA.conj_mem _ hz.1 ⟨u, hu.1⟩
        have h1' : u * (u⁻¹ * z * u) * u⁻¹ ∈ A' := h1
        have h2 : u * (u⁻¹ * z * u) * u⁻¹ ∈ B := B.mul_mem (B.mul_mem hu.2 hz.2) (B.inv_mem hu.2)
        refine ⟨?_, ?_⟩
        · simpa [mul_assoc] using h1'
        · simpa [mul_assoc] using h2
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_eq_mul (inf_le_inf_right B hA') hN1 (inf_le_inf_left A hB') hy
    have hu_conj : h * u * h⁻¹ ∈ A' ⊓ B := by
      have h1 : (⟨h, hh.1⟩ : A) * ⟨u, hA' hu.1⟩ * (⟨h, hh.1⟩ : A)⁻¹ ∈ A'.subgroupOf A :=
        hNA.conj_mem _ hu.1 ⟨h, hh.1⟩
      exact ⟨h1, B.mul_mem (B.mul_mem hh.2 hu.2) (B.inv_mem hh.2)⟩
    have hv_conj : h * v * h⁻¹ ∈ A ⊓ B' := by
      have h2 : (⟨h, hh.2⟩ : B) * ⟨v, hB' hv.2⟩ * (⟨h, hh.2⟩ : B)⁻¹ ∈ B'.subgroupOf B :=
        hNB.conj_mem _ hv.2 ⟨h, hh.2⟩
      exact ⟨A.mul_mem (A.mul_mem hh.1 hv.1) (A.inv_mem hh.1), h2⟩
    have heq : h * (u * v) * h⁻¹ = (h * u * h⁻¹) * (h * v * h⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu_conj) (Subgroup.mem_sup_right hv_conj)
  intro x
  constructor
  · intro hx
    have := hconj_gen g⁻¹ ((A ⊓ B).inv_mem hg) x hx
    simpa [mul_assoc] using this
  · intro hx
    have := hconj_gen g hg (g⁻¹ * x * g) hx
    simpa [mul_assoc] using this

private noncomputable def zassenhausCenterEquiv {A' A B' B : Subgroup G}
    (hA' : A' ≤ A) (hNA : (A'.subgroupOf A).Normal)
    (hB' : B' ≤ B) (hNB : (B'.subgroupOf B).Normal) :
    letI : ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))).Normal :=
      normal_sup_inf_of_normal hA' hNA hB' hNB
    letI : (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)).Normal :=
      normal_inf_sup_inf hA' hNA hB' hNB
    (↥(A ⊓ B) ⧸ (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B))) ≃*
      (↥(A' ⊔ (A ⊓ B)) ⧸ ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)))) := by
  letI : ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))).Normal :=
    normal_sup_inf_of_normal hA' hNA hB' hNB
  letI : (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)).Normal :=
    normal_inf_sup_inf hA' hNA hB' hNB
  let ι : ↥(A ⊓ B) →* ↥(A' ⊔ (A ⊓ B)) :=
    Subgroup.inclusion le_sup_right
  let π : ↥(A' ⊔ (A ⊓ B)) →*
      (↥(A' ⊔ (A ⊓ B)) ⧸ ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)))) :=
    QuotientGroup.mk' _
  let φ := π.comp ι
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨a', ha', m, hm, rfl⟩ := mem_sup_eq_mul hA' hNA inf_le_left hx
    refine ⟨⟨m, hm⟩, ?_⟩
    change π ⟨m, Subgroup.mem_sup_right hm⟩ = π ⟨a' * m, hx⟩
    dsimp only [π]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hconj : m⁻¹ * a' * m ∈ A' := by
      have hmem : (⟨m⁻¹, A.inv_mem hm.1⟩ : A) * ⟨a', hA' ha'⟩ * (⟨m⁻¹, A.inv_mem hm.1⟩ : A)⁻¹ ∈
          A'.subgroupOf A := hNA.conj_mem _ ha' ⟨m⁻¹, A.inv_mem hm.1⟩
      simpa [Subgroup.mem_subgroupOf, inv_inv] using hmem
    have heq : m⁻¹ * (a' * m) = m⁻¹ * a' * m := by group
    change m⁻¹ * (a' * m) ∈ A' ⊔ (A ⊓ B')
    rw [heq]
    exact Subgroup.mem_sup_left hconj
  have hker : φ.ker = (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)) := by
    ext ⟨m, hm⟩
    simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, π, ι,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    change m ∈ A' ⊔ (A ⊓ B') ↔ m ∈ (A' ⊓ B) ⊔ (A ⊓ B')
    constructor
    · intro hmem
      obtain ⟨a', ha', k, hk, hmk⟩ := mem_sup_eq_mul hA' hNA inf_le_left hmem
      have ha'_B : a' ∈ B := by
        have h1 : a' = m * k⁻¹ := by rw [hmk]; group
        rw [h1]
        exact B.mul_mem hm.2 (B.inv_mem (hB' hk.2))
      rw [hmk]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨ha', ha'_B⟩) (Subgroup.mem_sup_right hk)
    · intro hmem
      have hle : (A' ⊓ B) ⊔ (A ⊓ B') ≤ A' ⊔ (A ⊓ B') :=
        sup_le (le_trans inf_le_left le_sup_left) le_sup_right
      exact hle hmem
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

private noncomputable def quotientCongrSubgroup {H₁ H₂ N₁ N₂ : Subgroup G}
    (hH : H₁ = H₂) (hN : N₁ = N₂)
    [(N₁.subgroupOf H₁).Normal] [(N₂.subgroupOf H₂).Normal] :
    (↥H₁ ⧸ N₁.subgroupOf H₁) ≃* (↥H₂ ⧸ N₂.subgroupOf H₂) := by
  subst hH
  subst hN
  exact MulEquiv.refl _

private def refineSeries {p q : ℕ} (X : Fin (p + 1) → Subgroup G) (Y : Fin (q + 1) → Subgroup G)
    (k : Fin (p * q + 1)) : Subgroup G :=
  if h : k.val < p * q then
    let ij := finProdFinEquiv.symm ⟨k.val, h⟩
    X ij.1.castSucc ⊔ (X ij.1.succ ⊓ Y ij.2.castSucc)
  else ⊤

private lemma refineSeries_castSucc {p q : ℕ}
    (X : Fin (p + 1) → Subgroup G) (Y : Fin (q + 1) → Subgroup G) (i : Fin p) (j : Fin q) :
    refineSeries X Y (finProdFinEquiv (i, j)).castSucc =
      X i.castSucc ⊔ (X i.succ ⊓ Y j.castSucc) := by
  have hlt : (finProdFinEquiv (i, j)).val < p * q := (finProdFinEquiv (i, j)).isLt
  unfold refineSeries
  simp only [Fin.val_castSucc]
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [Fin.eta, Equiv.symm_apply_apply]

private lemma refineSeries_succ {p q : ℕ}
    (X : Fin (p + 1) → Subgroup G) (Y : Fin (q + 1) → Subgroup G)
    (hX_le : ∀ i : Fin p, X i.castSucc ≤ X i.succ)
    (hY0 : Y 0 = ⊥) (hYq : Y (Fin.last q) = ⊤) (hXp : X (Fin.last p) = ⊤)
    (i : Fin p) (j : Fin q) :
    refineSeries X Y (finProdFinEquiv (i, j)).succ =
      X i.castSucc ⊔ (X i.succ ⊓ Y j.succ) := by
  have hval : (finProdFinEquiv (i, j)).val = q * i.val + j.val := by
    simp [finProdFinEquiv]
    ring
  by_cases hj : j.val + 1 < q
  · let j' : Fin q := ⟨j.val + 1, hj⟩
    have heq : (finProdFinEquiv (i, j)).succ = (finProdFinEquiv (i, j')).castSucc := by
      ext
      simp only [Fin.val_succ, Fin.val_castSucc, finProdFinEquiv, Equiv.coe_fn_mk, j']
      ring
    rw [heq, refineSeries_castSucc]
    have hj' : j'.castSucc = j.succ := by ext; rfl
    rw [hj']
  · have hj_eq : j.val + 1 = q := by omega
    have hYj : Y j.succ = ⊤ := by
      have : j.succ = Fin.last q := Fin.ext hj_eq
      rw [this, hYq]
    rw [hYj, inf_top_eq, sup_eq_right.mpr (hX_le i)]
    by_cases hi : i.val + 1 < p
    · let i' : Fin p := ⟨i.val + 1, hi⟩
      let j0 : Fin q := ⟨0, by omega⟩
      have heq : (finProdFinEquiv (i, j)).succ = (finProdFinEquiv (i', j0)).castSucc := by
        ext
        simp only [Fin.val_succ, Fin.val_castSucc, finProdFinEquiv, Equiv.coe_fn_mk, i', j0]
        nlinarith
      rw [heq, refineSeries_castSucc]
      have hj0 : j0.castSucc = 0 := by ext; rfl
      have hi' : i'.castSucc = i.succ := by ext; rfl
      rw [hj0, hY0, inf_bot_eq, sup_bot_eq, hi']
    · have hi_eq : i.val + 1 = p := by omega
      have hnotlt : ¬ (finProdFinEquiv (i, j)).val + 1 < p * q := by
        rw [hval]
        nlinarith
      unfold refineSeries
      simp only [Fin.val_succ]
      rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
      have : i.succ = Fin.last p := Fin.ext hi_eq
      rw [this, hXp]

end SchreierRefinement

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- First normality part of the **Zassenhaus butterfly lemma**: if `A' ⊴ A` and `B' ⊴ B`,
then `A' ⊔ (A ⊓ B')` is normal in `A' ⊔ (A ⊓ B)`. -/
theorem zassenhaus_normal_left {A' A B' B : Subgroup G}
    (hA' : A' ≤ A) (hNA : (A'.subgroupOf A).Normal)
    (hB' : B' ≤ B) (hNB : (B'.subgroupOf B).Normal) :
    ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))).Normal :=
  SchreierRefinement.normal_sup_inf_of_normal hA' hNA hB' hNB

/-- Second normality part of the **Zassenhaus butterfly lemma**: if `A' ⊴ A` and `B' ⊴ B`,
then `B' ⊔ (A' ⊓ B)` is normal in `B' ⊔ (A ⊓ B)`. -/
theorem zassenhaus_normal_right {A' A B' B : Subgroup G}
    (hA' : A' ≤ A) (hNA : (A'.subgroupOf A).Normal)
    (hB' : B' ≤ B) (hNB : (B'.subgroupOf B).Normal) :
    ((B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B))).Normal := by
  have h := SchreierRefinement.normal_sup_inf_of_normal hB' hNB hA' hNA
  rwa [inf_comm B A', inf_comm B A] at h

/-- **Zassenhaus butterfly lemma**: if `A' ⊴ A` and `B' ⊴ B` are subgroups of `G`, then
`↥(A' ⊔ (A ⊓ B)) / (A' ⊔ (A ⊓ B')) ≃* ↥(B' ⊔ (A ⊓ B)) / (B' ⊔ (A' ⊓ B))`. -/
noncomputable def zassenhaus_butterfly {A' A B' B : Subgroup G}
    (hA' : A' ≤ A) (hNA : (A'.subgroupOf A).Normal)
    (hB' : B' ≤ B) (hNB : (B'.subgroupOf B).Normal) :
    letI : ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))).Normal :=
      zassenhaus_normal_left hA' hNA hB' hNB
    letI : ((B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B))).Normal :=
      zassenhaus_normal_right hA' hNA hB' hNB
    (↥(A' ⊔ (A ⊓ B)) ⧸ ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B)))) ≃*
      (↥(B' ⊔ (A ⊓ B)) ⧸ ((B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B)))) := by
  letI : ((A' ⊔ (A ⊓ B')).subgroupOf (A' ⊔ (A ⊓ B))).Normal :=
    zassenhaus_normal_left hA' hNA hB' hNB
  letI : ((B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B))).Normal :=
    zassenhaus_normal_right hA' hNA hB' hNB
  letI : (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B)).Normal :=
    SchreierRefinement.normal_inf_sup_inf hA' hNA hB' hNB
  letI : (((B' ⊓ A) ⊔ (B ⊓ A')).subgroupOf (B ⊓ A)).Normal :=
    SchreierRefinement.normal_inf_sup_inf hB' hNB hA' hNA
  letI : ((B' ⊔ (B ⊓ A')).subgroupOf (B' ⊔ (B ⊓ A))).Normal :=
    SchreierRefinement.normal_sup_inf_of_normal hB' hNB hA' hNA
  have e1 := (SchreierRefinement.zassenhausCenterEquiv hA' hNA hB' hNB).symm
  have e2 : (↥(A ⊓ B) ⧸ (((A' ⊓ B) ⊔ (A ⊓ B')).subgroupOf (A ⊓ B))) ≃*
      (↥(B ⊓ A) ⧸ (((B' ⊓ A) ⊔ (B ⊓ A')).subgroupOf (B ⊓ A))) :=
    SchreierRefinement.quotientCongrSubgroup (inf_comm A B)
      (by rw [sup_comm, inf_comm A' B, inf_comm A B'])
  have e3 := SchreierRefinement.zassenhausCenterEquiv hB' hNB hA' hNA
  have e4 : (↥(B' ⊔ (B ⊓ A)) ⧸ ((B' ⊔ (B ⊓ A')).subgroupOf (B' ⊔ (B ⊓ A)))) ≃*
      (↥(B' ⊔ (A ⊓ B)) ⧸ ((B' ⊔ (A' ⊓ B)).subgroupOf (B' ⊔ (A ⊓ B)))) :=
    SchreierRefinement.quotientCongrSubgroup (by rw [inf_comm]) (by rw [inf_comm])
  exact ((e1.trans e2).trans e3).trans e4

/-- **Schreier's refinement theorem**: any two subnormal series `A` (of length `m`) and `B`
(of length `n`) of a group `G` from `⊥` to `⊤` admit subnormal refinements `A'` and `B'`
of the same length `L = m * n` (meaning `A` embeds monotonically into `A'` and `B` into `B'`)
such that there is a permutation `σ : Equiv.Perm (Fin L)` with pairwise isomorphic quotient
factors `A' (k.succ) / A' (k.castSucc) ≃* B' ((σ k).succ) / B' ((σ k).castSucc)`. -/
theorem schreier_refinement {m n : ℕ}
    (A : Fin (m + 1) → Subgroup G)
    (hA0 : A 0 = ⊥) (hAm : A (Fin.last m) = ⊤)
    (hA_le : ∀ i : Fin m, A i.castSucc ≤ A i.succ)
    (hA_norm : ∀ i : Fin m, ((A i.castSucc).subgroupOf (A i.succ)).Normal)
    (B : Fin (n + 1) → Subgroup G)
    (hB0 : B 0 = ⊥) (hBn : B (Fin.last n) = ⊤)
    (hB_le : ∀ j : Fin n, B j.castSucc ≤ B j.succ)
    (hB_norm : ∀ j : Fin n, ((B j.castSucc).subgroupOf (B j.succ)).Normal) :
    ∃ (L : ℕ) (A' B' : Fin (L + 1) → Subgroup G)
      (hA'_norm : ∀ k : Fin L, ((A' k.castSucc).subgroupOf (A' k.succ)).Normal)
      (hB'_norm : ∀ k : Fin L, ((B' k.castSucc).subgroupOf (B' k.succ)).Normal),
      A' 0 = ⊥ ∧ A' (Fin.last L) = ⊤ ∧ (∀ k : Fin L, A' k.castSucc ≤ A' k.succ) ∧
      B' 0 = ⊥ ∧ B' (Fin.last L) = ⊤ ∧ (∀ k : Fin L, B' k.castSucc ≤ B' k.succ) ∧
      (∃ fA : Fin (m + 1) → Fin (L + 1), Monotone fA ∧ ∀ i, A' (fA i) = A i) ∧
      (∃ fB : Fin (n + 1) → Fin (L + 1), Monotone fB ∧ ∀ j, B' (fB j) = B j) ∧
      ∃ σ : Equiv.Perm (Fin L), ∀ k : Fin L,
        letI := hA'_norm k
        letI := hB'_norm (σ k)
        Nonempty ((↥(A' k.succ) ⧸ (A' k.castSucc).subgroupOf (A' k.succ)) ≃*
          (↥(B' (σ k).succ) ⧸ (B' (σ k).castSucc).subgroupOf (B' (σ k).succ))) := by
  let L : ℕ := m * n
  let A' : Fin (L + 1) → Subgroup G := SchreierRefinement.refineSeries A B
  let B'raw : Fin (n * m + 1) → Subgroup G := SchreierRefinement.refineSeries B A
  let B' : Fin (L + 1) → Subgroup G := fun k => B'raw (k.cast (by rw [Nat.mul_comm]))
  have hA'_le : ∀ k : Fin L, A' k.castSucc ≤ A' k.succ := by
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    dsimp only [A']
    rw [SchreierRefinement.refineSeries_castSucc,
      SchreierRefinement.refineSeries_succ A B hA_le hB0 hBn hAm]
    exact sup_le_sup_left (inf_le_inf_left _ (hB_le j)) _
  have hA'_norm : ∀ k : Fin L, ((A' k.castSucc).subgroupOf (A' k.succ)).Normal := by
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hc := SchreierRefinement.refineSeries_castSucc A B i j
    have hs := SchreierRefinement.refineSeries_succ A B hA_le hB0 hBn hAm i j
    dsimp only [A']
    rw [hc, Subgroup.normal_subgroupOf_iff_le_normalizer (by rw [hs]; exact sup_le_sup_left (inf_le_inf_left _ (hB_le j)) _), hs]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer
      (sup_le_sup_left (inf_le_inf_left _ (hB_le j)) _)).mp
      (zassenhaus_normal_left (hA_le i) (hA_norm i) (hB_le j) (hB_norm j))
  have hB'_le : ∀ k : Fin L, B' k.castSucc ≤ B' k.succ := by
    intro k
    have h1 : B' k.castSucc = B'raw (k.cast (Nat.mul_comm m n)).castSucc := rfl
    have h2 : B' k.succ = B'raw (k.cast (Nat.mul_comm m n)).succ := rfl
    rw [h1, h2]
    obtain ⟨⟨j, i⟩, hji⟩ := finProdFinEquiv.surjective (k.cast (Nat.mul_comm m n))
    dsimp only [B'raw]
    rw [← hji, SchreierRefinement.refineSeries_castSucc,
      SchreierRefinement.refineSeries_succ B A hB_le hA0 hAm hBn]
    exact sup_le_sup_left (inf_le_inf_left _ (hA_le i)) _
  have hB'_norm : ∀ k : Fin L, ((B' k.castSucc).subgroupOf (B' k.succ)).Normal := by
    intro k
    have h1 : B' k.castSucc = B'raw (k.cast (Nat.mul_comm m n)).castSucc := rfl
    have h2 : B' k.succ = B'raw (k.cast (Nat.mul_comm m n)).succ := rfl
    obtain ⟨⟨j, i⟩, hji⟩ := finProdFinEquiv.surjective (k.cast (Nat.mul_comm m n))
    have hc : B' k.castSucc = B j.castSucc ⊔ (B j.succ ⊓ A i.castSucc) := by
      rw [h1, ← hji]; exact SchreierRefinement.refineSeries_castSucc B A j i
    have hs : B' k.succ = B j.castSucc ⊔ (B j.succ ⊓ A i.succ) := by
      rw [h2, ← hji]; exact SchreierRefinement.refineSeries_succ B A hB_le hA0 hAm hBn j i
    rw [hc, Subgroup.normal_subgroupOf_iff_le_normalizer (by rw [hs]; exact sup_le_sup_left (inf_le_inf_left _ (hA_le i)) _), hs]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer
      (sup_le_sup_left (inf_le_inf_left _ (hA_le i)) _)).mp
      (zassenhaus_normal_left (hB_le j) (hB_norm j) (hA_le i) (hA_norm i))
  have hbot_eq_top_of_zero : ∀ {p : ℕ} (X : Fin (p + 1) → Subgroup G),
      X 0 = ⊥ → X (Fin.last p) = ⊤ → p = 0 → (⊥ : Subgroup G) = ⊤ := by
    intro p X h0 hp h0p
    subst h0p
    exact h0.symm.trans hp
  have hA'0 : A' 0 = ⊥ := by
    by_cases hL : 0 < m * n
    · have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hL; omega
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hL; omega
      have h0eq : (0 : Fin (L + 1)) = (finProdFinEquiv ((⟨0, hm⟩ : Fin m), (⟨0, hn⟩ : Fin n))).castSucc := by
        ext
        simp [finProdFinEquiv]
      rw [h0eq]
      change SchreierRefinement.refineSeries A B _ = ⊥
      rw [SchreierRefinement.refineSeries_castSucc]
      have hA0' : A (⟨0, hm⟩ : Fin m).castSucc = ⊥ := by
        have : (⟨0, hm⟩ : Fin m).castSucc = 0 := by ext; rfl
        rw [this, hA0]
      have hB0' : B (⟨0, hn⟩ : Fin n).castSucc = ⊥ := by
        have : (⟨0, hn⟩ : Fin n).castSucc = 0 := by ext; rfl
        rw [this, hB0]
      rw [hA0', hB0', inf_bot_eq, sup_bot_eq]
    · simp only [A', SchreierRefinement.refineSeries, Fin.val_zero, hL, ↓reduceDIte]
      rcases Nat.mul_eq_zero.mp (by omega : m * n = 0) with rfl | rfl
      · exact (hbot_eq_top_of_zero A hA0 hAm rfl).symm
      · exact (hbot_eq_top_of_zero B hB0 hBn rfl).symm
  have hA'last : A' (Fin.last L) = ⊤ := by
    simp [A', SchreierRefinement.refineSeries, L]
  have hB'0 : B' 0 = ⊥ := by
    by_cases hL : 0 < n * m
    · have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hL; omega
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hL; omega
      have h0eq : ((0 : Fin (L + 1)).cast (by rw [Nat.mul_comm])) =
          (finProdFinEquiv ((⟨0, hn⟩ : Fin n), (⟨0, hm⟩ : Fin m))).castSucc := by
        ext
        simp [finProdFinEquiv]
      change B'raw ((0 : Fin (L + 1)).cast (by rw [Nat.mul_comm])) = ⊥
      rw [h0eq]
      change SchreierRefinement.refineSeries B A _ = ⊥
      rw [SchreierRefinement.refineSeries_castSucc]
      have hB0' : B (⟨0, hn⟩ : Fin n).castSucc = ⊥ := by
        have : (⟨0, hn⟩ : Fin n).castSucc = 0 := by ext; rfl
        rw [this, hB0]
      have hA0' : A (⟨0, hm⟩ : Fin m).castSucc = ⊥ := by
        have : (⟨0, hm⟩ : Fin m).castSucc = 0 := by ext; rfl
        rw [this, hA0]
      rw [hB0', hA0', inf_bot_eq, sup_bot_eq]
    · simp only [B', B'raw, SchreierRefinement.refineSeries, Fin.val_cast, Fin.val_zero, hL,
        ↓reduceDIte]
      rcases Nat.mul_eq_zero.mp (by omega : n * m = 0) with rfl | rfl
      · exact (hbot_eq_top_of_zero B hB0 hBn rfl).symm
      · exact (hbot_eq_top_of_zero A hA0 hAm rfl).symm
  have hB'last : B' (Fin.last L) = ⊤ := by
    simp [B', B'raw, SchreierRefinement.refineSeries, L, Nat.mul_comm]
  have hfA : ∃ fA : Fin (m + 1) → Fin (L + 1), Monotone fA ∧ ∀ i, A' (fA i) = A i := by
    refine ⟨fun i => ⟨i.val * n, by
        have : i.val ≤ m := Nat.le_of_lt_succ i.isLt
        have : i.val * n ≤ m * n := Nat.mul_le_mul_right n this
        omega⟩, ?_, ?_⟩
    · intro i₁ i₂ hle
      exact Nat.mul_le_mul_right n hle
    · intro i
      by_cases hi : i.val < m
      · by_cases hn : 0 < n
        · let i' : Fin m := ⟨i.val, hi⟩
          let j0 : Fin n := ⟨0, hn⟩
          have heq : (⟨i.val * n, by
              have : i.val ≤ m := Nat.le_of_lt_succ i.isLt
              have : i.val * n ≤ m * n := Nat.mul_le_mul_right n this
              omega⟩ : Fin (L + 1)) = (finProdFinEquiv (i', j0)).castSucc := by
            ext
            simp [finProdFinEquiv, i', j0, mul_comm]
          dsimp only [A']
          rw [heq, SchreierRefinement.refineSeries_castSucc]
          have hj0 : j0.castSucc = 0 := by ext; rfl
          have hi' : i'.castSucc = i := by ext; rfl
          rw [hj0, hB0, inf_bot_eq, sup_bot_eq, hi']
        · have hn0 : n = 0 := by omega
          have htriv : (⊥ : Subgroup G) = ⊤ := hbot_eq_top_of_zero B hB0 hBn hn0
          simp only [A', SchreierRefinement.refineSeries, hn0, mul_zero, lt_self_iff_false, ↓reduceDIte]
          exact (eq_top_iff.mpr (htriv ▸ bot_le)).symm
      · have hi_eq : i.val = m := by omega
        have hnotlt : ¬ i.val * n < m * n := by rw [hi_eq]; exact lt_irrefl _
        dsimp only [A', SchreierRefinement.refineSeries]
        rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
        have : i = Fin.last m := Fin.ext hi_eq
        rw [this, hAm]
  have hfB : ∃ fB : Fin (n + 1) → Fin (L + 1), Monotone fB ∧ ∀ j, B' (fB j) = B j := by
    refine ⟨fun j => ⟨j.val * m, by
        have : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        have : j.val * m ≤ n * m := Nat.mul_le_mul_right m this
        rw [Nat.mul_comm n m] at this
        omega⟩, ?_, ?_⟩
    · intro j₁ j₂ hle
      exact Nat.mul_le_mul_right m hle
    · intro j
      by_cases hj : j.val < n
      · by_cases hm : 0 < m
        · let j' : Fin n := ⟨j.val, hj⟩
          let i0 : Fin m := ⟨0, hm⟩
          have heq : ((⟨j.val * m, by
              have : j.val ≤ n := Nat.le_of_lt_succ j.isLt
              have : j.val * m ≤ n * m := Nat.mul_le_mul_right m this
              rw [Nat.mul_comm n m] at this
              omega⟩ : Fin (L + 1)).cast (by rw [Nat.mul_comm])) =
              (finProdFinEquiv (j', i0)).castSucc := by
            ext
            simp [finProdFinEquiv, j', i0, mul_comm]
          change SchreierRefinement.refineSeries B A _ = B j
          rw [heq, SchreierRefinement.refineSeries_castSucc]
          have hi0 : i0.castSucc = 0 := by ext; rfl
          have hj' : j'.castSucc = j := by ext; rfl
          rw [hi0, hA0, inf_bot_eq, sup_bot_eq, hj']
        · have hm0 : m = 0 := by omega
          have htriv : (⊥ : Subgroup G) = ⊤ := hbot_eq_top_of_zero A hA0 hAm hm0
          simp only [B', B'raw, SchreierRefinement.refineSeries, Fin.val_cast, hm0, mul_zero,
            lt_self_iff_false, ↓reduceDIte]
          exact (eq_top_iff.mpr (htriv ▸ bot_le)).symm
      · have hj_eq : j.val = n := by omega
        have hnotlt : ¬ j.val * m < n * m := by rw [hj_eq]; exact lt_irrefl _
        dsimp only [B', B'raw, SchreierRefinement.refineSeries]
        simp only [Fin.val_cast]
        rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
        have : j = Fin.last n := Fin.ext hj_eq
        rw [this, hBn]
  let σ : Equiv.Perm (Fin L) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin n)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))))
  refine ⟨L, A', B', hA'_norm, hB'_norm, hA'0, hA'last, hA'_le, hB'0, hB'last, hB'_le,
    hfA, hfB, σ, fun k => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hσ_cast : (σ (finProdFinEquiv (i, j))).cast (Nat.mul_comm m n) = finProdFinEquiv (j, i) := by
    ext
    simp [σ, finCongr]
  have hA'_c : A' (finProdFinEquiv (i, j)).castSucc = A i.castSucc ⊔ (A i.succ ⊓ B j.castSucc) :=
    SchreierRefinement.refineSeries_castSucc A B i j
  have hA'_s : A' (finProdFinEquiv (i, j)).succ = A i.castSucc ⊔ (A i.succ ⊓ B j.succ) :=
    SchreierRefinement.refineSeries_succ A B hA_le hB0 hBn hAm i j
  have hB'_c : B' (σ (finProdFinEquiv (i, j))).castSucc =
      B j.castSucc ⊔ (A i.castSucc ⊓ B j.succ) := by
    have h1 : B' (σ (finProdFinEquiv (i, j))).castSucc =
        B'raw ((σ (finProdFinEquiv (i, j))).cast (Nat.mul_comm m n)).castSucc := rfl
    rw [h1, hσ_cast]
    dsimp only [B'raw]
    rw [SchreierRefinement.refineSeries_castSucc, inf_comm]
  have hB'_s : B' (σ (finProdFinEquiv (i, j))).succ =
      B j.castSucc ⊔ (A i.succ ⊓ B j.succ) := by
    have h1 : B' (σ (finProdFinEquiv (i, j))).succ =
        B'raw ((σ (finProdFinEquiv (i, j))).cast (Nat.mul_comm m n)).succ := rfl
    rw [h1, hσ_cast]
    dsimp only [B'raw]
    rw [SchreierRefinement.refineSeries_succ B A hB_le hA0 hAm hBn, inf_comm]
  let _ := hA'_norm (finProdFinEquiv (i, j))
  let _ := hB'_norm (σ (finProdFinEquiv (i, j)))
  let _ : ((A i.castSucc ⊔ (A i.succ ⊓ B j.castSucc)).subgroupOf
      (A i.castSucc ⊔ (A i.succ ⊓ B j.succ))).Normal :=
    zassenhaus_normal_left (hA_le i) (hA_norm i) (hB_le j) (hB_norm j)
  let _ : ((B j.castSucc ⊔ (A i.castSucc ⊓ B j.succ)).subgroupOf
      (B j.castSucc ⊔ (A i.succ ⊓ B j.succ))).Normal :=
    zassenhaus_normal_right (hA_le i) (hA_norm i) (hB_le j) (hB_norm j)
  exact ⟨(SchreierRefinement.quotientCongrSubgroup hA'_s hA'_c).trans
    ((zassenhaus_butterfly (hA_le i) (hA_norm i) (hB_le j) (hB_norm j)).trans
      (SchreierRefinement.quotientCongrSubgroup hB'_s.symm hB'_c.symm))⟩

end Subgroup

end
