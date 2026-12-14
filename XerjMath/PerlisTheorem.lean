/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Perlis's Theorem (Gassmann Equivalence)

This file formalizes the group-theoretic core of Perlis's theorem (1977) on arithmetically
equivalent number fields, also known as Gassmann equivalence (1926).

Given a finite group `G` and two subgroups `H, H' ≤ G`, the following three conditions are
proved equivalent:

1. **Equal permutation characters**: For every `g ∈ G`, the induced permutation action of `g`
   on the left cosets `G ⧸ H` and `G ⧸ H'` has the same number of fixed points:
   `#{x ∈ G ⧸ H | g • x = x} = #{x ∈ G ⧸ H' | g • x = x}`.
2. **Equal conjugacy-class intersections**: For every `g ∈ G`, `H` and `H'` intersect the
   conjugacy class of `g` in the same number of elements:
   `#{h ∈ H | IsConj g h} = #{h' ∈ H' | IsConj g h'}`.
3. **Equal cycle/orbit-size multisets**: For every `g ∈ G`, the multiset of orbit sizes of the
   cyclic subgroup `⟨g⟩` acting on `G ⧸ H` equals the multiset of orbit sizes of `⟨g⟩` acting
   on `G ⧸ H'` (which in the Galois-theoretic setting corresponds to identical prime-ideal
   splitting types / Frobenius cycle decompositions).
-/

@[expose] public section

namespace PerlisTheorem

open Classical

section ConjugacyAndFixedPoints

open scoped Pointwise

private lemma smul_mk_eq_mk_iff {G : Type*} [Group G] (H : Subgroup G) (g a : G) :
    g • (a : G ⧸ H) = (a : G ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  change (QuotientGroup.mk (g * a) : G ⧸ H) = QuotientGroup.mk a ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro h
    have h' : (a⁻¹ * g * a)⁻¹ ∈ H := by
      simpa [mul_assoc] using h
    simpa using H.inv_mem h'
  · intro h
    have h' : (a⁻¹ * g * a)⁻¹ ∈ H := H.inv_mem h
    simpa [mul_assoc] using h'

private lemma card_conj_preimage_eq_centralizer {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (g y : G) (hy : IsConj g y) :
    Fintype.card {a : G // a⁻¹ * g * a = y} = Fintype.card (Subgroup.centralizer ({g} : Set G)) := by
  rw [isConj_iff] at hy
  obtain ⟨c, hc⟩ := hy
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨a, ha⟩ => ⟨a * c, ?_⟩
      invFun := fun ⟨b, hb⟩ => ⟨b * c⁻¹, ?_⟩
      left_inv := fun ⟨a, _⟩ => by ext; simp
      right_inv := fun ⟨b, _⟩ => by ext; simp }
  · rw [Subgroup.mem_centralizer_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    rw [hz]
    have h1 : a⁻¹ * g * a = c * g * c⁻¹ := ha.trans hc.symm
    have h2 : g * (a * c) = (a * c) * g := by
      calc g * (a * c) = a * (a⁻¹ * g * a) * c := by group
        _ = a * (c * g * c⁻¹) * c := by rw [h1]
        _ = (a * c) * g := by group
    exact h2
  · rw [Subgroup.mem_centralizer_iff] at hb
    have hbg : b * g = g * b := (hb g (Set.mem_singleton g)).symm
    have h1 : (b * c⁻¹)⁻¹ * g * (b * c⁻¹) = c * b⁻¹ * g * b * c⁻¹ := by group
    rw [h1]
    have h2 : b⁻¹ * g * b = g := by
      calc b⁻¹ * g * b = b⁻¹ * (g * b) := by rw [mul_assoc]
        _ = b⁻¹ * (b * g) := by rw [hbg]
        _ = g := by group
    calc c * b⁻¹ * g * b * c⁻¹ = c * (b⁻¹ * g * b) * c⁻¹ := by group
      _ = c * g * c⁻¹ := by rw [h2]
      _ = y := hc

private lemma card_mul_fix_eq_card_conj {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (g : G) :
    Fintype.card H * Fintype.card {x : G ⧸ H // g • x = x} =
      Fintype.card (Subgroup.centralizer ({g} : Set G)) *
        Fintype.card {h : H // IsConj g (h : G)} := by
  classical
  -- Count `{a : G // a⁻¹ * g * a ∈ H}` in two ways.
  have h_lhs : Fintype.card {a : G // a⁻¹ * g * a ∈ H} =
      Fintype.card H * Fintype.card {x : G ⧸ H // g • x = x} := by
    have h_fib : ∀ x : {x : G ⧸ H // g • x = x},
        Fintype.card {a : {a : G // a⁻¹ * g * a ∈ H} //
          (QuotientGroup.mk a.1 : G ⧸ H) = x.1} = Fintype.card H := by
      rintro ⟨x, hx⟩
      induction x using QuotientGroup.induction_on with
      | H a₀ =>
        have ha₀ : a₀⁻¹ * g * a₀ ∈ H := (smul_mk_eq_mk_iff H g a₀).mp hx
        refine Fintype.card_congr ?_
        refine
          { toFun := fun ⟨⟨a, ha⟩, hmk⟩ => ⟨a₀⁻¹ * a, by
              have hq : a⁻¹ * a₀ ∈ H := QuotientGroup.eq.mp hmk
              simpa [mul_inv_rev] using H.inv_mem hq⟩
            invFun := fun ⟨h, hh⟩ => ⟨⟨a₀ * h, ?_⟩, ?_⟩
            left_inv := fun ⟨⟨a, _⟩, _⟩ => by ext; simp
            right_inv := fun ⟨h, _⟩ => by ext; simp }
        · have : (a₀ * h)⁻¹ * g * (a₀ * h) = h⁻¹ * (a₀⁻¹ * g * a₀) * h := by group
          rw [this]
          exact H.mul_mem (H.mul_mem (H.inv_mem hh) ha₀) hh
        · rw [QuotientGroup.eq]
          simpa [mul_inv_rev] using H.inv_mem hh
    have h_sig := Fintype.card_sigma (α := fun x : {x : G ⧸ H // g • x = x} =>
      {a : {a : G // a⁻¹ * g * a ∈ H} // (QuotientGroup.mk a.1 : G ⧸ H) = x.1})
    have h_equiv : Fintype.card {a : G // a⁻¹ * g * a ∈ H} =
        Fintype.card (Σ x : {x : G ⧸ H // g • x = x},
          {a : {a : G // a⁻¹ * g * a ∈ H} // (QuotientGroup.mk a.1 : G ⧸ H) = x.1}) := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun a => ⟨⟨(QuotientGroup.mk a.1 : G ⧸ H),
            (smul_mk_eq_mk_iff H g a.1).mpr a.2⟩, ⟨a, rfl⟩⟩
          invFun := fun ⟨_, a, _⟩ => a
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨x, hx⟩, ⟨a, hmk⟩⟩ => by dsimp at hmk; subst hmk; rfl }
    rw [h_equiv, h_sig]
    simp_rw [h_fib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h_rhs : Fintype.card {a : G // a⁻¹ * g * a ∈ H} =
      Fintype.card (Subgroup.centralizer ({g} : Set G)) *
        Fintype.card {h : H // IsConj g (h : G)} := by
    have h_equiv : Fintype.card {a : G // a⁻¹ * g * a ∈ H} =
        Fintype.card (Σ h : {h : H // IsConj g (h : G)},
          {a : G // a⁻¹ * g * a = (h.1 : G)}) := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨a, ha⟩ =>
            ⟨⟨⟨a⁻¹ * g * a, ha⟩, isConj_iff.mpr ⟨a⁻¹, by group⟩⟩, ⟨a, rfl⟩⟩
          invFun := fun ⟨⟨h, _⟩, ⟨a, ha⟩⟩ => ⟨a, ha ▸ h.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨⟨y, hy⟩, hconj⟩, ⟨a, ha⟩⟩ => by dsimp at ha; subst ha; rfl }
    rw [h_equiv, Fintype.card_sigma]
    have h_fib : ∀ h : {h : H // IsConj g (h : G)},
        Fintype.card {a : G // a⁻¹ * g * a = (h.1 : G)} =
          Fintype.card (Subgroup.centralizer ({g} : Set G)) :=
      fun h => card_conj_preimage_eq_centralizer g h.1 h.2
    simp_rw [h_fib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact h_lhs.symm.trans h_rhs

private lemma card_subgroup_eq_sum_conj_div {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) :
    (Fintype.card H : ℚ) =
      ∑ g : G, (Fintype.card {h : H // IsConj g (h : G)} : ℚ) /
        Fintype.card {a : G // IsConj g a} := by
  have h_lhs : ∀ h : H, (∑ g : G, if IsConj g (h : G) then
      ((1 : ℚ) / Fintype.card {a : G // IsConj g a}) else 0) = 1 := by
    intro h
    have h_eq : ∀ g : G, IsConj g (h : G) →
        Fintype.card {a : G // IsConj g a} = Fintype.card {a : G // IsConj (h : G) a} := by
      intro g hgh
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun a =>
        ⟨fun hga => hgh.symm.trans hga, fun hha => hgh.trans hha⟩)
    calc ∑ g : G, (if IsConj g (h : G) then (1 : ℚ) / Fintype.card {a : G // IsConj g a} else 0)
        = ∑ g : G, (if IsConj g (h : G) then (1 : ℚ) / Fintype.card {a : G // IsConj (h : G) a} else 0) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            split_ifs with hgh
            · rw [h_eq g hgh]
            · rfl
      _ = (Fintype.card {g : G // IsConj (h : G) g} : ℚ) *
            ((1 : ℚ) / Fintype.card {a : G // IsConj (h : G) a}) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 2
            rw [Fintype.card_subtype]
            congr 1
            ext g
            simp only [isConj_comm]
      _ = 1 := by
            have : Nonempty {a : G // IsConj (h : G) a} := ⟨⟨h, IsConj.refl _⟩⟩
            have hpos : (0 : ℚ) < Fintype.card {a : G // IsConj (h : G) a} := by
              exact_mod_cast Fintype.card_pos (α := {a : G // IsConj (h : G) a})
            exact mul_one_div_cancel hpos.ne'
  calc (Fintype.card H : ℚ)
      = ∑ _h : H, (1 : ℚ) := by simp
    _ = ∑ h : H, ∑ g : G, if IsConj g (h : G) then
          ((1 : ℚ) / Fintype.card {a : G // IsConj g a}) else 0 := by
          refine Finset.sum_congr rfl fun h _ => (h_lhs h).symm
    _ = ∑ g : G, ∑ h : H, if IsConj g (h : G) then
          ((1 : ℚ) / Fintype.card {a : G // IsConj g a}) else 0 := Finset.sum_comm
    _ = ∑ g : G, (Fintype.card {h : H // IsConj g (h : G)} : ℚ) /
          Fintype.card {a : G // IsConj g a} := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div,
            ← Fintype.card_subtype]

/-- **Gassmann-Perlis equivalence (character vs. conjugacy-class intersection)**:
For subgroups `H, H'` of a finite group `G`, the induced permutation actions on `G ⧸ H` and
`G ⧸ H'` have the same fixed-point counts for every `g ∈ G` if and only if `H` and `H'` have
the same intersection cardinality with every conjugacy class of `G`. -/
theorem card_fix_eq_iff_card_conj_eq {G : Type*} [Group G] [Fintype G]
    (H H' : Subgroup G) :
    (∀ g : G, Fintype.card {x : G ⧸ H // g • x = x} =
        Fintype.card {x : G ⧸ H' // g • x = x}) ↔
      (∀ g : G, Fintype.card {h : H // IsConj g (h : G)} =
        Fintype.card {h' : H' // IsConj g (h' : G)}) := by
  classical
  constructor
  · intro hfix g
    have h1 : Fintype.card {x : G ⧸ H // (1 : G) • x = x} =
        Fintype.card {x : G ⧸ H' // (1 : G) • x = x} := hfix 1
    have hquot : Fintype.card (G ⧸ H) = Fintype.card (G ⧸ H') := by
      have e1 : Fintype.card {x : G ⧸ H // (1 : G) • x = x} = Fintype.card (G ⧸ H) :=
        Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, one_smul G x⟩,
          fun _ => rfl, fun _ => rfl⟩
      have e2 : Fintype.card {x : G ⧸ H' // (1 : G) • x = x} = Fintype.card (G ⧸ H') :=
        Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, one_smul G x⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [← e1, h1, e2]
    have hH : Fintype.card H = Fintype.card H' := by
      have lag1 := Subgroup.card_mul_index H
      have lag2 := Subgroup.card_mul_index H'
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at lag1 lag2
      have hpos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
      nlinarith
    have eq1 := card_mul_fix_eq_card_conj H g
    have eq2 := card_mul_fix_eq_card_conj H' g
    have hcent_pos : 0 < Fintype.card (Subgroup.centralizer ({g} : Set G)) := Fintype.card_pos
    rw [hH, hfix g] at eq1
    nlinarith
  · intro hconj g
    have hH_q : (Fintype.card H : ℚ) = Fintype.card H' := by
      rw [card_subgroup_eq_sum_conj_div H, card_subgroup_eq_sum_conj_div H']
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [hconj g']
    have hH : Fintype.card H = Fintype.card H' := by exact_mod_cast hH_q
    have eq1 := card_mul_fix_eq_card_conj H g
    have eq2 := card_mul_fix_eq_card_conj H' g
    have hH_pos : 0 < Fintype.card H := Fintype.card_pos
    rw [hH, hconj g] at eq1
    nlinarith

end ConjugacyAndFixedPoints

section CycleMultiset

/-- The multiset of orbit sizes for the action of a finite group `C` on a finite type `X`. -/
noncomputable def orbitSizeMultiset (C X : Type*) [Group C] [Fintype C] [Fintype X]
    [MulAction C X] : Multiset ℕ :=
  letI := Classical.decEq (Quotient (MulAction.orbitRel C X))
  (Finset.univ : Finset (Quotient (MulAction.orbitRel C X))).val.map fun q =>
    Quotient.liftOn q (fun x => Fintype.card (MulAction.orbit C x)) (fun x y h => by
      have : MulAction.orbit C x = MulAction.orbit C y :=
        MulAction.orbit_eq_iff.mpr h
      simp [this])

private lemma orbit_card_dvd_orderOf {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (g : G) (x : X) :
    Fintype.card (MulAction.orbit (Subgroup.zpowers g) x) ∣ orderOf g := by
  have h_orb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Subgroup.zpowers g) x
  have h_ord : Fintype.card (Subgroup.zpowers g) = orderOf g := Fintype.card_zpowers
  rw [h_ord] at h_orb
  exact ⟨Fintype.card (MulAction.stabilizer (Subgroup.zpowers g) x), h_orb.symm⟩

private lemma zpowers_smul_eq_self_iff_dvd {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (g : G) (x : X) (k : ℕ) :
    g ^ k • x = x ↔ Fintype.card (MulAction.orbit (Subgroup.zpowers g) x) ∣ k := by
  let d := Fintype.card (MulAction.orbit (Subgroup.zpowers g) x)
  have : Nonempty (MulAction.orbit (Subgroup.zpowers g) x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  have hd_pos : 0 < d := Fintype.card_pos (α := MulAction.orbit (Subgroup.zpowers g) x)
  have h_pow_mod : ∀ m : ℕ, (g ^ m • x = x) ↔ g ^ (m % d) • x = x := by
    intro m
    have hd_fix : g ^ d • x = x := by
      have : (MulAction.stabilizer (Subgroup.zpowers g) x).Normal :=
        { conj_mem := fun n hn k => by
            convert hn using 1
            ext
            obtain ⟨i, hi⟩ := k.2
            obtain ⟨j, hj⟩ := n.2
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
            rw [← hi, ← hj]
            simp only [← zpow_add, ← zpow_neg]
            congr 1
            ring }
      let Q := (Subgroup.zpowers g) ⧸ MulAction.stabilizer (Subgroup.zpowers g) x
      have hQ_card : Fintype.card Q = d := by
        have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Subgroup.zpowers g) x
        have h2 := Subgroup.card_mul_index (MulAction.stabilizer (Subgroup.zpowers g) x)
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card] at h2
        have hpos : 0 < Fintype.card (MulAction.stabilizer (Subgroup.zpowers g) x) := Fintype.card_pos
        dsimp [d]
        nlinarith
      let g_mem : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
      have hpow : (QuotientGroup.mk g_mem : Q) ^ d = 1 := by
        rw [← hQ_card, pow_card_eq_one]
      have hpow' : QuotientGroup.mk (g_mem ^ d) = (1 : Q) := by
        simpa using hpow
      rw [QuotientGroup.eq_one_iff] at hpow'
      change (g_mem ^ d : Subgroup.zpowers g).1 • x = x at hpow'
      simpa [g_mem] using hpow'
    have h_div : ∀ n : ℕ, g ^ n • x = g ^ (n % d) • x := by
      intro n
      have h1 : g ^ n = (g ^ d) ^ (n / d) * g ^ (n % d) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [h1, mul_smul]
      have hd_pow : ∀ q : ℕ, (g ^ d) ^ q • x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [pow_succ', mul_smul, ih, hd_fix]
      -- Wait: `(g^d)^(n/d) • (g^(n%d) • x)`: commute `g^d` and `g^(n%d)`!
      have hcomm : (g ^ d) ^ (n / d) * g ^ (n % d) = g ^ (n % d) * (g ^ d) ^ (n / d) := by
        rw [← pow_mul, ← pow_add, ← pow_add, add_comm]
      rw [← mul_smul, hcomm, mul_smul, hd_pow]
    rw [h_div m]
  constructor
  · intro hfix
    rw [h_pow_mod k] at hfix
    by_contra hndvd
    have hr_pos : 0 < k % d := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hr_lt : k % d < d := Nat.mod_lt k hd_pos
    have h_sub : ∀ y (hy : y ∈ MulAction.orbit (Subgroup.zpowers g) x),
        ∃ j : Fin (k % d), (⟨g ^ j.1 • x, ⟨⟨g ^ j.1, Subgroup.mem_zpowers_iff.mpr ⟨j.1, by simp⟩⟩, rfl⟩⟩ :
          MulAction.orbit (Subgroup.zpowers g) x) = ⟨y, hy⟩ := by
      intro y hy
      rw [MulAction.mem_orbit_iff] at hy
      obtain ⟨⟨a, ha⟩, rfl⟩ := hy
      rw [Subgroup.mem_zpowers_iff] at ha
      obtain ⟨n, rfl⟩ := ha
      have h_nat : ∃ m : ℕ, (g ^ n) • x = (g ^ m) • x := by
        have hord_pos : 0 < orderOf g := orderOf_pos g
        have h_ediv : n = (orderOf g : ℤ) * (n / (orderOf g : ℤ)) + n % (orderOf g : ℤ) :=
          (Int.mul_ediv_add_emod n (orderOf g)).symm
        have hz : g ^ n = g ^ (n % (orderOf g : ℤ)) := by
          conv_lhs => rw [h_ediv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
            one_zpow, one_mul]
        have hm_nonneg : 0 ≤ n % (orderOf g : ℤ) :=
          Int.emod_nonneg n (by exact_mod_cast hord_pos.ne')
        refine ⟨(n % (orderOf g : ℤ)).toNat, ?_⟩
        rw [hz, ← zpow_natCast, Int.toNat_of_nonneg hm_nonneg]
      obtain ⟨m, hm⟩ := h_nat
      have hm_mod : g ^ m • x = g ^ (m % (k % d)) • x := by
        have h1 : g ^ m = g ^ (m % (k % d)) * (g ^ (k % d)) ^ (m / (k % d)) := by
          rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]
        have hr_pow : ∀ q : ℕ, (g ^ (k % d)) ^ q • x = x := by
          intro q
          induction q with
          | zero => simp
          | succ q ih => rw [pow_succ', mul_smul, ih, hfix]
        rw [h1, mul_smul, hr_pow]
      refine ⟨⟨m % (k % d), Nat.mod_lt m hr_pos⟩, ?_⟩
      ext1; exact (hm.trans hm_mod).symm
    let f : Fin (k % d) → MulAction.orbit (Subgroup.zpowers g) x :=
      fun j => ⟨g ^ j.1 • x, ⟨⟨g ^ j.1, Subgroup.mem_zpowers_iff.mpr ⟨j.1, by simp⟩⟩, rfl⟩⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨j, hj⟩ := h_sub y hy
      exact ⟨j, hj⟩
    have hcard_le := Fintype.card_le_of_surjective f hf_surj
    rw [Fintype.card_fin] at hcard_le
    omega
  · rintro ⟨q, rfl⟩
    rw [h_pow_mod (d * q), Nat.mul_mod_right, pow_zero, one_smul]

private lemma card_fix_eq_sum_orbitSizeMultiset {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (g : G) (k : ℕ) (hk : 0 < k) :
    Fintype.card {x : X // g ^ k • x = x} =
      ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ k), d * (orbitSizeMultiset (Subgroup.zpowers g) X).count d := by
  classical
  -- Partition `{x : X // g ^ k • x = x}` by `Quotient (MulAction.orbitRel (Subgroup.zpowers g) X)`.
  let Q := Quotient (MulAction.orbitRel (Subgroup.zpowers g) X)
  let orbSize : Q → ℕ := fun q =>
    Quotient.liftOn q (fun x => Fintype.card (MulAction.orbit (Subgroup.zpowers g) x))
      (fun x y h => by simp [MulAction.orbit_eq_iff.mpr h])
  have h_part : Fintype.card {x : X // g ^ k • x = x} =
      ∑ q : Q, Fintype.card {x : X // g ^ k • x = x ∧
        (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) X) x) = q} := by
    have h_equiv : Fintype.card {x : X // g ^ k • x = x} =
        Fintype.card (Σ q : Q, {x : X // g ^ k • x = x ∧
          (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) X) x) = q}) := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨Quotient.mk _ x, ⟨x, hx, rfl⟩⟩
          invFun := fun ⟨_, x, hx, _⟩ => ⟨x, hx⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨q, x, hx, hq⟩ => by subst hq; rfl }
    rw [h_equiv, Fintype.card_sigma]
  have h_q_card : ∀ q : Q,
      Fintype.card {x : X // g ^ k • x = x ∧
        (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) X) x) = q} =
        if orbSize q ∣ k then orbSize q else 0 := by
    intro q
    induction q using Quotient.ind with
    | _ x₀ =>
      have : Nonempty (MulAction.orbit (Subgroup.zpowers g) x₀) :=
        ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
      split_ifs with hdvd
      · refine Fintype.card_congr ?_
        refine
          { toFun := fun ⟨x, _, hq⟩ => ⟨x, by
              have hx : MulAction.orbit (Subgroup.zpowers g) x = MulAction.orbit (Subgroup.zpowers g) x₀ :=
                MulAction.orbit_eq_iff.mpr (Quotient.exact hq)
              rw [← hx]; exact MulAction.mem_orbit_self x⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, ?_, Quotient.sound (MulAction.orbit_eq_iff.mp (MulAction.orbit_eq_iff.mpr hx))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have h_orb_eq : Fintype.card (MulAction.orbit (Subgroup.zpowers g) x) =
            Fintype.card (MulAction.orbit (Subgroup.zpowers g) x₀) := by
          have := MulAction.orbit_eq_iff.mpr hx
          simp [this]
        rw [zpowers_smul_eq_self_iff_dvd, h_orb_eq]
        exact hdvd
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨x, hfix, hq⟩ => ?_⟩
        have h_orb_eq : Fintype.card (MulAction.orbit (Subgroup.zpowers g) x) =
            Fintype.card (MulAction.orbit (Subgroup.zpowers g) x₀) := by
          have := MulAction.orbit_eq_iff.mpr (Quotient.exact hq)
          simp [this]
        rw [zpowers_smul_eq_self_iff_dvd, h_orb_eq] at hfix
        exact hdvd hfix
  rw [h_part]
  simp_rw [h_q_card]
  have h_pos_orb : ∀ q : Q, 0 < orbSize q := by
    intro q
    induction q using Quotient.ind with
    | _ x₀ =>
      have : Nonempty (MulAction.orbit (Subgroup.zpowers g) x₀) :=
        ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
      exact Fintype.card_pos (α := MulAction.orbit (Subgroup.zpowers g) x₀)
  have h_count : ∀ d : ℕ, (orbitSizeMultiset (Subgroup.zpowers g) X).count d =
      (Finset.univ.filter (fun q : Q => orbSize q = d)).card := by
    intro d
    dsimp [orbitSizeMultiset]
    rw [Multiset.count_map]
    change (Multiset.filter (fun q : Q => d = orbSize q) Finset.univ.val).card = _
    rw [← Finset.filter_val, Finset.card_def]
    congr 1
    ext q
    simp [eq_comm]
  calc ∑ q : Q, (if orbSize q ∣ k then orbSize q else 0)
      = ∑ q ∈ Finset.univ.filter (fun q : Q => orbSize q ∣ k), orbSize q := by
          rw [Finset.sum_filter]
    _ = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ k),
          ∑ q ∈ (Finset.univ.filter (fun q : Q => orbSize q ∣ k)).filter (fun q => orbSize q = d), orbSize q := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun q hq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨h_pos_orb q, Nat.le_of_dvd hk hq⟩, hq⟩) _
    _ = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ k),
          d * (orbitSizeMultiset (Subgroup.zpowers g) X).count d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          have hfilt : (Finset.univ.filter (fun q : Q => orbSize q ∣ k)).filter (fun q => orbSize q = d) =
              Finset.univ.filter (fun q : Q => orbSize q = d) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hd.2, h⟩⟩
          rw [hfilt, h_count d, Finset.sum_congr rfl (fun q hq => by
            simp only [Finset.mem_filter] at hq; exact hq.2)]
          simp [Finset.sum_const, mul_comm]

private lemma orbitSizeMultiset_count_zero {G Z : Type*} [Group G] [Fintype G]
    [Fintype Z] [MulAction G Z] (g : G) :
    (orbitSizeMultiset (Subgroup.zpowers g) Z).count 0 = 0 := by
  dsimp [orbitSizeMultiset]
  rw [Multiset.count_eq_zero]
  intro hmem
  rw [Multiset.mem_map] at hmem
  obtain ⟨q, _, hq⟩ := hmem
  induction q using Quotient.ind with
  | _ z =>
    have : Nonempty (MulAction.orbit (Subgroup.zpowers g) z) :=
      ⟨⟨z, MulAction.mem_orbit_self z⟩⟩
    exact (Fintype.card_pos (α := MulAction.orbit (Subgroup.zpowers g) z)).ne' hq

private lemma orbitSizeMultiset_eq_iff_card_fix_eq {G X Y : Type*} [Group G] [Fintype G]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction G Y] (g : G) :
    orbitSizeMultiset (Subgroup.zpowers g) X = orbitSizeMultiset (Subgroup.zpowers g) Y ↔
      ∀ k : ℕ, 0 < k →
        Fintype.card {x : X // g ^ k • x = x} = Fintype.card {y : Y // g ^ k • y = y} := by
  constructor
  · intro horb k hk
    rw [card_fix_eq_sum_orbitSizeMultiset g k hk, card_fix_eq_sum_orbitSizeMultiset g k hk, horb]
  · intro hfix
    rw [Multiset.ext]
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [orbitSizeMultiset_count_zero (Z := X) g, orbitSizeMultiset_count_zero (Z := Y) g]
    · induction d using Nat.strong_induction_on with
      | ind d ih =>
        have hsum := hfix d hd_pos
        rw [card_fix_eq_sum_orbitSizeMultiset g d hd_pos,
          card_fix_eq_sum_orbitSizeMultiset g d hd_pos] at hsum
        have hd_mem : d ∈ (Finset.Icc 1 d).filter (· ∣ d) := by
          simp [Nat.succ_le_of_lt hd_pos]
        rw [← Finset.add_sum_erase _ _ hd_mem, ← Finset.add_sum_erase _ _ hd_mem] at hsum
        have hrest : ∑ x ∈ ((Finset.Icc 1 d).filter (· ∣ d)).erase d,
              x * (orbitSizeMultiset (Subgroup.zpowers g) X).count x =
            ∑ x ∈ ((Finset.Icc 1 d).filter (· ∣ d)).erase d,
              x * (orbitSizeMultiset (Subgroup.zpowers g) Y).count x := by
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hm
          have hlt : m < d := lt_of_le_of_ne hm.2.1.2 hm.1
          rw [ih m hlt hm.2.1.1]
        rw [hrest] at hsum
        have hmul : d * (orbitSizeMultiset (Subgroup.zpowers g) X).count d =
            d * (orbitSizeMultiset (Subgroup.zpowers g) Y).count d := by omega
        exact Nat.eq_of_mul_eq_mul_left hd_pos hmul

/-- **Gassmann-Perlis equivalence (character vs. cycle/orbit-size multisets)**:
For subgroups `H, H'` of a finite group `G`, the induced permutation actions on `G ⧸ H` and
`G ⧸ H'` have the same fixed-point counts for every `g ∈ G` if and only if for every `g ∈ G`,
the cyclic subgroup `⟨g⟩` has the same multiset of orbit sizes on `G ⧸ H` and `G ⧸ H'`. -/
theorem card_fix_eq_iff_orbitSizeMultiset_eq {G : Type*} [Group G] [Fintype G]
    (H H' : Subgroup G) :
    (∀ g : G, Fintype.card {x : G ⧸ H // g • x = x} =
        Fintype.card {x : G ⧸ H' // g • x = x}) ↔
      (∀ g : G, orbitSizeMultiset (Subgroup.zpowers g) (G ⧸ H) =
        orbitSizeMultiset (Subgroup.zpowers g) (G ⧸ H')) := by
  constructor
  · intro hfix g
    rw [orbitSizeMultiset_eq_iff_card_fix_eq]
    intro k _
    convert hfix (g ^ k)
  · intro horb g
    have h1 := (orbitSizeMultiset_eq_iff_card_fix_eq (X := G ⧸ H) (Y := G ⧸ H') g).mp (horb g) 1 one_pos
    simpa only [pow_one] using h1

end CycleMultiset

section MainTheorem

/-- **Perlis's theorem (Gassmann equivalence)**:
For any finite group `G` and subgroups `H, H' ≤ G`, the following are equivalent:
1. For every `g ∈ G`, `g` fixes the same number of left cosets in `G ⧸ H` and `G ⧸ H'`.
2. For every `g ∈ G`, `H` and `H'` contain the same number of conjugates of `g`.
3. For every `g ∈ G`, the cyclic subgroup `⟨g⟩` has the same multiset of orbit sizes on
   `G ⧸ H` and `G ⧸ H'`. -/
theorem perlis_gassmann_tfae {G : Type*} [Group G] [Fintype G] (H H' : Subgroup G) :
    List.TFAE
      [ ∀ g : G, Fintype.card {x : G ⧸ H // g • x = x} =
          Fintype.card {x : G ⧸ H' // g • x = x},
        ∀ g : G, Fintype.card {h : H // IsConj g (h : G)} =
          Fintype.card {h' : H' // IsConj g (h' : G)},
        ∀ g : G, orbitSizeMultiset (Subgroup.zpowers g) (G ⧸ H) =
          orbitSizeMultiset (Subgroup.zpowers g) (G ⧸ H') ] := by
  tfae_have 1 ↔ 2 := card_fix_eq_iff_card_conj_eq H H'
  tfae_have 1 ↔ 3 := card_fix_eq_iff_orbitSizeMultiset_eq H H'
  tfae_finish

end MainTheorem

end PerlisTheorem
