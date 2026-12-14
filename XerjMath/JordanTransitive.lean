/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Tactic

/-!
# Jordan's Theorems on Multiply Transitive and Primitive Permutation Groups

This module formalizes Jordan's theorems on finite primitive permutation groups:
1. `jordan_swap_eq_top`: a primitive subgroup of `Equiv.Perm (Fin n)` containing a
   transposition is the full symmetric group.
2. `jordan_threeCycle_alternatingGroup_le`: a primitive subgroup of `Equiv.Perm (Fin n)`
   containing a 3-cycle contains the alternating group.
3. `isMultiplyPreprimitive_of_prime_cycle`: a primitive subgroup containing a `p`-cycle
   (`p` prime, `p < n`) is `(n - p + 1)`-primitive.
4. `jordan_prime_cycle_alternatingGroup_le`: Jordan's `p`-cycle theorem (1873): a
   primitive subgroup of `Equiv.Perm (Fin n)` containing a `p`-cycle for prime `p ≤ n - 3`
   contains `alternatingGroup (Fin n)`.
-/

public section

open MulAction SubMulAction Subgroup Equiv Equiv.Perm

namespace JordanTransitive

/-- Jordan's theorem for transpositions: a primitive subgroup of `Equiv.Perm (Fin n)`
containing a swap equals `⊤`. -/
theorem jordan_swap_eq_top {n : ℕ} {G : Subgroup (Perm (Fin n))}
    (hG : IsPreprimitive G (Fin n)) {g : Perm (Fin n)} (h2g : g.IsSwap) (hg : g ∈ G) :
    G = ⊤ :=
  subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG g h2g hg

/-- Jordan's theorem for 3-cycles: a primitive subgroup of `Equiv.Perm (Fin n)`
containing a 3-cycle contains `alternatingGroup (Fin n)`. -/
theorem jordan_threeCycle_alternatingGroup_le {n : ℕ} {G : Subgroup (Perm (Fin n))}
    (hG : IsPreprimitive G (Fin n)) {g : Perm (Fin n)} (h3g : g.IsThreeCycle) (hg : g ∈ G) :
    alternatingGroup (Fin n) ≤ G :=
  alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h3g hg

/-- A primitive subgroup of `Equiv.Perm α` containing a cycle of prime length `p < Nat.card α`
is `(Nat.card α - p + 1)`-primitive. -/
theorem isMultiplyPreprimitive_of_prime_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) {g : Perm α}
    (hg : g ∈ G) (hcyc : g.IsCycle) (hp : Nat.Prime g.supportFinset.card)
    (hlt : g.supportFinset.card < Nat.card α) :
    IsMultiplyPreprimitive G α (Nat.card α - g.supportFinset.card + 1) := by
  classical
  set p := g.supportFinset.card
  set s : Set α := (g.supportFinsetᶜ : Set α)
  have hsc : s.ncard + p = Nat.card α := by
    dsimp [p]
    rw [← Set.ncard_coe_finset g.supportFinset, add_comm]
    exact Set.ncard_add_ncard_compl (g.supportFinset : Set α)
  have hp_pos : 0 < p := hp.pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ Nat.card α - p + 1 by omega)
  have hsc' : s.ncard = m + 1 := by omega
  have hm_lt : m + 2 < Nat.card α := by
    have : 2 ≤ p := hp.two_le
    omega
  rw [hm]
  refine hG.isMultiplyPreprimitive hsc' hm_lt ?_
  have : IsPretransitive (fixingSubgroup G s) (ofFixingSubgroup G s) :=
    isPretransitive_of_isCycle_mem hcyc hg
  apply IsPreprimitive.of_prime_card
  convert hp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_eq : Finset.card (Finset.univ.filter fun x : α =>
      x ∈ ofFixingSubgroup G s) = g.supportFinset.card := by
    congr 1
    ext x
    simp [s, SubMulAction.mem_ofFixingSubgroup_iff, mem_supportFinset_iff]
  exact hcard_eq

/-- If two permutations `x` and `y` have supports intersecting in a single point `a`,
their commutator `x⁻¹ * y⁻¹ * x * y` is a 3-cycle. -/
theorem isThreeCycle_commutator_of_inter_support_eq_singleton {α : Type*}
    [Fintype α] [DecidableEq α] {x y : Perm α} {a : α}
    (hinter : x.supportFinset ∩ y.supportFinset = {a}) :
    (x⁻¹ * y⁻¹ * x * y).IsThreeCycle := by
  have ha_x : a ∈ x.supportFinset := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self a)).1
  have ha_y : a ∈ y.supportFinset := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self a)).2
  have hx_not_y : ∀ z ∈ x.supportFinset, z ≠ a → z ∉ y.supportFinset := by
    intro z hzx hza hzy
    have hmem : z ∈ x.supportFinset ∩ y.supportFinset := Finset.mem_inter.mpr ⟨hzx, hzy⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact hza hmem
  have hy_not_x : ∀ z ∈ y.supportFinset, z ≠ a → z ∉ x.supportFinset := by
    intro z hzy hza hzx
    have hmem : z ∈ x.supportFinset ∩ y.supportFinset := Finset.mem_inter.mpr ⟨hzx, hzy⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact hza hmem
  have hxa : x⁻¹ a ≠ a := by
    rw [mem_supportFinset_iff] at ha_x
    intro h; apply ha_x
    have h1 : x (x⁻¹ a) = x a := congrArg x h
    simpa using h1.symm
  have hya : y⁻¹ a ≠ a := by
    rw [mem_supportFinset_iff] at ha_y
    intro h; apply ha_y
    have h1 : y (y⁻¹ a) = y a := congrArg y h
    simpa using h1.symm
  have hx_inv_mem : x⁻¹ a ∈ x.supportFinset :=
    mem_supportFinset_iff.mpr (fun h => hxa (by simpa using h.symm))
  have hy_inv_mem : y⁻¹ a ∈ y.supportFinset :=
    mem_supportFinset_iff.mpr (fun h => hya (by simpa using h.symm))
  have hxy_ne : x⁻¹ a ≠ y⁻¹ a := by
    intro heq
    apply hx_not_y (x⁻¹ a) hx_inv_mem hxa
    rw [heq]
    exact hy_inv_mem
  have hsupp : (x⁻¹ * y⁻¹ * x * y).supportFinset = {a, x⁻¹ a, y⁻¹ a} := by
    ext z
    rw [mem_supportFinset_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    simp only [Perm.mul_apply]
    constructor
    · intro hz
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hza, hzx, hzy⟩
      by_cases hz_suppx : z ∈ x.supportFinset
      · have hzy_not : z ∉ y.supportFinset := hx_not_y z hz_suppx hza
        rw [notMem_supportFinset_iff] at hzy_not
        have hxz_mem : x z ∈ x.supportFinset := by
          rw [mem_supportFinset_iff]; intro h; apply mem_supportFinset_iff.mp hz_suppx
          exact x.injective (by simpa using h)
        have hxz_ne_a : x z ≠ a := fun h => hzx (by rw [← h]; simp)
        have hxz_not_y : x z ∉ y.supportFinset := hx_not_y (x z) hxz_mem hxz_ne_a
        have hxz_not_y' : y⁻¹ (x z) = x z := by
          rw [← notMem_supportFinset_iff, supportFinset_inv]; exact hxz_not_y
        apply hz
        rw [hzy_not, hxz_not_y']
        simp
      · by_cases hz_suppy : z ∈ y.supportFinset
        · have hzx_not : z ∉ x.supportFinset := hy_not_x z hz_suppy hza
          rw [notMem_supportFinset_iff] at hzx_not
          have hyz_mem : y z ∈ y.supportFinset := by
            rw [mem_supportFinset_iff]; intro h; apply mem_supportFinset_iff.mp hz_suppy
            exact y.injective (by simpa using h)
          have hyz_ne_a : y z ≠ a := fun h => hzy (by rw [← h]; simp)
          have hyz_not_x : y z ∉ x.supportFinset := hy_not_x (y z) hyz_mem hyz_ne_a
          rw [notMem_supportFinset_iff] at hyz_not_x
          apply hz
          rw [hyz_not_x]
          have : x⁻¹ z = z := by
            rw [← notMem_supportFinset_iff, supportFinset_inv]
            exact notMem_supportFinset_iff.mpr hzx_not
          simp [this]
        · rw [notMem_supportFinset_iff] at hz_suppx hz_suppy
          have hxinv : x⁻¹ z = z := by
            rw [← notMem_supportFinset_iff, supportFinset_inv]; exact notMem_supportFinset_iff.mpr hz_suppx
          have hyinv : y⁻¹ z = z := by
            rw [← notMem_supportFinset_iff, supportFinset_inv]; exact notMem_supportFinset_iff.mpr hz_suppy
          apply hz
          rw [hz_suppy, hz_suppx, hyinv, hxinv]
    · rintro (hza | hzx | hzy)
      · rw [hza]
        have hya_not_x : y a ∉ x.supportFinset := by
          apply hy_not_x (y a)
          · rw [mem_supportFinset_iff]; intro h; apply mem_supportFinset_iff.mp ha_y
            exact y.injective (by simpa using h)
          · exact mem_supportFinset_iff.mp ha_y
        rw [notMem_supportFinset_iff] at hya_not_x
        rw [hya_not_x]
        simpa using hxa
      · rw [hzx]
        have hxinv_not_y : x⁻¹ a ∉ y.supportFinset := hx_not_y (x⁻¹ a) hx_inv_mem hxa
        rw [notMem_supportFinset_iff] at hxinv_not_y
        rw [hxinv_not_y]
        have hxx : x (x⁻¹ a) = a := by simp
        rw [hxx]
        have hyinv_not_x : y⁻¹ a ∉ x.supportFinset := hy_not_x (y⁻¹ a) hy_inv_mem hya
        have hyinv_not_x' : x⁻¹ (y⁻¹ a) = y⁻¹ a := by
          rw [← notMem_supportFinset_iff, supportFinset_inv]; exact hyinv_not_x
        rw [hyinv_not_x']
        exact hxy_ne.symm
      · rw [hzy]
        have hxa_mem : x a ∈ x.supportFinset := by
          rw [mem_supportFinset_iff]; intro h; apply mem_supportFinset_iff.mp ha_x
          exact x.injective (by simpa using h)
        have hxa_ne_a : x a ≠ a := mem_supportFinset_iff.mp ha_x
        have hxa_not_y : x a ∉ y.supportFinset := hx_not_y (x a) hxa_mem hxa_ne_a
        have hxa_not_y' : y⁻¹ (x a) = x a := by
          rw [← notMem_supportFinset_iff, supportFinset_inv]; exact hxa_not_y
        simpa [hxa_not_y'] using hya.symm
  rw [← card_supportFinset_eq_three_iff, hsupp]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr hxy_ne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxa.symm, hya.symm⟩

/-- If `G` is 4-transitive on `α` with `7 ≤ Nat.card α` and contains a permutation `τ`
with `τ.supportFinset.card = 4`, then `G` contains a 3-cycle. -/
theorem exists_threeCycle_of_card_support_four {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (h4 : IsMultiplyPretransitive G α 4) (hcard : 7 ≤ Nat.card α)
    {τ : Perm α} (hτ : τ ∈ G) (hsupp : τ.supportFinset.card = 4) :
    ∃ c ∈ G, c.IsThreeCycle := by
  have hcompl : 3 ≤ τ.supportFinsetᶜ.card := by
    rw [Finset.card_compl, Fintype.card_eq_nat_card, hsupp]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < τ.supportFinset.card)
  let s' : Finset α := τ.supportFinset.erase a
  have hs'_sub : s' ⊆ τ.supportFinset := Finset.erase_subset a _
  have hs'_card : s'.card = 3 := by
    rw [Finset.card_erase_of_mem ha, hsupp]
  have ha_s' : a ∉ s' := Finset.notMem_erase a _
  have hs'_list := s'.equivFinOfCardEq hs'_card
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcompl
  have ht_list := t.equivFinOfCardEq ht_card
  let x : Fin 4 ↪ α :=
    { toFun := fun i => if hi : i = 0 then a else (hs'_list.symm ⟨i.val - 1, by omega⟩).1
      inj' := by
        intro i j hij
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi hj; rfl
        · simp only [hi, ↓reduceDIte, hj] at hij
          exfalso; exact absurd (hs'_list.symm ⟨j.val - 1, by omega⟩).2 (hij ▸ ha_s')
        · simp only [hi, ↓reduceDIte, hj] at hij
          exfalso; exact absurd (hij.symm ▸ (hs'_list.symm ⟨i.val - 1, by omega⟩).2) ha_s'
        · simp only [hi, ↓reduceDIte, hj] at hij
          have heq : (⟨i.val - 1, by omega⟩ : Fin 3) = ⟨j.val - 1, by omega⟩ :=
            hs'_list.symm.injective (Subtype.ext hij)
          ext; have := Fin.mk.inj heq; omega }
  let y : Fin 4 ↪ α :=
    { toFun := fun i => if hi : i = 0 then a else (ht_list.symm ⟨i.val - 1, by omega⟩).1
      inj' := by
        intro i j hij
        have ha_notin_t : a ∉ t := fun hat => (Finset.mem_compl.mp (ht_sub hat)) ha
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi hj; rfl
        · simp only [hi, ↓reduceDIte, hj] at hij
          exfalso; exact ha_notin_t (hij ▸ (ht_list.symm ⟨j.val - 1, by omega⟩).2)
        · simp only [hi, ↓reduceDIte, hj] at hij
          exfalso; exact ha_notin_t (hij.symm ▸ (ht_list.symm ⟨i.val - 1, by omega⟩).2)
        · simp only [hi, ↓reduceDIte, hj] at hij
          have heq : (⟨i.val - 1, by omega⟩ : Fin 3) = ⟨j.val - 1, by omega⟩ :=
            ht_list.symm.injective (Subtype.ext hij)
          ext; have := Fin.mk.inj heq; omega }
  obtain ⟨h, hh⟩ := h4.exists_smul_eq x y
  refine ⟨τ⁻¹ * (h * τ * h⁻¹)⁻¹ * τ * (h * τ * h⁻¹), ?_, ?_⟩
  · exact G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem hτ)
      (G.inv_mem (G.mul_mem (G.mul_mem h.2 hτ) (G.inv_mem h.2)))) hτ)
      (G.mul_mem (G.mul_mem h.2 hτ) (G.inv_mem h.2))
  · apply isThreeCycle_commutator_of_inter_support_eq_singleton (a := a)
    have hha : (h : Perm α) a = a := by
      have := DFunLike.congr_fun hh 0
      exact this
    have hh_img : ∀ b ∈ s', (h : Perm α) b ∈ t := by
      intro b hb
      let k := hs'_list ⟨b, hb⟩
      have h0 : (⟨k.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
        intro heq; have := congrArg Fin.val heq; simp at this
      have h_eq := DFunLike.congr_fun hh ⟨k.val + 1, by omega⟩
      have hx_eq : x ⟨k.val + 1, by omega⟩ = b := by
        change (if hi : (⟨k.val + 1, by omega⟩ : Fin 4) = 0 then a
          else (hs'_list.symm ⟨(⟨k.val + 1, by omega⟩ : Fin 4).val - 1, by omega⟩).1) = b
        simp only [h0, ↓reduceDIte]
        have : (⟨(⟨k.val + 1, by omega⟩ : Fin 4).val - 1, by omega⟩ : Fin 3) = k := by
          ext; simp
        rw [this]
        exact congrArg Subtype.val (hs'_list.symm_apply_apply ⟨b, hb⟩)
      have hy_eq : y ⟨k.val + 1, by omega⟩ ∈ t := by
        change (if hi : (⟨k.val + 1, by omega⟩ : Fin 4) = 0 then a
          else (ht_list.symm ⟨(⟨k.val + 1, by omega⟩ : Fin 4).val - 1, by omega⟩).1) ∈ t
        simp only [h0, ↓reduceDIte]
        exact (ht_list.symm _).2
      have hsmul : (h • x) ⟨k.val + 1, by omega⟩ = (h : Perm α) (x ⟨k.val + 1, by omega⟩) := rfl
      rw [hsmul, hx_eq] at h_eq
      rw [h_eq]
      exact hy_eq
    ext z
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz1, hz2⟩
      rw [mem_supportFinset_iff] at hz2
      have hinv_mem : (h : Perm α)⁻¹ z ∈ τ.supportFinset := by
        rw [mem_supportFinset_iff]
        intro heq
        apply hz2
        simp only [Perm.mul_apply, Subgroup.coe_inv]
        change (h : Perm α) (τ ((h : Perm α)⁻¹ z)) = z
        rw [heq]
        simp
      by_contra hne
      have hw_ne_a : (h : Perm α)⁻¹ z ≠ a := fun hwa => hne (by
        have := congrArg (h : Perm α) hwa
        simpa [hha] using this)
      have hw_s' : (h : Perm α)⁻¹ z ∈ s' := Finset.mem_erase.mpr ⟨hw_ne_a, hinv_mem⟩
      have hmem_t : z ∈ t := by
        simpa using hh_img ((h : Perm α)⁻¹ z) hw_s'
      exact (Finset.mem_compl.mp (ht_sub hmem_t)) hz1
    · rintro rfl
      refine ⟨ha, ?_⟩
      rw [mem_supportFinset_iff]
      intro heq
      apply mem_supportFinset_iff.mp ha
      have hha_inv : (h : Perm α)⁻¹ z = z := by
        have h1 : (h : Perm α)⁻¹ ((h : Perm α) z) = (h : Perm α)⁻¹ z :=
          congrArg ((h : Perm α)⁻¹ : Perm α) hha
        simpa using h1.symm
      simp only [Perm.mul_apply, Subgroup.coe_inv] at heq
      change (h : Perm α) (τ ((h : Perm α)⁻¹ z)) = z at heq
      rw [hha_inv] at heq
      exact (h : Perm α).injective (by simpa [hha] using heq)

/-- If `c` commutes with a cycle `g`, then `c ^ g.supportFinset.card` fixes `g.supportFinset`
pointwise. -/
theorem pow_support_card_eq_on_of_commute_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    {g c : Perm α} (hcyc : g.IsCycle) (hcomm : c * g = g * c) :
    ∀ a ∈ g.supportFinset, (c ^ g.supportFinset.card) a = a := by
  have hc_pow : ∀ k : ℕ, c * g ^ k = g ^ k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, hcomm, mul_assoc, ih, ← mul_assoc]
  have hc_mem : ∀ a ∈ g.supportFinset, c a ∈ g.supportFinset := by
    intro a ha
    rw [mem_supportFinset_iff] at ha ⊢
    intro h
    apply ha
    apply c.injective
    have := Perm.ext_iff.mp hcomm a
    simp only [Perm.mul_apply] at this
    rw [this, h]
  obtain ⟨a₀, ha₀⟩ := hcyc.nonempty_supportFinset
  obtain ⟨i, hi⟩ := hcyc.exists_pow_eq (mem_supportFinset_iff.mp ha₀)
    (mem_supportFinset_iff.mp (hc_mem a₀ ha₀))
  change (g ^ i) a₀ = c a₀ at hi
  have hca : ∀ b ∈ g.supportFinset, c b = (g ^ i) b := by
    intro b hb
    obtain ⟨j, hj⟩ := hcyc.exists_pow_eq (mem_supportFinset_iff.mp ha₀)
      (mem_supportFinset_iff.mp hb)
    change (g ^ j) a₀ = b at hj
    rw [← hj]
    have := Perm.ext_iff.mp (hc_pow j) a₀
    simp only [Perm.mul_apply] at this
    rw [this, ← hi]
    have hcomm_ij : g ^ j * g ^ i = g ^ i * g ^ j := by rw [← pow_add, ← pow_add, add_comm]
    exact Perm.ext_iff.mp hcomm_ij a₀
  intro a ha
  have hcpow : ∀ m : ℕ, (c ^ m) a = (g ^ (i * m)) a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      have hgm : (g ^ (i * m)) a ∈ g.supportFinset := by
        obtain ⟨j, hj⟩ := hcyc.exists_pow_eq (mem_supportFinset_iff.mp ha₀)
          (mem_supportFinset_iff.mp ha)
        change (g ^ j) a₀ = a at hj
        rw [← hj]
        change ((g ^ (i * m) * g ^ j) a₀) ∈ g.supportFinset
        rw [← pow_add]
        have : ∀ k : ℕ, (g ^ k) a₀ ∈ g.supportFinset := by
          intro k
          induction k with
          | zero => simpa using ha₀
          | succ k ihk =>
            rw [pow_succ', Perm.mul_apply, mem_supportFinset_iff]
            intro h; apply mem_supportFinset_iff.mp ihk
            exact g.injective h
        exact this _
      rw [hca _ hgm]
      change (g ^ i * g ^ (i * m)) a = (g ^ (i * (m + 1))) a
      rw [← pow_add, Nat.mul_succ, add_comm]
  rw [hcpow g.supportFinset.card, mul_comm, pow_mul, ← hcyc.orderOf, pow_orderOf_eq_one,
    one_pow, Perm.one_apply]

/-- For a prime `p ≥ 5`, `(p + 3).choose 3 ≡ 1 [MOD p]`. -/
theorem choose_add_three_modEq_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p + 3).choose 3 ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (p + 3) 3
  have h3 : Nat.factorial 3 = 6 := by decide
  have hprod : (p + 3).descFactorial 3 = (p + 3) * (p + 2) * (p + 1) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  rw [h3, hprod] at hdesc
  have hz : ((6 : ℕ) : ZMod p) * (((p + 3).choose 3 : ℕ) : ZMod p) =
      ((p + 3 : ℕ) : ZMod p) * ((p + 2 : ℕ) : ZMod p) * ((p + 1 : ℕ) : ZMod p) := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hdesc.symm
    push_cast at hcast
    simpa [mul_assoc] using hcast
  have hz6 : ((6 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) h
    have hp56 : p = 5 ∨ p = 6 := by omega
    rcases hp56 with rfl | rfl
    · revert h; decide
    · exact absurd hp (by decide)
  have hrhs : ((p + 3 : ℕ) : ZMod p) * ((p + 2 : ℕ) : ZMod p) * ((p + 1 : ℕ) : ZMod p) =
      ((6 : ℕ) : ZMod p) := by
    push_cast
    simp only [ZMod.natCast_self, zero_add]
    norm_num
  rw [hrhs] at hz
  have hz' : ((6 : ℕ) : ZMod p) * (((p + 3).choose 3 : ℕ) : ZMod p) = ((6 : ℕ) : ZMod p) * 1 := by
    simpa using hz
  simpa using mul_left_cancel₀ hz6 hz'

/-- For a prime `p ≥ 5`, `p ^ 2` does not divide `(p + 3)!`. -/
theorem not_sq_dvd_factorial_add_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ^ 2 ∣ Nat.factorial (p + 3) := by
  intro hdvd
  have hfac : Nat.factorial (p + 3) =
      (p + 3) * (p + 2) * (p + 1) * p * Nat.factorial (p - 1) := by
    rw [Nat.factorial_succ (p + 2), Nat.factorial_succ (p + 1), Nat.factorial_succ p]
    have hpm : Nat.factorial p = p * Nat.factorial (p - 1) := by
      cases p with
      | zero => omega
      | succ k => exact Nat.factorial_succ k
    rw [hpm]
    ring
  rw [hfac, sq] at hdvd
  have hdvd' : p ∣ (p + 3) * (p + 2) * (p + 1) * Nat.factorial (p - 1) := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    have hmul : p * ((p + 3) * (p + 2) * (p + 1) * Nat.factorial (p - 1)) = p * (p * k) := by
      calc p * ((p + 3) * (p + 2) * (p + 1) * Nat.factorial (p - 1))
          = (p + 3) * (p + 2) * (p + 1) * p * Nat.factorial (p - 1) := by ring
        _ = p * p * k := hk
        _ = p * (p * k) := by ring
    exact mul_left_cancel₀ hp0 hmul
  rcases hp.dvd_mul.mp hdvd' with h123 | hfac_dvd
  · rcases hp.dvd_mul.mp h123 with h12 | h1
    · rcases hp.dvd_mul.mp h12 with h3 | h2
      · have h3' : p ∣ 3 := (Nat.dvd_add_right (dvd_refl p)).mp h3
        have := Nat.le_of_dvd (by omega) h3'; omega
      · have h2' : p ∣ 2 := (Nat.dvd_add_right (dvd_refl p)).mp h2
        have := Nat.le_of_dvd (by omega) h2'; omega
    · have h1' : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
      have := Nat.le_of_dvd (by omega) h1'; omega
  · have hnot : ∀ k, k < p → ¬ p ∣ Nat.factorial k := by
      intro k hk
      induction k with
      | zero =>
        rw [Nat.factorial_zero]
        exact hp.not_dvd_one
      | succ k ih =>
        rw [Nat.factorial_succ]
        intro hd
        rcases hp.dvd_mul.mp hd with hsk | hfk
        · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk hsk
        · exact ih (Nat.lt_of_succ_lt hk) hfk
    exact hnot (p - 1) (by omega) hfac_dvd

/-- If `P` is a Sylow `p`-subgroup of `G` containing an element `g` of order `p`, and
`¬ p ^ 2 ∣ Nat.card G`, then `(P : Subgroup G) = Subgroup.zpowers g`. -/
theorem sylow_eq_zpowers_of_not_sq_dvd {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) {g : G} (hgP : g ∈ P) (hord : orderOf g = p)
    (hnsq : ¬ p ^ 2 ∣ Nat.card G) :
    (P : Subgroup G) = Subgroup.zpowers g := by
  have hle : Subgroup.zpowers g ≤ (P : Subgroup G) := Subgroup.zpowers_le.mpr hgP
  have hcard_z : Nat.card (Subgroup.zpowers g) = p := by
    rw [Nat.card_zpowers, hord]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hP_dvd : Nat.card (P : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card (P : Subgroup G)
  have hk_lt : k < 2 := by
    by_contra hge
    push Not at hge
    apply hnsq
    exact dvd_trans (Nat.pow_dvd_pow p hge) (hk ▸ hP_dvd)
  have hz_dvd : Nat.card (Subgroup.zpowers g) ∣ Nat.card (P : Subgroup G) :=
    Subgroup.card_dvd_of_le hle
  rw [hcard_z, hk] at hz_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hz_dvd
    exact hp.ne_one (Nat.dvd_one.mp hz_dvd)
  have hk1 : k = 1 := by omega
  have hcard_ge : Nat.card (P : Subgroup G) ≤ Nat.card (Subgroup.zpowers g) := by
    rw [hk, hk1, pow_one, hcard_z]
  exact (Subgroup.eq_of_le_of_card_ge hle hcard_ge).symm

/-- A faithful 2-transitive group of degree 6 cannot have order 30. -/
theorem no_order_30_two_transitive_six {K : Type*} [Group K] [Finite K]
    {β : Type*} [Fintype β] [DecidableEq β] [MulAction K β] [FaithfulSMul K β]
    (h2 : IsMultiplyPretransitive K β 2) (hcard : Nat.card β = 6) :
    Nat.card K ≠ 30 := by
  classical
  intro hK
  let : Fintype K := Fintype.ofFinite K
  have hnorm_dvd : ∀ N : Subgroup K, N.Normal → N ≠ ⊥ → 6 ∣ Nat.card N := by
    intro N hN_norm hN_ne
    have htrans : IsPretransitive N β := by
      rw [isPretransitive_iff]
      obtain ⟨n, hnN, hn1⟩ : ∃ n ∈ N, n ≠ 1 := by
        by_contra h
        push Not at h
        apply hN_ne
        ext x
        exact ⟨fun hx => h x hx, fun hx => hx.symm ▸ N.one_mem⟩
      obtain ⟨a, ha⟩ : ∃ a : β, n • a ≠ a := by
        by_contra h
        push Not at h
        exact hn1 (eq_of_smul_eq_smul (fun b => by rw [h b, one_smul]))
      have hfrom_a : ∀ b : β, ∃ m : N, m • a = b := by
        intro b
        by_cases hba : b = a
        · exact ⟨1, by simp [hba]⟩
        · let x : Fin 2 ↪ β :=
            { toFun := fun i => if i = 0 then a else n • a
              inj' := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp_all [ha.symm] }
          let y : Fin 2 ↪ β :=
            { toFun := fun i => if i = 0 then a else b
              inj' := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hba] }
          obtain ⟨k, hk⟩ := h2.exists_smul_eq x y
          have hk0 : k • a = a := by
            have := DFunLike.congr_fun hk 0
            exact this
          have hk1 : k • (n • a) = b := by
            have := DFunLike.congr_fun hk 1
            exact this
          refine ⟨⟨k * n * k⁻¹, hN_norm.conj_mem n hnN k⟩, ?_⟩
          change (k * n * k⁻¹) • a = b
          rw [mul_smul, mul_smul]
          have hkinv : k⁻¹ • a = a := by
            conv_lhs => rw [← hk0, inv_smul_smul]
          rw [hkinv, hk1]
      intro x y
      obtain ⟨mx, hmx⟩ := hfrom_a x
      obtain ⟨my, hmy⟩ := hfrom_a y
      exact ⟨my * mx⁻¹, by rw [mul_smul, ← hmx, inv_smul_smul, hmy]⟩
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp (by rw [Fintype.card_eq_nat_card, hcard]; decide : 0 < Fintype.card β)
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N b
    have horb_card : Fintype.card (orbit N b) = 6 := by
      rw [MulAction.orbit_eq_univ N b, Fintype.card_setUniv, Fintype.card_eq_nat_card, hcard]
    rw [horb_card] at horb
    rw [Nat.card_eq_fintype_card, ← horb]
    exact dvd_mul_right 6 _
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hS5_card : ∀ P : Sylow 5 K, Nat.card (P : Subgroup K) = 5 := by
    intro P
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 5
      (by rw [← Nat.card_eq_fintype_card, hK]; decide : 5 ∣ Fintype.card K)
    have hz5 : IsPGroup 5 (Subgroup.zpowers g) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hg, pow_one])
    obtain ⟨Q, hQ⟩ := hz5.exists_le_sylow
    have heq_card : Nat.card (P : Subgroup K) = Nat.card (Q : Subgroup K) :=
      Nat.card_congr (Sylow.equiv P Q).toEquiv
    have hdvd5 : 5 ∣ Nat.card (P : Subgroup K) := by
      rw [heq_card]
      conv_lhs => rw [← hg, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le hQ
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hdvd30 : 5 ^ k ∣ 30 := hk ▸ hK ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup K)
    have hpos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk, hk0', pow_zero] at hdvd5
      revert hdvd5; decide
    have hlt2 : k < 2 := by
      by_contra hk2
      push Not at hk2
      have := dvd_trans (Nat.pow_dvd_pow 5 hk2) hdvd30
      revert this; decide
    have hk1 : k = 1 := by omega
    rw [hk, hk1, pow_one]
  have hS3_card : ∀ P : Sylow 3 K, Nat.card (P : Subgroup K) = 3 := by
    intro P
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3
      (by rw [← Nat.card_eq_fintype_card, hK]; decide : 3 ∣ Fintype.card K)
    have hz3 : IsPGroup 3 (Subgroup.zpowers g) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hg, pow_one])
    obtain ⟨Q, hQ⟩ := hz3.exists_le_sylow
    have heq_card : Nat.card (P : Subgroup K) = Nat.card (Q : Subgroup K) :=
      Nat.card_congr (Sylow.equiv P Q).toEquiv
    have hdvd3 : 3 ∣ Nat.card (P : Subgroup K) := by
      rw [heq_card]
      conv_lhs => rw [← hg, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le hQ
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hdvd30 : 3 ^ k ∣ 30 := hk ▸ hK ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup K)
    have hpos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk, hk0', pow_zero] at hdvd3
      revert hdvd3; decide
    have hlt2 : k < 2 := by
      by_contra hk2
      push Not at hk2
      have := dvd_trans (Nat.pow_dvd_pow 3 hk2) hdvd30
      revert this; decide
    have hk1 : k = 1 := by omega
    rw [hk, hk1, pow_one]
  have hn5_eq : Nat.card (Sylow 5 K) = 6 := by
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 5 K))
    have hmod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
    have hdvd : Nat.card (Sylow 5 K) ∣ 6 := by
      have hind := Subgroup.index_mul_card (Subgroup.normalizer (P0 : Set K))
      rw [hK, ← Sylow.card_eq_index_normalizer] at hind
      have h5norm : 5 ∣ Nat.card (Subgroup.normalizer (P0 : Set K) : Subgroup K) := by
        have h5 := hS5_card P0
        conv_lhs => rw [← h5]
        exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
      obtain ⟨m, hm⟩ := h5norm
      rw [hm] at hind
      refine ⟨m, ?_⟩
      nlinarith
    have hle : Nat.card (Sylow 5 K) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 5 K) := Nat.card_pos
    have hcases : Nat.card (Sylow 5 K) = 1 ∨ Nat.card (Sylow 5 K) = 6 := by
      interval_cases hn : Nat.card (Sylow 5 K) <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; revert hmod hdvd; decide)
    rcases hcases with h1 | h6
    · exfalso
      let : Fintype (Sylow 5 K) := Fintype.ofFinite _
      have : Subsingleton (Sylow 5 K) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
      have hnorm : (P0 : Subgroup K).Normal := Sylow.normal_of_subsingleton P0
      have hne : (P0 : Subgroup K) ≠ ⊥ := by
        intro hbot
        have h1' := hS5_card P0
        rw [hbot, Subgroup.card_bot] at h1'
        revert h1'; decide
      have h6dvd := hnorm_dvd (P0 : Subgroup K) hnorm hne
      rw [hS5_card P0] at h6dvd
      revert h6dvd; decide
    · exact h6
  have hn3_eq : Nat.card (Sylow 3 K) = 10 := by
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 3 K))
    have hmod : Nat.card (Sylow 3 K) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 K
    have hdvd : Nat.card (Sylow 3 K) ∣ 10 := by
      have hind := Subgroup.index_mul_card (Subgroup.normalizer (P0 : Set K))
      rw [hK, ← Sylow.card_eq_index_normalizer] at hind
      have h3norm : 3 ∣ Nat.card (Subgroup.normalizer (P0 : Set K) : Subgroup K) := by
        have h3 := hS3_card P0
        conv_lhs => rw [← h3]
        exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
      obtain ⟨m, hm⟩ := h3norm
      rw [hm] at hind
      refine ⟨m, ?_⟩
      nlinarith
    have hle : Nat.card (Sylow 3 K) ≤ 10 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 3 K) := Nat.card_pos
    have h1_or_10 : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 10 := by
      interval_cases hn : Nat.card (Sylow 3 K) <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; revert hdvd hmod; decide)
    rcases h1_or_10 with h1 | h10
    · exfalso
      let : Fintype (Sylow 3 K) := Fintype.ofFinite _
      have : Subsingleton (Sylow 3 K) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
      have hnorm : (P0 : Subgroup K).Normal := Sylow.normal_of_subsingleton P0
      have hne : (P0 : Subgroup K) ≠ ⊥ := by
        intro hbot
        have h1' := hS3_card P0
        rw [hbot, Subgroup.card_bot] at h1'
        revert h1'; decide
      have h6dvd := hnorm_dvd (P0 : Subgroup K) hnorm hne
      rw [hS3_card P0] at h6dvd
      revert h6dvd; decide
    · exact h10
  let : Fintype (Sylow 5 K) := Fintype.ofFinite _
  let : Fintype (Sylow 3 K) := Fintype.ofFinite _
  let S5 : Finset K := Finset.univ.biUnion fun P : Sylow 5 K =>
    (Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1
  let S3 : Finset K := Finset.univ.biUnion fun P : Sylow 3 K =>
    (Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1
  have hS5_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 5 K))
      (fun P : Sylow 5 K => (Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1) := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    rw [Finset.mem_erase, Finset.mem_filter] at hxP hxQ
    apply hPQ
    have hleP : Subgroup.zpowers x ≤ (P : Subgroup K) := Subgroup.zpowers_le.mpr hxP.2.2
    have hleQ : Subgroup.zpowers x ≤ (Q : Subgroup K) := Subgroup.zpowers_le.mpr hxQ.2.2
    have hord5 : orderOf x = 5 := by
      have h5 := hS5_card P
      have hdvd : orderOf x ∣ 5 := by
        have := Subgroup.orderOf_dvd_natCard (P : Subgroup K) hxP.2.2
        rwa [h5] at this
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd with h1 | h5
      · exfalso; exact hxP.1 (orderOf_eq_one_iff.mp h1)
      · exact h5
    have hcard_z : Nat.card (Subgroup.zpowers x) = 5 := by rw [Nat.card_zpowers, hord5]
    have hP_eq : (P : Subgroup K) = Subgroup.zpowers x :=
      (Subgroup.eq_of_le_of_card_ge hleP (by rw [hS5_card P, hcard_z])).symm
    have hQ_eq : (Q : Subgroup K) = Subgroup.zpowers x :=
      (Subgroup.eq_of_le_of_card_ge hleQ (by rw [hS5_card Q, hcard_z])).symm
    exact Sylow.ext (hP_eq.trans hQ_eq.symm)
  have hS3_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 3 K))
      (fun P : Sylow 3 K => (Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1) := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    rw [Finset.mem_erase, Finset.mem_filter] at hxP hxQ
    apply hPQ
    have hleP : Subgroup.zpowers x ≤ (P : Subgroup K) := Subgroup.zpowers_le.mpr hxP.2.2
    have hleQ : Subgroup.zpowers x ≤ (Q : Subgroup K) := Subgroup.zpowers_le.mpr hxQ.2.2
    have hord3 : orderOf x = 3 := by
      have h3 := hS3_card P
      have hdvd : orderOf x ∣ 3 := by
        have := Subgroup.orderOf_dvd_natCard (P : Subgroup K) hxP.2.2
        rwa [h3] at this
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
      · exfalso; exact hxP.1 (orderOf_eq_one_iff.mp h1)
      · exact h3
    have hcard_z : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hord3]
    have hP_eq : (P : Subgroup K) = Subgroup.zpowers x :=
      (Subgroup.eq_of_le_of_card_ge hleP (by rw [hS3_card P, hcard_z])).symm
    have hQ_eq : (Q : Subgroup K) = Subgroup.zpowers x :=
      (Subgroup.eq_of_le_of_card_ge hleQ (by rw [hS3_card Q, hcard_z])).symm
    exact Sylow.ext (hP_eq.trans hQ_eq.symm)
  have hS5_card_eq : S5.card = 24 := by
    rw [Finset.card_biUnion hS5_disj]
    have hpiece : ∀ P : Sylow 5 K,
        ((Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1).card = 4 := by
      intro P
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.one_mem⟩)]
      have hfilt : (Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).card = 5 := by
        trans Fintype.card (P : Subgroup K)
        · exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
        · rw [← Nat.card_eq_fintype_card]; exact hS5_card P
      rw [hfilt]
    rw [Finset.sum_congr rfl (fun P _ => hpiece P), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hn5_eq]
    decide
  have hS3_card_eq : S3.card = 20 := by
    rw [Finset.card_biUnion hS3_disj]
    have hpiece : ∀ P : Sylow 3 K,
        ((Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1).card = 2 := by
      intro P
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.one_mem⟩)]
      have hfilt : (Finset.univ.filter (fun x : K => x ∈ (P : Subgroup K))).card = 3 := by
        trans Fintype.card (P : Subgroup K)
        · exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
        · rw [← Nat.card_eq_fintype_card]; exact hS3_card P
      rw [hfilt]
    rw [Finset.sum_congr rfl (fun P _ => hpiece P), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hn3_eq]
    decide
  have hdisj : Disjoint S5 S3 := by
    rw [Finset.disjoint_left]
    intro x hx5 hx3
    rw [Finset.mem_biUnion] at hx5 hx3
    obtain ⟨P5, _, hxP5⟩ := hx5
    obtain ⟨P3, _, hxP3⟩ := hx3
    rw [Finset.mem_erase, Finset.mem_filter] at hxP5 hxP3
    have hxP5' : x ∈ (P5 : Subgroup K) := hxP5.2.2
    have hxP3' : x ∈ (P3 : Subgroup K) := hxP3.2.2
    have hdvd5 : orderOf x ∣ 5 := by
      have := Subgroup.orderOf_dvd_natCard (P5 : Subgroup K) hxP5'
      rwa [hS5_card P5] at this
    have hdvd3 : orderOf x ∣ 3 := by
      have := Subgroup.orderOf_dvd_natCard (P3 : Subgroup K) hxP3'
      rwa [hS3_card P3] at this
    have h1 : orderOf x ∣ 1 := Nat.dvd_gcd hdvd5 hdvd3
    exact hxP5.1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1))
  have hle30 : (S5 ∪ S3).card ≤ Fintype.card K := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hS5_card_eq, hS3_card_eq, ← Nat.card_eq_fintype_card,
    hK] at hle30
  omega

/-- If `σ : Perm α` has prime order `q`, then `q` divides `σ.supportFinset.card`. -/
theorem prime_dvd_card_supportFinset_of_orderOf {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {q : ℕ} (hq : q.Prime) (hord : orderOf σ = q) :
    q ∣ σ.supportFinset.card := by
  classical
  let Z := Subgroup.zpowers σ
  have hZ_card : Nat.card Z = q := by rw [Nat.card_zpowers, hord]
  let : MulAction Z σ.supportFinset :=
    { smul := fun z a => ⟨z.1 a.1, by
        rw [mem_supportFinset_iff]
        intro h
        obtain ⟨m, hm⟩ := z.2
        have hm' : z.1 = σ ^ m := hm.symm
        have hcomm : σ * σ ^ m = σ ^ m * σ := by rw [← zpow_one_add, ← zpow_add_one, add_comm]
        have h1 := Perm.ext_iff.mp hcomm a.1
        simp only [Perm.mul_apply] at h1
        rw [hm'] at h
        rw [h] at h1
        exact mem_supportFinset_iff.mp a.2 ((σ ^ m).injective h1.symm)⟩
      one_smul := fun a => Subtype.ext rfl
      mul_smul := fun x y a => Subtype.ext rfl }
  have horb_q : ∀ a : σ.supportFinset, Nat.card (orbit Z a) = q := by
    intro a
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Z a
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hZ_card] at horb
    have hstab_dvd : Nat.card (stabilizer Z a) ∣ q := ⟨Nat.card (orbit Z a), by linarith⟩
    rcases hq.eq_one_or_self_of_dvd _ hstab_dvd with h1 | hq'
    · rw [h1, mul_one] at horb
      exact horb
    · exfalso
      have htop : stabilizer Z a = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hq', hZ_card])
      have hmem : (⟨σ, Subgroup.mem_zpowers σ⟩ : Z) ∈ stabilizer Z a :=
        htop.symm ▸ Subgroup.mem_top _
      have hfix : σ a.1 = a.1 := congrArg Subtype.val hmem
      exact mem_supportFinset_iff.mp a.2 hfix
  have heq : σ.supportFinset ≃ Σ o : Quotient (orbitRel Z σ.supportFinset),
      {a : σ.supportFinset // Quotient.mk (orbitRel Z σ.supportFinset) a = o} :=
    (Equiv.sigmaFiberEquiv (Quotient.mk (orbitRel Z σ.supportFinset))).symm
  have hcard_eq : Fintype.card σ.supportFinset = ∑ o : Quotient (orbitRel Z σ.supportFinset),
      Fintype.card {a : σ.supportFinset // Quotient.mk (orbitRel Z σ.supportFinset) a = o} := by
    rw [Fintype.card_congr heq, Fintype.card_sigma]
  have hfiber_q : ∀ o : Quotient (orbitRel Z σ.supportFinset),
      Fintype.card {a : σ.supportFinset // Quotient.mk (orbitRel Z σ.supportFinset) a = o} = q := by
    intro o
    induction o using Quotient.inductionOn with
    | h a =>
      have hfib : {b : σ.supportFinset // Quotient.mk (orbitRel Z σ.supportFinset) b =
          Quotient.mk (orbitRel Z σ.supportFinset) a} ≃ orbit Z a :=
        { toFun := fun b => ⟨b.1, Quotient.exact b.2⟩
          invFun := fun b => ⟨b.1, Quotient.sound b.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hfib, ← Nat.card_eq_fintype_card, horb_q a]
  rw [Fintype.card_coe] at hcard_eq
  rw [hcard_eq]
  exact Finset.dvd_sum (fun o _ => by rw [hfiber_q o])

/-- Base case of Jordan's `p`-cycle theorem: if `G ≤ Perm α` is primitive on `α` with
`Nat.card α = p + 3` for a prime `p ≥ 5` and contains a `p`-cycle, then
`alternatingGroup α ≤ G`. -/
theorem jordan_prime_cycle_base {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hcard : Nat.card α = p + 3) {g : Perm α} (hg : g ∈ G)
    (hcyc : g.IsCycle) (hgp : g.supportFinset.card = p) :
    alternatingGroup α ≤ G := by
  classical
  by_contra hnot
  have hno2 : ∀ τ ∈ G, ¬ τ.IsSwap := fun τ hτ hswap =>
    hnot ((le_top : alternatingGroup α ≤ ⊤).trans
      (subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG τ hswap hτ).ge)
  have hno3 : ∀ τ ∈ G, ¬ τ.IsThreeCycle := fun τ hτ h3 =>
    hnot (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h3 hτ)
  have h4p : IsMultiplyPreprimitive G α 4 := by
    have hmp := isMultiplyPreprimitive_of_prime_cycle hG hg hcyc (hgp.symm ▸ hp)
      (by rw [hgp, hcard]; omega)
    rwa [hgp, hcard, show p + 3 - p + 1 = 4 by omega] at hmp
  have h4 : IsMultiplyPretransitive G α 4 := h4p.isMultiplyPretransitive
  have h3 : IsMultiplyPretransitive G α 3 :=
    @isMultiplyPretransitive_of_le G α _ _ 3 4 h4 (by decide) (by rw [hcard]; omega) _
  have hno4 : ∀ τ ∈ G, τ.supportFinset.card ≠ 4 := by
    intro τ hτ hsupp4
    obtain ⟨c, hcG, hc3⟩ := exists_threeCycle_of_card_support_four h4 (by omega) hτ hsupp4
    exact hno3 c hcG hc3
  let S : Finset α := g.supportFinset
  let T : Finset α := Sᶜ
  have hS_card : S.card = p := hgp
  have hT_card : T.card = 3 := by
    rw [Finset.card_compl, Fintype.card_eq_nat_card, hcard, hS_card]
    omega
  let G_T : Subgroup G :=
    { carrier := {x : G | ∀ t ∈ T, (x : Perm α) t ∈ T}
      mul_mem' := fun hx hy t ht => hx _ (hy t ht)
      one_mem' := fun t ht => ht
      inv_mem' := by
        intro x hx
        have himg : T.image (x : Perm α) = T := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu
            rw [Finset.mem_image] at hu
            obtain ⟨t, ht, rfl⟩ := hu
            exact hx t ht
          · rw [Finset.card_image_of_injective _ (x : Perm α).injective]
        intro t ht
        rw [← himg, Finset.mem_image] at ht
        obtain ⟨u, hu, hu_eq⟩ := ht
        have hinv : (x⁻¹ : G) = ⟨(x : Perm α)⁻¹, G.inv_mem x.2⟩ := rfl
        have hinv_u : ((x⁻¹ : G) : Perm α) t = u := by
          rw [← hu_eq]
          simp
        rw [hinv_u]
        exact hu }
  let H : Subgroup G :=
    { carrier := {x : G | ∀ t ∈ T, (x : Perm α) t = t}
      mul_mem' := fun {x y} hx hy t ht => by
        change (x : Perm α) ((y : Perm α) t) = t
        rw [hy t ht, hx t ht]
      one_mem' := fun t _ => rfl
      inv_mem' := fun {x} hx t ht => by
        have h1 : (x : Perm α)⁻¹ ((x : Perm α) t) = (x : Perm α)⁻¹ t :=
          congrArg ((x : Perm α)⁻¹ : Perm α) (hx t ht)
        simpa using h1.symm }
  have hH_le : H ≤ G_T := fun x hx t ht => by rw [hx t ht]; exact ht
  let ψ : G_T →* Perm T :=
    { toFun := fun x =>
        { toFun := fun t => ⟨(x.1 : Perm α) t.1, x.2 t.1 t.2⟩
          invFun := fun t => ⟨((x.1⁻¹ : G) : Perm α) t.1, (G_T.inv_mem x.2) t.1 t.2⟩
          left_inv := fun t => Subtype.ext (by simp)
          right_inv := fun t => Subtype.ext (by simp) }
      map_one' := by ext t; rfl
      map_mul' := fun x y => by ext t; rfl }
  have hψ_surj : Function.Surjective ψ := by
    intro σ
    have e : Fin 3 ≃ T := (T.equivFinOfCardEq hT_card).symm
    let u : Fin 3 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
    let v : Fin 3 ↪ α := (e.trans σ).toEmbedding.trans (Function.Embedding.subtype _)
    obtain ⟨x, hx⟩ := h3.exists_smul_eq u v
    have hxGT : x ∈ G_T := by
      intro t ht
      have h_eq := DFunLike.congr_fun hx (e.symm ⟨t, ht⟩)
      have hu : u (e.symm ⟨t, ht⟩) = t := by simp [u]
      have hv : v (e.symm ⟨t, ht⟩) = (σ ⟨t, ht⟩).1 := by simp [v]
      have hsmul : (x • u) (e.symm ⟨t, ht⟩) = (x : Perm α) (u (e.symm ⟨t, ht⟩)) := rfl
      rw [hsmul, hu, hv] at h_eq
      rw [h_eq]
      exact (σ ⟨t, ht⟩).2
    refine ⟨⟨x, hxGT⟩, ?_⟩
    ext ⟨t, ht⟩
    have h_eq := DFunLike.congr_fun hx (e.symm ⟨t, ht⟩)
    have hu : u (e.symm ⟨t, ht⟩) = t := by simp [u]
    have hv : v (e.symm ⟨t, ht⟩) = (σ ⟨t, ht⟩).1 := by simp [v]
    have hsmul : (x • u) (e.symm ⟨t, ht⟩) = (x : Perm α) (u (e.symm ⟨t, ht⟩)) := rfl
    rw [hsmul, hu, hv] at h_eq
    exact h_eq
  have hψ_ker : ψ.ker = H.subgroupOf G_T := by
    ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Equiv.Perm.ext_iff, Subtype.forall,
      Subtype.ext_iff]
    rfl
  let : Fintype G := Fintype.ofFinite G
  let : Fintype G_T := Fintype.ofFinite G_T
  let : Fintype H := Fintype.ofFinite H
  have hcard_GT : Nat.card G_T = 6 * Nat.card H := by
    have h1 := Subgroup.card_mul_index ψ.ker
    rw [hψ_ker] at h1
    have hcard_ker : Nat.card (H.subgroupOf G_T : Subgroup G_T) = Nat.card H := by
      refine Nat.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hH_le x.2⟩, x.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
    have hidx : (ψ.ker).index = 6 := by
      have hqu := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
      have hidx1 : (ψ.ker).index = Nat.card (G_T ⧸ ψ.ker) := Subgroup.index_eq_card _
      rw [hidx1, Nat.card_congr hqu.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card,
        Fintype.card_coe, hT_card]
      decide
    rw [hψ_ker] at hidx
    rw [hcard_ker, hidx, mul_comm] at h1
    exact h1.symm
  have hcard_G_eq : Nat.card G = (p + 3).choose 3 * Nat.card G_T := by
    let Fin3Set := {A : Finset α // A.card = 3}
    let : MulAction G Fin3Set :=
      { smul := fun x A => ⟨A.1.image (x : Perm α), by
          rw [Finset.card_image_of_injective _ (x : Perm α).injective, A.2]⟩
        one_smul := fun A => Subtype.ext (by
          change A.1.image ((1 : G) : Perm α) = A.1
          simp)
        mul_smul := fun x y A => Subtype.ext (by
          change A.1.image (((x * y : G) : Perm α)) = (A.1.image (y : Perm α)).image (x : Perm α)
          rw [Finset.image_image]
          rfl) }
    have htrans : IsPretransitive G Fin3Set := by
      rw [isPretransitive_iff]
      intro A B
      let eA : Fin 3 ≃ A.1 := (A.1.equivFinOfCardEq A.2).symm
      let eB : Fin 3 ≃ B.1 := (B.1.equivFinOfCardEq B.2).symm
      obtain ⟨x, hx⟩ := h3.exists_smul_eq (eA.toEmbedding.trans (Function.Embedding.subtype _))
        (eB.toEmbedding.trans (Function.Embedding.subtype _))
      refine ⟨x, Subtype.ext ?_⟩
      ext z
      change z ∈ A.1.image (x : Perm α) ↔ z ∈ B.1
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have h_eq := DFunLike.congr_fun hx (eA.symm ⟨w, hw⟩)
        have hu : (eA.toEmbedding.trans (Function.Embedding.subtype _)) (eA.symm ⟨w, hw⟩) = w := by
          simp [eA]
        have hv : (eB.toEmbedding.trans (Function.Embedding.subtype _)) (eA.symm ⟨w, hw⟩) ∈ B.1 :=
          (eB _).2
        change (x : Perm α) ((eA.toEmbedding.trans (Function.Embedding.subtype _)) (eA.symm ⟨w, hw⟩)) = _ at h_eq
        rw [hu] at h_eq
        rw [h_eq]
        exact hv
      · intro hz
        let w := (eA (eB.symm ⟨z, hz⟩)).1
        have hw : w ∈ A.1 := (eA _).2
        refine ⟨w, hw, ?_⟩
        have h_eq := DFunLike.congr_fun hx (eB.symm ⟨z, hz⟩)
        have hu : (eA.toEmbedding.trans (Function.Embedding.subtype _)) (eB.symm ⟨z, hz⟩) = w := rfl
        have hv : (eB.toEmbedding.trans (Function.Embedding.subtype _)) (eB.symm ⟨z, hz⟩) = z := by
          simp [eB]
        change (x : Perm α) ((eA.toEmbedding.trans (Function.Embedding.subtype _)) (eB.symm ⟨z, hz⟩)) = _ at h_eq
        rw [hu, hv] at h_eq
        exact h_eq
    let T0 : Fin3Set := ⟨T, hT_card⟩
    have hstab : stabilizer G T0 = G_T := by
      ext x
      simp only [mem_stabilizer_iff]
      change x • T0 = T0 ↔ _
      constructor
      · intro h t ht
        have heq : T.image (x : Perm α) = T := congrArg Subtype.val h
        rw [← heq, Finset.mem_image]
        exact ⟨t, ht, rfl⟩
      · intro hx
        ext z
        change z ∈ T.image (x : Perm α) ↔ z ∈ T
        have himg : T.image (x : Perm α) = T := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu
            rw [Finset.mem_image] at hu
            obtain ⟨t, ht, rfl⟩ := hu
            exact hx t ht
          · rw [Finset.card_image_of_injective _ (x : Perm α).injective]
        rw [himg]
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G T0
    rw [MulAction.orbit_eq_univ G T0, Fintype.card_setUniv] at horb
    have hstab_card : Fintype.card (stabilizer G T0) = Fintype.card G_T := by
      simp only [hstab]
    rw [hstab_card] at horb
    have hfin3 : Fintype.card Fin3Set = (p + 3).choose 3 := by
      have heq : Fin3Set ≃ (Finset.univ.powersetCard 3 : Finset (Finset α)) :=
        { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
          invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
          left_inv := fun A => rfl
          right_inv := fun A => rfl }
      rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_eq_nat_card, hcard]
    rw [hfin3] at horb
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← horb]
  have hnsq_G : ¬ p ^ 2 ∣ Nat.card G := by
    intro hdvd
    apply not_sq_dvd_factorial_add_three hp hp5
    have hG_dvd : Nat.card G ∣ Nat.factorial (p + 3) := by
      rw [← hcard, ← Nat.card_perm]
      exact Subgroup.card_subgroup_dvd_card G
    exact dvd_trans hdvd hG_dvd
  have hnsq_H : ¬ p ^ 2 ∣ Nat.card H := fun hd =>
    hnsq_G (dvd_trans hd (Subgroup.card_subgroup_dvd_card H))
  let : Fact p.Prime := ⟨hp⟩
  let gG : G := ⟨g, hg⟩
  have hgH : gG ∈ H := by
    intro t ht
    rw [Finset.mem_compl, notMem_supportFinset_iff] at ht
    exact ht
  have hord_gG : orderOf gG = p := by
    rw [Subgroup.orderOf_mk]
    rw [hcyc.orderOf, hgp]
  have hord_gH : orderOf (⟨gG, hgH⟩ : H) = p := by
    rw [Subgroup.orderOf_mk, hord_gG]
  have hzG : IsPGroup p (Subgroup.zpowers gG) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, hord_gG, pow_one])
  obtain ⟨P, hP⟩ := hzG.exists_le_sylow
  have hP_eq : (P : Subgroup G) = Subgroup.zpowers gG :=
    sylow_eq_zpowers_of_not_sq_dvd hp P (hP (Subgroup.mem_zpowers gG)) hord_gG hnsq_G
  have hzH : IsPGroup p (Subgroup.zpowers (⟨gG, hgH⟩ : H)) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, hord_gH, pow_one])
  obtain ⟨Q, hQ⟩ := hzH.exists_le_sylow
  have hQ_eq : (Q : Subgroup H) = Subgroup.zpowers (⟨gG, hgH⟩ : H) :=
    sylow_eq_zpowers_of_not_sq_dvd hp Q (hQ (Subgroup.mem_zpowers _)) hord_gH hnsq_H
  let N : Subgroup G := Subgroup.normalizer (P : Set G)
  let N_H : Subgroup H := Subgroup.normalizer (Q : Set H)
  have hN_le : N ≤ G_T := by
    intro x hx
    have hconj : x * gG * x⁻¹ ∈ (P : Subgroup G) :=
      (Subgroup.mem_normalizer_iff.mp hx gG).mp (hP (Subgroup.mem_zpowers gG))
    rw [hP_eq, Subgroup.mem_zpowers_iff] at hconj
    obtain ⟨m, hm⟩ := hconj
    have himgS : ∀ s ∈ S, (x : Perm α) s ∈ S := by
      intro s hs
      have hne : g s ≠ s := mem_supportFinset_iff.mp hs
      have hm' : (x : Perm α) * g * (x : Perm α)⁻¹ = g ^ m := by
        have := congrArg Subtype.val hm
        simpa [gG] using this.symm
      have hne' : (g ^ m) ((x : Perm α) s) ≠ (x : Perm α) s := by
        rw [← hm']
        simp only [Perm.mul_apply]
        have hinv : (x : Perm α)⁻¹ ((x : Perm α) s) = s := by simp
        rw [hinv]
        intro heq
        exact hne ((x : Perm α).injective heq)
      have hsupp_gm : (x : Perm α) s ∈ (g ^ m).supportFinset := mem_supportFinset_iff.mpr hne'
      rw [mem_supportFinset_iff] at hsupp_gm
      by_contra hs_not
      rw [notMem_supportFinset_iff] at hs_not
      have hpow_fix : ∀ k : ℤ, (g ^ k) ((x : Perm α) s) = (x : Perm α) s := by
        intro k
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hs_not]
        | pred k ih =>
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, ih]
          have : g⁻¹ ((x : Perm α) s) = (x : Perm α) s := by
            have h1 := congrArg (g⁻¹ : Perm α) hs_not
            simpa using h1.symm
          exact this
      exact hsupp_gm (hpow_fix m)
    have himgS_eq : S.image (x : Perm α) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨s, hs, rfl⟩ := hu
        exact himgS s hs
      · rw [Finset.card_image_of_injective _ (x : Perm α).injective]
    intro t ht
    rw [Finset.mem_compl] at ht ⊢
    intro hmem
    rw [← himgS_eq, Finset.mem_image] at hmem
    obtain ⟨s, hs, hs_eq⟩ := hmem
    exact ht ((x : Perm α).injective hs_eq ▸ hs)
  let φ : N →* Perm T := ψ.comp (Subgroup.inclusion hN_le)
  have hker_card : Nat.card φ.ker = Nat.card N_H := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨⟨x, hxN⟩, hxker⟩ => ⟨⟨x, by
          rw [MonoidHom.mem_ker] at hxker
          have h1 : ψ ⟨x, hN_le hxN⟩ = 1 := hxker
          rw [← MonoidHom.mem_ker, hψ_ker] at h1
          exact (Subgroup.mem_subgroupOf.mp h1)⟩, ?_⟩
        invFun := fun ⟨⟨x, hxH⟩, hxNH⟩ => ⟨⟨x, ?_⟩, ?_⟩
        left_inv := fun ⟨⟨x, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨x, _⟩, _⟩ => rfl }
    · refine Subgroup.mem_normalizer_iff.mpr (fun y => ?_)
      rw [hQ_eq, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨m, hm⟩
        have hyP : y.1 ∈ (P : Subgroup G) := by
          rw [hP_eq, Subgroup.mem_zpowers_iff]
          exact ⟨m, congrArg Subtype.val hm⟩
        have hconj : x * y.1 * x⁻¹ ∈ (P : Subgroup G) :=
          (Subgroup.mem_normalizer_iff.mp hxN y.1).mp hyP
        rw [hP_eq, Subgroup.mem_zpowers_iff] at hconj
        obtain ⟨k, hk⟩ := hconj
        exact ⟨k, Subtype.ext hk⟩
      · intro hconj
        have hyP : x * y.1 * x⁻¹ ∈ (P : Subgroup G) := by
          rw [hP_eq, Subgroup.mem_zpowers_iff]
          obtain ⟨k, hk⟩ := hconj
          exact ⟨k, congrArg Subtype.val hk⟩
        have hyP' : y.1 ∈ (P : Subgroup G) :=
          (Subgroup.mem_normalizer_iff.mp hxN y.1).mpr hyP
        rw [hP_eq, Subgroup.mem_zpowers_iff] at hyP'
        obtain ⟨m, hm⟩ := hyP'
        exact ⟨m, Subtype.ext hm⟩
    · refine Subgroup.mem_normalizer_iff.mpr (fun y => ?_)
      rw [hP_eq, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨m, hm⟩
        have hyH : y ∈ H := by rw [← hm]; exact H.zpow_mem hgH m
        have hyQ : (⟨y, hyH⟩ : H) ∈ (Q : Subgroup H) := by
          rw [hQ_eq, Subgroup.mem_zpowers_iff]
          exact ⟨m, Subtype.ext hm⟩
        have hconj : (⟨x, hxH⟩ : H) * ⟨y, hyH⟩ * (⟨x, hxH⟩ : H)⁻¹ ∈ (Q : Subgroup H) :=
          (Subgroup.mem_normalizer_iff.mp hxNH ⟨y, hyH⟩).mp hyQ
        rw [hQ_eq, Subgroup.mem_zpowers_iff] at hconj
        obtain ⟨k, hk⟩ := hconj
        exact ⟨k, congrArg Subtype.val hk⟩
      · rintro ⟨k, hk⟩
        have hconjH : x * y * x⁻¹ ∈ H := by rw [← hk]; exact H.zpow_mem hgH k
        have hyH : y ∈ H := by
          have : y = x⁻¹ * (x * y * x⁻¹) * x := by group
          rw [this]
          exact H.mul_mem (H.mul_mem (H.inv_mem hxH) hconjH) hxH
        have hconjQ : (⟨x, hxH⟩ : H) * ⟨y, hyH⟩ * (⟨x, hxH⟩ : H)⁻¹ ∈ (Q : Subgroup H) := by
          rw [hQ_eq, Subgroup.mem_zpowers_iff]
          exact ⟨k, Subtype.ext hk⟩
        have hyQ : (⟨y, hyH⟩ : H) ∈ (Q : Subgroup H) :=
          (Subgroup.mem_normalizer_iff.mp hxNH ⟨y, hyH⟩).mpr hconjQ
        rw [hQ_eq, Subgroup.mem_zpowers_iff] at hyQ
        obtain ⟨m, hm⟩ := hyQ
        exact ⟨m, congrArg Subtype.val hm⟩
    · rw [MonoidHom.mem_ker]
      change ψ ⟨x, _⟩ = 1
      rw [← MonoidHom.mem_ker, hψ_ker]
      exact hxH
  let k := Nat.card φ.range
  have hk_dvd6 : k ∣ 6 := by
    have := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_perm] at this
    conv_rhs at this => rw [Nat.card_eq_fintype_card, Fintype.card_coe, hT_card]
    exact this
  have hcard_N : Nat.card N = k * Nat.card N_H := by
    have h1 := Subgroup.card_mul_index φ.ker
    have hqu := QuotientGroup.quotientKerEquivRange φ
    have hidx : (φ.ker).index = k := by
      rw [Subgroup.index_eq_card, Nat.card_congr hqu.toEquiv]
    rw [hidx, hker_card, mul_comm] at h1
    exact h1.symm
  have hN_idx_mod : N.index ≡ 1 [MOD p] := by
    rw [← Sylow.card_eq_index_normalizer]
    exact card_sylow_modEq_one p G
  have hNH_idx_mod : N_H.index ≡ 1 [MOD p] := by
    rw [← Sylow.card_eq_index_normalizer]
    exact card_sylow_modEq_one p H
  have hmul_eq : N.index * k = (p + 3).choose 3 * 6 * N_H.index := by
    have hG_lhs : Nat.card G = N.index * k * Nat.card N_H := by
      rw [← Subgroup.index_mul_card N, hcard_N, mul_assoc]
    have hG_rhs : Nat.card G = (p + 3).choose 3 * 6 * N_H.index * Nat.card N_H := by
      rw [hcard_G_eq, hcard_GT, ← Subgroup.index_mul_card N_H]
      ring
    have hNH_pos : 0 < Nat.card N_H := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hNH_pos (hG_lhs.symm.trans hG_rhs)
  have hk_mod : k ≡ 6 [MOD p] := by
    have h1 := hN_idx_mod.mul_right k
    rw [one_mul] at h1
    have h2 := ((choose_add_three_modEq_one hp hp5).mul_right 6).mul hNH_idx_mod
    rw [one_mul, mul_one] at h2
    rw [hmul_eq] at h1
    exact h1.symm.trans h2
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 := by
    have hk_pos : 0 < k := Nat.card_pos
    have hk_le : k ≤ 6 := Nat.le_of_dvd (by decide) hk_dvd6
    interval_cases k <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
        (exfalso; revert hk_dvd6; decide)
  rcases hk_cases with hk1 | hk2 | hk3 | hk6
  · -- Case k = 1: p = 5
    rw [hk1] at hk_mod
    have hp_dvd5 : p ∣ 5 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 6)).mp hk_mod
    have hp5_eq : p = 5 := ((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp hp_dvd5 |>.symm
    subst hp5_eq
    by_cases hH5 : Nat.card H = 5
    · -- |H| = 5 => |G_{x,y}| = 30 on 6 points, contradiction
      have eT : Fin 3 ≃ T := (T.equivFinOfCardEq hT_card).symm
      let t0 := (eT 0).1
      let t1 := (eT 1).1
      let t2 := (eT 2).1
      have ht01 : t0 ≠ t1 := fun h => by
        have : (0 : Fin 3) = 1 := eT.injective (Subtype.ext h)
        revert this; decide
      have ht02 : t0 ≠ t2 := fun h => by
        have : (0 : Fin 3) = 2 := eT.injective (Subtype.ext h)
        revert this; decide
      have ht12 : t1 ≠ t2 := fun h => by
        have : (1 : Fin 3) = 2 := eT.injective (Subtype.ext h)
        revert this; decide
      let s01 : Set α := {t0, t1}
      let K := fixingSubgroup G s01
      let β := ofFixingSubgroup G s01
      have hs01_card : s01.ncard = 2 := by
        rw [Set.ncard_pair ht01]
      have hK2 : IsMultiplyPretransitive K β 2 := by
        have hK2p : IsMultiplyPreprimitive K β 2 :=
          ofFixingSubgroup.isMultiplyPreprimitive (M := G) (α := α) (s := s01) (m := 2) (n := 4)
            (by rw [hs01_card])
        exact hK2p.isMultiplyPretransitive
      have hβ_card : Nat.card β = 6 := by
        have hcompl : s01.ncard + Nat.card β = Nat.card α := by
          have hβ_eq : Nat.card β = s01ᶜ.ncard := by
            rw [Set.ncard_def]
            exact Nat.card_congr
              { toFun := fun x => ⟨x.1, x.2⟩
                invFun := fun x => ⟨x.1, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hβ_eq]
          exact Set.ncard_add_ncard_compl s01
        rw [hs01_card, hcard] at hcompl
        omega
      have : FaithfulSMul K β := by
        refine ⟨fun {k1 k2} h => ?_⟩
        ext a
        by_cases ha : a ∈ s01
        · have hk1 := k1.2 ⟨a, ha⟩
          have hk2 := k2.2 ⟨a, ha⟩
          change (k1.1 : Perm α) a = a at hk1
          change (k2.1 : Perm α) a = a at hk2
          exact hk1.trans hk2.symm
        · have haβ : a ∈ β := ha
          have := h ⟨a, haβ⟩
          exact congrArg Subtype.val this
      have hK_trans : IsPretransitive K β := by
        rw [isPretransitive_iff]
        intro a b
        by_cases hab : a = b
        · exact ⟨1, by simp [hab]⟩
        · let u : Fin 2 ↪ β := ⟨fun i => if i = 0 then a else b, by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · exact absurd hij hab
            · exact absurd hij.symm hab⟩
          let v : Fin 2 ↪ β := ⟨fun i => if i = 0 then b else a, by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · exact absurd hij.symm hab
            · exact absurd hij hab⟩
          obtain ⟨k, hk⟩ := hK2.exists_smul_eq u v
          exact ⟨k, DFunLike.congr_fun hk 0⟩
      let t2β : β := ⟨t2, by
        simp only [β, SubMulAction.mem_ofFixingSubgroup_iff, s01, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]
        exact ⟨ht02.symm, ht12.symm⟩⟩
      have hK_card : Nat.card K = 30 := by
        have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K t2β
        have horb_card : Fintype.card (orbit K t2β) = 6 := by
          rw [MulAction.orbit_eq_univ K t2β, Fintype.card_setUniv, Fintype.card_eq_nat_card,
            hβ_card]
        have hstab_card : Nat.card (stabilizer K t2β) = Nat.card H := by
          refine Nat.card_congr ?_
          refine
            { toFun := fun ⟨⟨x, hxK⟩, hx_stab⟩ => ⟨x, ?_⟩
              invFun := fun ⟨x, hxH⟩ => ⟨⟨x, ?_⟩, ?_⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          · intro t ht
            have ht' : (⟨t, ht⟩ : T) = eT 0 ∨ (⟨t, ht⟩ : T) = eT 1 ∨ (⟨t, ht⟩ : T) = eT 2 := by
              match hidx : eT.symm ⟨t, ht⟩ with
              | 0 => exact Or.inl (by rw [← hidx, eT.apply_symm_apply])
              | 1 => exact Or.inr (Or.inl (by rw [← hidx, eT.apply_symm_apply]))
              | 2 => exact Or.inr (Or.inr (by rw [← hidx, eT.apply_symm_apply]))
            rcases ht' with h0 | h1 | h2
            · have : t = t0 := congrArg Subtype.val h0
              rw [this]; exact hxK ⟨t0, Or.inl rfl⟩
            · have : t = t1 := congrArg Subtype.val h1
              rw [this]; exact hxK ⟨t1, Or.inr rfl⟩
            · have : t = t2 := congrArg Subtype.val h2
              rw [this]; exact congrArg Subtype.val hx_stab
          · rintro ⟨t, ht⟩
            rcases ht with rfl | rfl
            · exact hxH _ (eT 0).2
            · exact hxH _ (eT 1).2
          · exact Subtype.ext (hxH _ (eT 2).2)
        rw [horb_card, ← Nat.card_eq_fintype_card, hstab_card, hH5] at horb
        rw [Nat.card_eq_fintype_card, ← horb]
      exact no_order_30_two_transitive_six hK2 hβ_card hK_card
    · -- |H| > 5
      have hH_gt5 : 5 < Nat.card H := by
        have h5dvd : 5 ∣ Nat.card H := by
          rw [← hord_gH]
          exact _root_.orderOf_dvd_natCard (⟨gG, hgH⟩ : H)
        have hpos : 0 < Nat.card H := Nat.card_pos
        have hge : 5 ≤ Nat.card H := Nat.le_of_dvd hpos h5dvd
        omega
      let ι : H →* Perm S :=
        { toFun := fun x =>
            { toFun := fun s => ⟨(x.1 : Perm α) s.1, by
                by_contra hsS
                have hsT : (x.1 : Perm α) s.1 ∈ T := Finset.mem_compl.mpr hsS
                have hfix := x.2 _ hsT
                have hs' : (x.1 : Perm α) s.1 = s.1 := (x.1 : Perm α).injective hfix
                exact hsS (hs'.symm ▸ s.2)⟩
              invFun := fun s => ⟨((x.1⁻¹ : G) : Perm α) s.1, by
                by_contra hsS
                have hsT : ((x.1⁻¹ : G) : Perm α) s.1 ∈ T := Finset.mem_compl.mpr hsS
                have hfix := (H.inv_mem x.2) _ hsT
                have hs' : ((x.1⁻¹ : G) : Perm α) s.1 = s.1 :=
                  ((x.1⁻¹ : G) : Perm α).injective hfix
                exact hsS (hs'.symm ▸ s.2)⟩
              left_inv := fun s => Subtype.ext (by simp)
              right_inv := fun s => Subtype.ext (by simp) }
          map_one' := by ext s; rfl
          map_mul' := fun x y => by ext s; rfl }
      have hι_inj : Function.Injective ι := by
        rw [injective_iff_map_eq_one]
        intro x hx
        ext a
        by_cases ha : a ∈ S
        · have := DFunLike.congr_fun hx ⟨a, ha⟩
          exact congrArg Subtype.val this
        · have haT : a ∈ T := Finset.mem_compl.mpr ha
          exact x.2 a haT
      have hH_dvd120 : Nat.card H ∣ 120 := by
        have h1 : Nat.card H ∣ Nat.card (Perm S) := by
          have hcard_rng : Nat.card H = Nat.card ι.range :=
            Nat.card_congr (Equiv.ofInjective ι hι_inj)
          rw [hcard_rng]
          exact Subgroup.card_subgroup_dvd_card ι.range
        rw [Nat.card_perm] at h1
        conv_rhs at h1 => rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
        exact h1
      have h5dvd : 5 ∣ Nat.card H := by
        rw [← hord_gH]
        exact orderOf_dvd_natCard (⟨gG, hgH⟩ : H)
      by_cases h3dvd : 3 ∣ Nat.card H
      · obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card 3
          (by rw [← Nat.card_eq_fintype_card]; exact h3dvd : 3 ∣ Fintype.card H)
        have hτ_supp_sub : (τ.1 : Perm α).supportFinset ⊆ S := by
          intro a ha
          by_contra haS
          exact mem_supportFinset_iff.mp ha (τ.2 a (Finset.mem_compl.mpr haS))
        have hτ_ord3 : orderOf (τ.1 : Perm α) = 3 := by
          have h1 : orderOf τ.1 = 3 := by simpa [Subgroup.orderOf_mk] using hτ
          simpa [Subgroup.orderOf_mk] using h1
        have h3_dvd_supp := prime_dvd_card_supportFinset_of_orderOf (by decide : Nat.Prime 3) hτ_ord3
        have hsupp_pos : 0 < (τ.1 : Perm α).supportFinset.card := by
          rw [Finset.card_pos]
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, supportFinset_eq_empty_iff] at hemp
          rw [hemp, orderOf_one] at hτ_ord3
          revert hτ_ord3; decide
        have hsupp_le5 : (τ.1 : Perm α).supportFinset.card ≤ 5 := by
          calc (τ.1 : Perm α).supportFinset.card ≤ S.card := Finset.card_le_card hτ_supp_sub
            _ = 5 := hS_card
        have hsupp3 : (τ.1 : Perm α).supportFinset.card = 3 := by
          obtain ⟨m, hm⟩ := h3_dvd_supp
          have hm1 : m = 1 := by omega
          rw [hm, hm1, mul_one]
        exact hno3 (τ.1 : Perm α) τ.1.2 (card_supportFinset_eq_three_iff.mp hsupp3)
      · have h2dvd : 2 ∣ Nat.card H := by
          have hle120 : Nat.card H ≤ 120 := Nat.le_of_dvd (by decide) hH_dvd120
          have : Nat.card H = 10 ∨ Nat.card H = 20 ∨ Nat.card H = 40 := by
            obtain ⟨m, hm⟩ := h5dvd
            have hm_ge2 : 2 ≤ m := by omega
            have h60 : Nat.card H ≠ 60 ∧ Nat.card H ≠ 15 ∧ Nat.card H ≠ 30 := by
              refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [h] at h3dvd <;> revert h3dvd <;> decide
            have hdvd24 : m ∣ 24 := by
              rw [hm] at hH_dvd120
              exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp
                (by simpa [show 5 * 24 = 120 by decide] using hH_dvd120)
            have hle24 : m ≤ 24 := Nat.le_of_dvd (by decide) hdvd24
            have hnot3 : ¬ 3 ∣ m := fun h3 => h3dvd (by rw [hm]; exact dvd_mul_of_dvd_right h3 5)
            have hm_cases : m = 2 ∨ m = 4 ∨ m = 8 := by
              by_contra hnotm
              have hne2 : m ≠ 2 := fun h => hnotm (Or.inl h)
              have hne4 : m ≠ 4 := fun h => hnotm (Or.inr (Or.inl h))
              have hne8 : m ≠ 8 := fun h => hnotm (Or.inr (Or.inr h))
              interval_cases m <;> simp_all
            rcases hm_cases with rfl | rfl | rfl <;> rw [hm] <;> decide
          rcases this with h | h | h <;> rw [h] <;> decide
        obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card 2
          (by rw [← Nat.card_eq_fintype_card]; exact h2dvd : 2 ∣ Fintype.card H)
        have hτ_supp_sub : (τ.1 : Perm α).supportFinset ⊆ S := by
          intro a ha
          by_contra haS
          exact mem_supportFinset_iff.mp ha (τ.2 a (Finset.mem_compl.mpr haS))
        have hτ_ord2 : orderOf (τ.1 : Perm α) = 2 := by
          have h1 : orderOf τ.1 = 2 := by simpa [Subgroup.orderOf_mk] using hτ
          simpa [Subgroup.orderOf_mk] using h1
        have h2_dvd_supp := prime_dvd_card_supportFinset_of_orderOf (by decide : Nat.Prime 2) hτ_ord2
        have hsupp_pos : 0 < (τ.1 : Perm α).supportFinset.card := by
          rw [Finset.card_pos]
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, supportFinset_eq_empty_iff] at hemp
          rw [hemp, orderOf_one] at hτ_ord2
          revert hτ_ord2; decide
        have hsupp_le5 : (τ.1 : Perm α).supportFinset.card ≤ 5 := by
          calc (τ.1 : Perm α).supportFinset.card ≤ S.card := Finset.card_le_card hτ_supp_sub
            _ = 5 := hS_card
        have hsupp24 : (τ.1 : Perm α).supportFinset.card = 2 ∨
            (τ.1 : Perm α).supportFinset.card = 4 := by
          obtain ⟨m, hm⟩ := h2_dvd_supp
          have : m = 1 ∨ m = 2 := by omega
          rcases this with rfl | rfl
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        rcases hsupp24 with h2 | h4_supp
        · exact hno2 (τ.1 : Perm α) τ.1.2 (card_supportFinset_eq_two.mp h2)
        · exact hno4 (τ.1 : Perm α) τ.1.2 h4_supp
  · -- Case k = 2
    rw [hk2] at hk_mod
    have hp_dvd : p ∣ 4 := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 6)).mp hk_mod
    have := Nat.le_of_dvd (by decide) hp_dvd
    omega
  · -- Case k = 3
    rw [hk3] at hk_mod
    have hp_dvd : p ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 3 ≤ 6)).mp hk_mod
    have := Nat.le_of_dvd (by decide) hp_dvd
    omega
  · -- Case k = 6
    have hφ_surj : Function.Surjective φ := by
      have hcard_range : Nat.card φ.range = Nat.card (Perm T) := by
        conv_rhs => rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hT_card]
        exact hk6
      have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq φ.range hcard_range
      intro σ
      have hmem : σ ∈ φ.range := htop.symm ▸ Subgroup.mem_top σ
      exact hmem
    have eT : Fin 3 ≃ T := (T.equivFinOfCardEq hT_card).symm
    let t0 := eT 0
    let t1 := eT 1
    let t2 := eT 2
    have ht01 : t0 ≠ t1 := fun h => by have := eT.injective h; revert this; decide
    have ht12 : t1 ≠ t2 := fun h => by have := eT.injective h; revert this; decide
    have ht02 : t0 ≠ t2 := fun h => by have := eT.injective h; revert this; decide
    obtain ⟨n1, hn1⟩ := hφ_surj (Equiv.swap t0 t1)
    obtain ⟨n2, hn2⟩ := hφ_surj (Equiv.swap t1 t2)
    let c : N := n1⁻¹ * n2⁻¹ * n1 * n2
    have hn1_conj : ∃ a : ℤ, n1.1 * gG * n1.1⁻¹ = gG ^ a := by
      have hconj := (Subgroup.mem_normalizer_iff.mp n1.2 gG).mp (hP (Subgroup.mem_zpowers gG))
      rw [hP_eq, Subgroup.mem_zpowers_iff] at hconj
      obtain ⟨a, ha⟩ := hconj
      exact ⟨a, ha.symm⟩
    have hn2_conj : ∃ b : ℤ, n2.1 * gG * n2.1⁻¹ = gG ^ b := by
      have hconj := (Subgroup.mem_normalizer_iff.mp n2.2 gG).mp (hP (Subgroup.mem_zpowers gG))
      rw [hP_eq, Subgroup.mem_zpowers_iff] at hconj
      obtain ⟨b, hb⟩ := hconj
      exact ⟨b, hb.symm⟩
    obtain ⟨a, ha⟩ := hn1_conj
    obtain ⟨b, hb⟩ := hn2_conj
    have hc_comm : (c.1 : Perm α) * g = g * (c.1 : Perm α) := by
      have h12 : (n1.1 * n2.1) * gG * (n1.1 * n2.1)⁻¹ = gG ^ (a * b) := by
        calc (n1.1 * n2.1) * gG * (n1.1 * n2.1)⁻¹
            = n1.1 * (n2.1 * gG * n2.1⁻¹) * n1.1⁻¹ := by group
          _ = n1.1 * (gG ^ b) * n1.1⁻¹ := by rw [hb]
          _ = (n1.1 * gG * n1.1⁻¹) ^ b := by rw [conj_zpow]
          _ = (gG ^ a) ^ b := by rw [ha]
          _ = gG ^ (a * b) := by rw [← zpow_mul]
      have h21 : (n2.1 * n1.1) * gG * (n2.1 * n1.1)⁻¹ = gG ^ (a * b) := by
        calc (n2.1 * n1.1) * gG * (n2.1 * n1.1)⁻¹
            = n2.1 * (n1.1 * gG * n1.1⁻¹) * n2.1⁻¹ := by group
          _ = n2.1 * (gG ^ a) * n2.1⁻¹ := by rw [ha]
          _ = (n2.1 * gG * n2.1⁻¹) ^ a := by rw [conj_zpow]
          _ = (gG ^ b) ^ a := by rw [hb]
          _ = gG ^ (b * a) := by rw [← zpow_mul]
          _ = gG ^ (a * b) := by rw [mul_comm]
      have hcG : c.1 * gG = gG * c.1 := by
        have heq := h12.trans h21.symm
        have hc_eq : c.1 = (n2.1 * n1.1)⁻¹ * (n1.1 * n2.1) := by
          dsimp [c]
          group
        rw [hc_eq]
        calc (n2.1 * n1.1)⁻¹ * (n1.1 * n2.1) * gG
            = (n2.1 * n1.1)⁻¹ * ((n1.1 * n2.1) * gG * (n1.1 * n2.1)⁻¹) * (n1.1 * n2.1) := by group
          _ = (n2.1 * n1.1)⁻¹ * ((n2.1 * n1.1) * gG * (n2.1 * n1.1)⁻¹) * (n1.1 * n2.1) := by rw [heq]
          _ = gG * ((n2.1 * n1.1)⁻¹ * (n1.1 * n2.1)) := by group
      exact congrArg Subtype.val hcG
    have hcp_fixS : ∀ s ∈ S, ((c.1 : Perm α) ^ p) s = s := by
      rw [← hS_card]
      exact pow_support_card_eq_on_of_commute_isCycle hcyc hc_comm
    have hφc : φ c = (Equiv.swap t0 t1)⁻¹ * (Equiv.swap t1 t2)⁻¹ * Equiv.swap t0 t1 * Equiv.swap t1 t2 := by
      dsimp [c]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hn1, hn2]
      simp only [Perm.inv_def, Equiv.symm_swap]
    have hφc_3 : (φ c).IsThreeCycle := by
      have h0 : (φ c) t0 = t2 := by
        rw [hφc]
        simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_swap]
        rw [Equiv.swap_apply_of_ne_of_ne ht01 ht02, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ht02.symm ht12.symm]
      have h2 : (φ c) t2 = t1 := by
        rw [hφc]
        simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_swap]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne ht01 ht02, Equiv.swap_apply_left]
      have h1 : (φ c) t1 = t0 := by
        rw [hφc]
        simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_swap]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ht02.symm ht12.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      rw [← card_supportFinset_eq_three_iff]
      have hsupp_T : (φ c).supportFinset = {t0, t1, t2} := by
        ext t
        rw [mem_supportFinset_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        have ht : t = t0 ∨ t = t1 ∨ t = t2 := by
          match hidx : eT.symm t with
          | 0 => exact Or.inl (eT.symm_apply_eq.mp hidx)
          | 1 => exact Or.inr (Or.inl (eT.symm_apply_eq.mp hidx))
          | 2 => exact Or.inr (Or.inr (eT.symm_apply_eq.mp hidx))
        rcases ht with rfl | rfl | rfl
        · simp [h0, ht02.symm]
        · simp [h1, ht01]
        · simp [h2, ht12]
      rw [hsupp_T, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr ht12
      · simp [ht01, ht02]
    have hcp_3 : ((c.1 : Perm α) ^ p).IsThreeCycle := by
      have hp3_mod : p % 3 = 1 ∨ p % 3 = 2 := by
        have hdvd3 : ¬ 3 ∣ p := fun h => by
          rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h3
          · revert h1; decide
          · omega
        omega
      have hφcp_ne1 : (φ c) ^ p ≠ 1 := by
        intro h1
        have hdvd : orderOf (φ c) ∣ p := orderOf_dvd_of_pow_eq_one h1
        rw [hφc_3.orderOf] at hdvd
        rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1' | h3
        · revert h1'; decide
        · omega
      have hφcp_3 : ((φ c) ^ p).IsThreeCycle := by
        rcases hp3_mod with hm | hm
        · have heq : (φ c) ^ p = φ c := by
            rw [← Nat.div_add_mod p 3, hm, pow_add, pow_mul, ← hφc_3.orderOf,
              pow_orderOf_eq_one, one_pow, one_mul, pow_one]
          rwa [heq]
        · have heq : (φ c) ^ p = (φ c) ^ 2 := by
            rw [← Nat.div_add_mod p 3, hm, pow_add, pow_mul, ← hφc_3.orderOf,
              pow_orderOf_eq_one, one_pow, one_mul]
          rw [heq, sq]
          exact hφc_3.isThreeCycle_sq
      have hsupp_cp : ((c.1 : Perm α) ^ p).supportFinset = T := by
        ext a
        rw [mem_supportFinset_iff]
        by_cases haS : a ∈ S
        · have hnotT : a ∉ T := fun h => (Finset.mem_compl.mp h) haS
          simp [hcp_fixS a haS, hnotT]
        · have haT : a ∈ T := Finset.mem_compl.mpr haS
          have hmem_supp : (⟨a, haT⟩ : T) ∈ ((φ c) ^ p).supportFinset := by
            have hsub : ((φ c) ^ p).supportFinset = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [hφcp_3.card_supportFinset, Fintype.card_coe, hT_card]
            rw [hsub]
            exact Finset.mem_univ _
          rw [mem_supportFinset_iff] at hmem_supp
          have hpow_apply : (((φ c) ^ p) ⟨a, haT⟩).1 = ((c.1 : Perm α) ^ p) a := by
            have hpow : (φ c) ^ p = φ (c ^ p) := (map_pow φ c p).symm
            rw [hpow]
            rfl
          simp only [haT, iff_true]
          intro heq
          apply hmem_supp
          exact Subtype.ext (hpow_apply.trans heq)
      rw [← card_supportFinset_eq_three_iff, hsupp_cp, hT_card]
    exact hno3 ((c.1 : Perm α) ^ p) (G.pow_mem c.1.2 p) hcp_3

theorem jordan_prime_cycle_alternatingGroup_le_aux (p : ℕ) (hp : p.Prime) :
    ∀ k : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
      (_ : IsPreprimitive G α) {g : Perm α} (_ : g ∈ G) (_ : g.IsCycle)
      (_ : g.supportFinset.card = p) (_ : Nat.card α = p + 3 + k),
      alternatingGroup α ≤ G := by
  intro k
  induction k with
  | zero =>
    intro α _ _ G hG g hg hcyc hgp hcard
    rw [add_zero] at hcard
    have hp_cases : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := fun h => by rw [h] at hp; revert hp; decide
      omega
    rcases hp_cases with rfl | rfl | hp5
    · exact (le_top : alternatingGroup α ≤ ⊤).trans
        (subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG g
          (card_supportFinset_eq_two.mp hgp) hg).ge
    · exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
        (card_supportFinset_eq_three_iff.mp hgp) hg
    · exact jordan_prime_cycle_base hG hp hp5 hcard hg hcyc hgp
  | succ k ih =>
    intro α _ _ G hG g hg hcyc hgp hcard
    have hlt : g.supportFinset.card < Nat.card α := by
      rw [hgp, hcard]
      omega
    have hmp := isMultiplyPreprimitive_of_prime_cycle hG hg hcyc (hgp.symm ▸ hp) hlt
    have hm_eq : Nat.card α - g.supportFinset.card + 1 = k + 5 := by
      rw [hgp, hcard]
      omega
    rw [hm_eq] at hmp
    have hcompl_pos : 0 < g.supportFinsetᶜ.card := by
      rw [Finset.card_compl, Fintype.card_eq_nat_card]
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcompl_pos
    have ha_fix : g a = a := notMem_supportFinset_iff.mp (Finset.mem_compl.mp ha)
    let Ga := stabilizer G a
    let α' := ofStabilizer G a
    let : Fintype α' := Fintype.ofFinite α'
    let : DecidableEq α' := Classical.decEq α'
    have hcard' : Nat.card α' = p + 3 + k := by
      have hcompl' : Nat.card α' + 1 = Nat.card α := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have heq : α' ⊕ Unit ≃ α :=
          { toFun := Sum.elim Subtype.val (fun _ => a)
            invFun := fun x => if hx : x = a then Sum.inr () else Sum.inl ⟨x, hx⟩
            left_inv := fun s => by
              cases s with
              | inl x =>
                have hx : x.1 ≠ a := x.2
                simp [hx]
              | inr u => simp
            right_inv := fun x => by
              by_cases hx : x = a <;> simp [hx] }
        rw [← Fintype.card_congr heq, Fintype.card_sum, Fintype.card_unit]
      omega
    have hmp_a : IsMultiplyPreprimitive Ga α' (k + 4) :=
      @isMultiplyPreprimitive_ofStabilizer G α _ _ hG.toIsPretransitive (k + 4) a hmp
    have : IsPreprimitive Ga α' := by
      have hα'_le : ((k + 4 : ℕ) : ENat) ≤ ENat.card α' := by
        rw [ENat.card_eq_coe_natCard, Nat.cast_le, hcard']
        have := hp.two_le
        omega
      have h1 : IsMultiplyPreprimitive Ga α' 1 :=
        isMultiplyPreprimitive_of_le Ga α' hmp_a (by omega : 1 ≤ k + 4) hα'_le
      rw [← isPreprimitive_of_fixingSubgroup_empty_iff]
      exact h1.isPreprimitive_ofFixingSubgroup (by simp)
    let ψa : Ga →* Perm α' := MulAction.toPermHom Ga α'
    let G' : Subgroup (Perm α') := ψa.range
    let f : α' →ₑ[ψa.rangeRestrict] α' :=
      { toFun := id
        map_smul' := fun _ _ => rfl }
    have hG'_prim : IsPreprimitive G' α' :=
      IsPreprimitive.of_surjective (f := f) Function.surjective_id
    let ga : Ga := ⟨⟨g, hg⟩, ha_fix⟩
    let g' : Perm α' := ψa ga
    have hg' : g' ∈ G' := ⟨ga, rfl⟩
    have hg'_cyc : g'.IsCycle := by
      obtain ⟨b, hb, hbc⟩ := hcyc
      have hba : b ≠ a := fun h => by subst h; exact hb ha_fix
      refine ⟨⟨b, hba⟩, ?_, ?_⟩
      · intro h
        apply hb
        exact congrArg Subtype.val h
      · intro ⟨y, hy⟩ hy_ne
        have hy_ne' : g y ≠ y := fun h => hy_ne (Subtype.ext h)
        obtain ⟨i, hi⟩ := hbc hy_ne'
        refine ⟨i, Subtype.ext ?_⟩
        change ((g' ^ i) ⟨b, hba⟩).1 = y
        have hpow : ∀ n : ℤ, ((g' ^ n) ⟨b, hba⟩).1 = (g ^ n) b := by
          intro n
          induction n using Int.induction_on with
          | zero => rfl
          | succ n ihn =>
            rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
            change g ((g' ^ (n : ℤ)) ⟨b, hba⟩).1 = _
            rw [ihn, zpow_add, zpow_one, Perm.mul_apply]
          | pred n ihn =>
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
            change g⁻¹ ((g' ^ (-n : ℤ)) ⟨b, hba⟩).1 = _
            rw [ihn, zpow_add, zpow_neg_one, Perm.mul_apply]
        rw [hpow i]
        exact hi
    have hg'_supp : g'.supportFinset.card = p := by
      rw [← hgp]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro ⟨x, hx⟩ hmem
        rw [mem_supportFinset_iff] at hmem ⊢
        intro h; apply hmem; exact Subtype.ext h
      · intro ⟨x, _⟩ _ ⟨y, _⟩ _ hxy
        exact Subtype.ext hxy
      · intro x hx
        have hxa : x ≠ a := fun h => by subst h; exact mem_supportFinset_iff.mp hx ha_fix
        refine ⟨⟨x, hxa⟩, ?_, rfl⟩
        rw [mem_supportFinset_iff] at hx ⊢
        intro h; apply hx; exact congrArg Subtype.val h
    have halt' : alternatingGroup α' ≤ G' := ih hG'_prim hg' hg'_cyc hg'_supp hcard'
    have hcard'_ge3 : 3 ≤ Fintype.card α' := by
      rw [← Nat.card_eq_fintype_card, hcard']
      have := hp.two_le
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard'_ge3
    have e3 : Fin 3 ≃ t := (t.equivFinOfCardEq ht_card).symm
    let x0 := (e3 0).1
    let x1 := (e3 1).1
    let x2 := (e3 2).1
    have hx01 : x0 ≠ x1 := fun h => by
      have := e3.injective (Subtype.ext h); revert this; decide
    have hx12 : x1 ≠ x2 := fun h => by
      have := e3.injective (Subtype.ext h); revert this; decide
    have hx02 : x0 ≠ x2 := fun h => by
      have := e3.injective (Subtype.ext h); revert this; decide
    let σ : Perm α' := Equiv.swap x1 x0 * Equiv.swap x1 x2
    have hσ3 : σ.IsThreeCycle := isThreeCycle_swap_mul_swap_same hx01.symm hx12 hx02
    have hσ_alt : σ ∈ alternatingGroup α' := by
      rw [mem_alternatingGroup]
      exact hσ3.sign
    obtain ⟨ca, hca⟩ := halt' hσ_alt
    have hca3 : (ca.1 : Perm α).IsThreeCycle := by
      rw [← card_supportFinset_eq_three_iff, ← hσ3.card_supportFinset]
      refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
      · intro x hx
        rw [mem_supportFinset_iff] at hx ⊢
        intro h
        apply hx
        have hψ : ψa ca x = σ x := congrArg (fun f : Perm α' => f x) hca
        rw [← hψ]
        exact Subtype.ext h
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro y hy
        rw [mem_supportFinset_iff] at hy
        have hya : y ≠ a := fun h => by
          subst h
          exact hy ca.2
        refine ⟨⟨y, hya⟩, ?_, rfl⟩
        rw [mem_supportFinset_iff]
        have hψ : ψa ca ⟨y, hya⟩ = σ ⟨y, hya⟩ := congrArg (fun f : Perm α' => f ⟨y, hya⟩) hca
        intro h
        apply hy
        have h1 : (ψa ca ⟨y, hya⟩).1 = (ca.1 : Perm α) y := rfl
        rw [← h1, hψ, h]
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG hca3 ca.1.2

/-- Jordan's `p`-cycle theorem (1873): if `G ≤ Equiv.Perm (Fin n)` is primitive and contains
a `p`-cycle where `p` is prime and `p ≤ n - 3`, then `alternatingGroup (Fin n) ≤ G`. -/
theorem jordan_prime_cycle_alternatingGroup_le {n : ℕ} {G : Subgroup (Perm (Fin n))}
    (hG : IsPreprimitive G (Fin n)) {g : Perm (Fin n)} (hg : g ∈ G) (hcyc : g.IsCycle)
    (hp : Nat.Prime g.supportFinset.card) (hle : g.supportFinset.card ≤ n - 3) :
    alternatingGroup (Fin n) ≤ G := by
  have hn : g.supportFinset.card + 3 ≤ n := by
    have := hp.two_le
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  exact jordan_prime_cycle_alternatingGroup_le_aux g.supportFinset.card hp k hG hg hcyc rfl
    (by rw [Nat.card_fin]; exact hk)

end JordanTransitive
