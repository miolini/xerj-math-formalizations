module

public import Mathlib.Tactic

/-!
# Rédei's Theorem

This file formalizes Rédei's theorem (1934): every finite tournament on a nonempty
vertex set has an odd number of Hamiltonian directed paths (and in particular,
at least one Hamiltonian directed path).

## Proof Overview
1. For any irreflexive directed relation `D` on a nonempty finite type `V`, the number
   of Hamiltonian directed paths of the complement relation `Dᶜ` has the same parity as
   the number of Hamiltonian directed paths of `D`, proved via inclusion-exclusion
   over the arc set of `D` and a fixed-point-free involution (swapping the first two
   maximal `D`-blocks) on any proper subset of path arcs.
2. Reversing a single arc `u → v` of a tournament `T` to `v → u` preserves the parity
   of the number of Hamiltonian directed paths, by applying (1) to `D = T \ {(u, v)}`.
3. Every tournament can be transformed into a transitive tournament by finitely many
   single-arc reversals, and a transitive tournament has a unique Hamiltonian path.
-/

public section

namespace RedeiTheorem

/-- A directed graph `T` on `V` is a tournament if it is irreflexive and for all distinct
vertices `u ≠ v`, exactly one of `T u v` or `T v u` holds. -/
def IsTournament {V : Type*} (T : V → V → Prop) : Prop :=
  (∀ v, ¬ T v v) ∧ (∀ u v, u ≠ v → (T u v ↔ ¬ T v u))

/-- A Hamiltonian directed path in a directed graph `D` on `V` is a bijection
`p : Fin (Fintype.card V) ≃ V` such that `D (p i) (p (i + 1))` holds for every
adjacent pair of indices. -/
def IsHamPath {V : Type*} [Fintype V] (D : V → V → Prop)
    (p : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i : Fin (Fintype.card V), (hi : i.1 + 1 < Fintype.card V) → D (p i) (p ⟨i.1 + 1, hi⟩)

section Helpers

open Classical

/-- The finset of all Hamiltonian directed paths of `D` on `V`. -/
noncomputable def hamPaths {V : Type*} [Fintype V] (D : V → V → Prop) :
    Finset (Fin (Fintype.card V) ≃ V) :=
  Finset.univ.filter (IsHamPath D)

/-- The complement directed relation of `D`: `u ≠ v ∧ ¬ D u v`. -/
def complRel {V : Type*} (D : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ D u v

/-- The reverse directed relation of `D`: `D v u`. -/
def revRel {V : Type*} (D : V → V → Prop) (u v : V) : Prop :=
  D v u

private lemma even_card_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s)
    (hf_ne : ∀ x ∈ s, f x ≠ x)
    (hf_inv : ∀ x ∈ s, f (f x) = x) :
    Even s.card := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [← hcard]
    · have hfx_mem : f x ∈ s := hf_mem x hx
      have hfx_ne : f x ≠ x := hf_ne x hx
      let s' : Finset α := (s.erase x).erase (f x)
      have hs'_card : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
        rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hx]
        have h2 : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨x, hx, f x, hfx_mem, hfx_ne.symm⟩
        omega
      have hs'_even : Even s'.card := by
        apply ih s'.card (by omega) s'
        · intro y hy
          have hy_s : y ∈ s := (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
          have hy_ne1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy_ne2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf_mem y hy_s⟩⟩
          · intro hfy
            exact hy_ne2 (by rw [← hf_inv x hx, ← hfy, hf_inv y hy_s])
          · intro hfy
            exact hy_ne1 (by rw [← hfy, hf_inv y hy_s])
        · intro y hy
          exact hf_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hf_inv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · rfl
      rw [← hcard, ← hs'_card]
      exact hs'_even.add ⟨1, rfl⟩

/-- Reversing a path gives a bijection between Hamiltonian paths of `D` and `revRel D`. -/
private def revPathEquiv {V : Type*} [Fintype V] (D : V → V → Prop) :
    { p : Fin (Fintype.card V) ≃ V // IsHamPath D p } ≃
      { p : Fin (Fintype.card V) ≃ V // IsHamPath (revRel D) p } where
  toFun p :=
    ⟨Fin.revPerm.trans p.1, by
      intro i hi
      dsimp [Fin.revPerm, revRel]
      have hlt : Fintype.card V - 1 - (i.1 + 1) + 1 < Fintype.card V := by omega
      have hp := p.2 ⟨Fintype.card V - 1 - (i.1 + 1), by omega⟩ hlt
      have heq1 : (⟨Fintype.card V - 1 - (i.1 + 1), by omega⟩ : Fin (Fintype.card V)) =
          Fin.rev ⟨i.1 + 1, hi⟩ := by ext; simp [Fin.rev]; omega
      have heq2 : (⟨Fintype.card V - 1 - (i.1 + 1) + 1, hlt⟩ : Fin (Fintype.card V)) =
          Fin.rev i := by ext; simp [Fin.rev]; omega
      simpa [revRel, heq1, heq2] using hp⟩
  invFun p :=
    ⟨Fin.revPerm.trans p.1, by
      intro i hi
      dsimp [Fin.revPerm, revRel]
      have hlt : Fintype.card V - 1 - (i.1 + 1) + 1 < Fintype.card V := by omega
      have hp := p.2 ⟨Fintype.card V - 1 - (i.1 + 1), by omega⟩ hlt
      have heq1 : (⟨Fintype.card V - 1 - (i.1 + 1), by omega⟩ : Fin (Fintype.card V)) =
          Fin.rev ⟨i.1 + 1, hi⟩ := by ext; simp [Fin.rev]; omega
      have heq2 : (⟨Fintype.card V - 1 - (i.1 + 1) + 1, hlt⟩ : Fin (Fintype.card V)) =
          Fin.rev i := by ext; simp [Fin.rev]; omega
      simpa [revRel, heq1, heq2] using hp⟩
  left_inv p := by
    ext x
    simp
  right_inv p := by
    ext x
    simp

private lemma card_hamPaths_revRel {V : Type*} [Fintype V] (D : V → V → Prop) :
    (hamPaths (revRel D)).card = (hamPaths D).card := by
  classical
  have h1 : (hamPaths D).card = Fintype.card { p : Fin (Fintype.card V) ≃ V // IsHamPath D p } := by
    rw [hamPaths, Fintype.card_subtype]
  have h2 : (hamPaths (revRel D)).card =
      Fintype.card { p : Fin (Fintype.card V) ≃ V // IsHamPath (revRel D) p } := by
    rw [hamPaths, Fintype.card_subtype]
  rw [h1, h2]
  exact (Fintype.card_congr (revPathEquiv D)).symm

/-- The finset of consecutive arcs `(p i, p (i + 1))` of a bijection `p : Fin n ≃ V`. -/
private noncomputable def pathArcs {V : Type*} [Fintype V] (p : Fin (Fintype.card V) ≃ V) :
    Finset (V × V) :=
  (Finset.univ.filter (fun i : Fin (Fintype.card V) => i.1 + 1 < Fintype.card V)).image
    (fun i => if hi : i.1 + 1 < Fintype.card V then (p i, p ⟨i.1 + 1, hi⟩) else (p i, p i))

private lemma mem_pathArcs {V : Type*} [Fintype V] (p : Fin (Fintype.card V) ≃ V) (e : V × V) :
    e ∈ pathArcs p ↔
      ∃ (i : Fin (Fintype.card V)) (hi : i.1 + 1 < Fintype.card V),
        e = (p i, p ⟨i.1 + 1, hi⟩) := by
  simp only [pathArcs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩

private lemma pathArcs_inj {V : Type*} [Fintype V] [Nonempty V] :
    Function.Injective (pathArcs (V := V)) := by
  intro p q hpq
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have hinj : ∀ k : ℕ, ∀ hk : k < Fintype.card V, p ⟨k, hk⟩ = q ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_cases h1 : 1 < Fintype.card V
      · have hp0 : p ⟨0, hk⟩ ∉ (pathArcs p).image Prod.snd := by
          intro hmem
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨e, he, hes⟩
          rw [mem_pathArcs] at he
          rcases he with ⟨i, hi, rfl⟩
          have : (⟨i.1 + 1, hi⟩ : Fin (Fintype.card V)) = ⟨0, hk⟩ := p.injective hes
          simp only [Fin.ext_iff] at this
          omega
        have hq0 : q ⟨0, hk⟩ ∉ (pathArcs q).image Prod.snd := by
          intro hmem
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨e, he, hes⟩
          rw [mem_pathArcs] at he
          rcases he with ⟨i, hi, rfl⟩
          have : (⟨i.1 + 1, hi⟩ : Fin (Fintype.card V)) = ⟨0, hk⟩ := q.injective hes
          simp only [Fin.ext_iff] at this
          omega
        rw [← hpq] at hq0
        by_contra hne
        have hmem_p : ∃ j : Fin (Fintype.card V), p j = q ⟨0, hk⟩ := ⟨p.symm (q ⟨0, hk⟩), by simp⟩
        rcases hmem_p with ⟨j, hj⟩
        have hj0 : j.1 ≠ 0 := by
          intro h0
          apply hne
          have : j = ⟨0, hk⟩ := by ext; exact h0
          calc p ⟨0, hk⟩ = p j := by rw [this]
            _ = q ⟨0, hk⟩ := hj
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hjm1 : j.1 - 1 + 1 < Fintype.card V := by omega
        have he_mem : (p ⟨j.1 - 1, by omega⟩, p ⟨j.1 - 1 + 1, hjm1⟩) ∈ pathArcs p :=
          (mem_pathArcs p _).mpr ⟨⟨j.1 - 1, by omega⟩, hjm1, rfl⟩
        have hsnd : (⟨j.1 - 1 + 1, hjm1⟩ : Fin (Fintype.card V)) = j := by ext; dsimp; omega
        apply hq0
        rw [Finset.mem_image]
        exact ⟨_, he_mem, by simp [hsnd, hj]⟩
      · have huniq : Fintype.card V = 1 := by omega
        have hsub : Subsingleton (Fin (Fintype.card V)) := by
          rw [Fin.subsingleton_iff_le_one]; omega
        have heq : p = q := by
          ext i
          have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim _ _
        rw [heq]
    | succ k ih =>
      intro hk
      have hk' : k < Fintype.card V := by omega
      have ihk := ih hk'
      have he_mem : (p ⟨k, hk'⟩, p ⟨k + 1, hk⟩) ∈ pathArcs p :=
        (mem_pathArcs p _).mpr ⟨⟨k, hk'⟩, hk, rfl⟩
      rw [hpq, mem_pathArcs] at he_mem
      rcases he_mem with ⟨i, hi, heq⟩
      have h1 : q i = p ⟨k, hk'⟩ := (Prod.ext_iff.mp heq).1.symm
      rw [ihk] at h1
      have hi_eq : i = ⟨k, hk'⟩ := q.injective h1
      have h2 : p ⟨k + 1, hk⟩ = q ⟨i.1 + 1, hi⟩ := (Prod.ext_iff.mp heq).2
      have hi1 : (⟨i.1 + 1, hi⟩ : Fin (Fintype.card V)) = ⟨k + 1, hk⟩ := by
        ext; simp [hi_eq]
      rw [h2, hi1]
  ext i
  exact hinj i.1 i.2

private lemma card_pathArcs {V : Type*} [Fintype V] [Nonempty V]
    (p : Fin (Fintype.card V) ≃ V) :
    (pathArcs p).card = Fintype.card V - 1 := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  rw [pathArcs, Finset.card_image_of_injOn]
  · have hbij : (Finset.univ.filter (fun i : Fin (Fintype.card V) => i.1 + 1 < Fintype.card V)).card =
        Fintype.card (Fin (Fintype.card V - 1)) := by
      refine Finset.card_bij (fun i hi => ⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
      · intro i _; simp
      · intro i _ j _ h; exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card V - 1) → ℕ) h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp; omega, by ext; rfl⟩
    rw [hbij, Fintype.card_fin]
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    simp only [hi, ↓reduceDIte, hj] at hij
    exact p.injective (Prod.ext_iff.mp hij).1

private def swapPrefixFun (j m k : ℕ) : ℕ :=
  if k ≤ m - j - 1 then k + (j + 1)
  else if k ≤ m then k - (m - j)
  else k

private lemma swapPrefixFun_lt {j m n k : ℕ} (hjm : j < m) (hm : m < n) (hk : k < n) :
    swapPrefixFun j m k < n := by
  dsimp [swapPrefixFun]
  split_ifs <;> omega

private lemma swapPrefixFun_inv {j m k : ℕ} (hjm : j < m) :
    swapPrefixFun (m - j - 1) m (swapPrefixFun j m k) = k := by
  dsimp [swapPrefixFun]
  split_ifs <;> omega

private def swapPrefixEquiv (j m n : ℕ) (hjm : j < m) (hm : m < n) : Equiv.Perm (Fin n) where
  toFun k := ⟨swapPrefixFun j m k.1, swapPrefixFun_lt hjm hm k.2⟩
  invFun k := ⟨swapPrefixFun (m - j - 1) m k.1, swapPrefixFun_lt (by omega) hm k.2⟩
  left_inv k := by ext; exact swapPrefixFun_inv hjm
  right_inv k := by
    ext
    have h1 : m - (m - j - 1) - 1 = j := by omega
    have := swapPrefixFun_inv (j := m - j - 1) (m := m) (k := k.1) (by omega)
    simpa [h1] using this

private lemma even_card_of_not_hamPath {V : Type*} [Fintype V] [Nonempty V]
    (F : Finset (V × V)) (hF : ¬ ∃ p : Fin (Fintype.card V) ≃ V, pathArcs p = F) :
    Even (Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => F ⊆ pathArcs p)).card := by
  classical
  let n := Fintype.card V
  let S : Finset (Fin n ≃ V) := Finset.univ.filter (fun p => F ⊆ pathArcs p)
  have hgap_ex : ∀ p ∈ S, ∃ i : ℕ, ∃ hi : i + 1 < n, (p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ∉ F := by
    intro p hp
    have hpF : F ⊆ pathArcs p := (Finset.mem_filter.mp hp).2
    have hne : F ≠ pathArcs p := fun h => hF ⟨p, h.symm⟩
    have hss : F ⊂ pathArcs p := ssubset_iff_subset_ne.mpr ⟨hpF, hne⟩
    obtain ⟨e, he_p, he_F⟩ := Finset.exists_of_ssubset hss
    rw [mem_pathArcs] at he_p
    rcases he_p with ⟨i, hi, rfl⟩
    exact ⟨i.1, hi, he_F⟩
  let firstGap (p : Fin n ≃ V) : ℕ :=
    if hp : p ∈ S then Nat.find (hgap_ex p hp) else 0
  have hsecond_ex : ∀ p (hp : p ∈ S),
      ∃ m : ℕ, firstGap p < m ∧ m < n ∧
        (∀ hm : m + 1 < n, (p ⟨m, by omega⟩, p ⟨m + 1, hm⟩) ∉ F) := by
    intro p hp
    have hfg : firstGap p = Nat.find (hgap_ex p hp) := by simp only [firstGap, hp, ↓reduceDIte]
    obtain ⟨h1, _⟩ := Nat.find_spec (hgap_ex p hp)
    refine ⟨n - 1, ?_, ?_, ?_⟩
    · rw [hfg]; omega
    · have : 0 < n := Fintype.card_pos; omega
    · intro hm; omega
  let secondGap (p : Fin n ≃ V) : ℕ :=
    if hp : p ∈ S then Nat.find (hsecond_ex p hp) else 0
  let φ (p : Fin n ≃ V) : Fin n ≃ V :=
    if hp : p ∈ S then
      let j := firstGap p
      let m := secondGap p
      have hjm : j < m := by
        dsimp [j, m]
        rw [show secondGap p = Nat.find (hsecond_ex p hp) by simp only [secondGap, hp, ↓reduceDIte]]
        exact (Nat.find_spec (hsecond_ex p hp)).1
      have hm : m < n := by
        dsimp [m]
        rw [show secondGap p = Nat.find (hsecond_ex p hp) by simp only [secondGap, hp, ↓reduceDIte]]
        exact (Nat.find_spec (hsecond_ex p hp)).2.1
      (swapPrefixEquiv j m n hjm hm).trans p
    else p
  have hφ_mem : ∀ p ∈ S, φ p ∈ S := by
    intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set j := firstGap p
    set m := secondGap p
    have hspec1 := Nat.find_spec (hgap_ex p hp)
    have hspec2 := Nat.find_spec (hsecond_ex p hp)
    have hj_eq : j = Nat.find (hgap_ex p hp) := by simp only [j, firstGap, hp, ↓reduceDIte]
    have hm_eq : m = Nat.find (hsecond_ex p hp) := by simp only [m, secondGap, hp, ↓reduceDIte]
    have hj1 : j + 1 < n := by rw [hj_eq]; exact hspec1.1
    have hj_not : (p ⟨j, by omega⟩, p ⟨j + 1, hj1⟩) ∉ F := by simp only [hj_eq]; exact hspec1.2
    have hjm : j < m := by rw [hm_eq]; exact hspec2.1
    have hm : m < n := by rw [hm_eq]; exact hspec2.2.1
    have hm_not : ∀ hm1 : m + 1 < n, (p ⟨m, by omega⟩, p ⟨m + 1, hm1⟩) ∉ F := by
      simp only [hm_eq]; exact hspec2.2.2
    have hφ_p : φ p = (swapPrefixEquiv j m n hjm hm).trans p := by
      dsimp [φ]; split_ifs; rfl
    rw [hφ_p]
    intro e heF
    have he_p : e ∈ pathArcs p := (Finset.mem_filter.mp hp).2 heF
    rw [mem_pathArcs] at he_p
    rcases he_p with ⟨k, hk, rfl⟩
    have hkj : k.1 ≠ j := by
      intro h
      apply hj_not
      have : k = ⟨j, by omega⟩ := by ext; exact h
      simpa [this] using heF
    have hkm : k.1 ≠ m := by
      intro h
      have hm1 : m + 1 < n := by omega
      apply hm_not hm1
      have : k = ⟨m, by omega⟩ := by ext; exact h
      simpa [this] using heF
    rw [mem_pathArcs]
    by_cases hk1 : k.1 < j
    · have hk' : k.1 + (m - j) + 1 < n := by omega
      refine ⟨⟨k.1 + (m - j), by omega⟩, hk', ?_⟩
      simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun]
      have hcond1 : ¬ (k.1 + (m - j) ≤ m - j - 1) := by omega
      have hcond2 : k.1 + (m - j) ≤ m := by omega
      have hcond3 : ¬ (k.1 + (m - j) + 1 ≤ m - j - 1) := by omega
      have hcond4 : k.1 + (m - j) + 1 ≤ m := by omega
      simp only [hcond1, ↓reduceIte, hcond2, hcond3, hcond4]
      have h1 : k.1 + (m - j) - (m - j) = k.1 := by omega
      have h2 : k.1 + (m - j) + 1 - (m - j) = k.1 + 1 := by omega
      congr 1 <;> congr 1 <;> ext <;> simp [h1, h2]
    · by_cases hk2 : k.1 < m
      · have hk_gt : j < k.1 := by omega
        have hk' : k.1 - (j + 1) + 1 < n := by omega
        refine ⟨⟨k.1 - (j + 1), by omega⟩, hk', ?_⟩
        simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun]
        have hcond1 : k.1 - (j + 1) ≤ m - j - 1 := by omega
        have hcond2 : k.1 - (j + 1) + 1 ≤ m - j - 1 := by omega
        simp only [hcond1, ↓reduceIte, hcond2]
        have h1 : k.1 - (j + 1) + (j + 1) = k.1 := by omega
        have h2 : k.1 - (j + 1) + 1 + (j + 1) = k.1 + 1 := by omega
        congr 1 <;> congr 1 <;> ext <;> simp [h1, h2]
      · have hk_gt : m < k.1 := by omega
        refine ⟨k, hk, ?_⟩
        simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun]
        have hcond1 : ¬ (k.1 ≤ m - j - 1) := by omega
        have hcond2 : ¬ (k.1 ≤ m) := by omega
        have hcond3 : ¬ (k.1 + 1 ≤ m - j - 1) := by omega
        have hcond4 : ¬ (k.1 + 1 ≤ m) := by omega
        simp only [hcond1, ↓reduceIte, hcond2, hcond3, hcond4]
        rfl
  apply even_card_of_involution S φ hφ_mem
  · intro p hp heq
    dsimp [φ] at heq
    simp only [hp, ↓reduceDIte] at heq
    have h0 : 0 < n := Fintype.card_pos
    have heq0 := Equiv.ext_iff.mp heq ⟨0, h0⟩
    simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun] at heq0
    have hjm : firstGap p < secondGap p := by
      rw [show secondGap p = Nat.find (hsecond_ex p hp) by simp only [secondGap, hp, ↓reduceDIte]]
      exact (Nat.find_spec (hsecond_ex p hp)).1
    have hcond : 0 ≤ secondGap p - firstGap p - 1 := by omega
    simp only [hcond, ↓reduceIte] at heq0
    have hinj := p.injective heq0
    simp only [Fin.ext_iff] at hinj
    omega
  · intro p hp
    have hφ_mem_p : φ p ∈ S := hφ_mem p hp
    set j := firstGap p
    set m := secondGap p
    have hspec1 := Nat.find_spec (hgap_ex p hp)
    have hspec2 := Nat.find_spec (hsecond_ex p hp)
    have hj_eq : j = Nat.find (hgap_ex p hp) := by simp only [j, firstGap, hp, ↓reduceDIte]
    have hm_eq : m = Nat.find (hsecond_ex p hp) := by simp only [m, secondGap, hp, ↓reduceDIte]
    have hjm : j < m := by rw [hm_eq]; exact hspec2.1
    have hm : m < n := by rw [hm_eq]; exact hspec2.2.1
    have hpF : F ⊆ pathArcs p := (Finset.mem_filter.mp hp).2
    have hφ_eq : φ p = (swapPrefixEquiv j m n hjm hm).trans p := by
      dsimp [φ]
      split_ifs
      rfl
    have hfg_φ : firstGap (φ p) = m - j - 1 := by
      rw [show firstGap (φ p) = Nat.find (hgap_ex (φ p) hφ_mem_p) by
        simp only [firstGap, hφ_mem_p, ↓reduceDIte]]
      rw [Nat.find_eq_iff]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · intro hmem
        have hmem_p := hpF hmem
        rw [mem_pathArcs] at hmem_p
        rcases hmem_p with ⟨i, hi, heq⟩
        have h2 := (Prod.ext_iff.mp heq).2
        rw [hφ_eq] at h2
        simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun] at h2
        have hc1 : ¬ (m - j - 1 + 1 ≤ m - j - 1) := by omega
        have hc2 : m - j - 1 + 1 ≤ m := by omega
        simp only [hc1, ↓reduceIte, hc2] at h2
        have hi0 : (⟨i.1 + 1, hi⟩ : Fin n) = ⟨0, by omega⟩ := by
          apply p.injective
          convert h2.symm using 2
          ext; dsimp; omega
        simp only [Fin.ext_iff] at hi0
        omega
      · intro k hk
        push Not
        intro hk1
        rw [hφ_eq]
        simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun]
        have hc1 : k ≤ m - j - 1 := by omega
        have hc2 : k + 1 ≤ m - j - 1 := by omega
        simp only [hc1, ↓reduceIte, hc2]
        have hlt_m : k + (j + 1) < m := by omega
        have hgt_j : j < k + (j + 1) := by omega
        by_contra hnot
        have hm_le : m ≤ k + (j + 1) := by
          rw [hm_eq]
          apply Nat.find_min' (hsecond_ex p hp)
          refine ⟨hgt_j, by omega, fun _ => ?_⟩
          have hidx : k + (j + 1) + 1 = k + 1 + (j + 1) := by omega
          intro hmem; apply hnot; simpa [hidx] using hmem
        omega
    have hsg_φ : secondGap (φ p) = m := by
      rw [show secondGap (φ p) = Nat.find (hsecond_ex (φ p) hφ_mem_p) by
        simp only [secondGap, hφ_mem_p, ↓reduceDIte]]
      rw [Nat.find_eq_iff]
      refine ⟨⟨by omega, hm, ?_⟩, ?_⟩
      · intro hm1 hmem
        have hmem_p := hpF hmem
        rw [mem_pathArcs] at hmem_p
        rcases hmem_p with ⟨i, hi, heq⟩
        rw [hφ_eq] at heq
        simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun] at heq
        have hc1 : ¬ (m ≤ m - j - 1) := by omega
        have hc2 : m ≤ m := le_rfl
        have hc3 : ¬ (m + 1 ≤ m - j - 1) := by omega
        have hc4 : ¬ (m + 1 ≤ m) := by omega
        simp only [hc1, ↓reduceIte, hc2, hc3, hc4] at heq
        have hi1 : i = ⟨j, by omega⟩ := by
          apply p.injective
          convert (Prod.ext_iff.mp heq).1.symm using 2
          ext; dsimp; omega
        have hi2 : (⟨i.1 + 1, hi⟩ : Fin n) = ⟨m + 1, hm1⟩ := p.injective (Prod.ext_iff.mp heq).2.symm
        simp only [Fin.ext_iff, hi1] at hi2
        omega
      · intro k hk
        push Not
        intro hk1 hk2
        have hkj' : m - j - 1 < k := by rw [← hfg_φ]; exact hk1
        have hkm' : k < m := by omega
        have hk1_lt : k + 1 < n := by omega
        refine ⟨hk1_lt, ?_⟩
        rw [hφ_eq]
        simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk, swapPrefixFun]
        have hc1 : ¬ (k ≤ m - j - 1) := by omega
        have hc2 : k ≤ m := by omega
        have hc3 : ¬ (k + 1 ≤ m - j - 1) := by omega
        have hc4 : k + 1 ≤ m := by omega
        simp only [hc1, ↓reduceIte, hc2, hc3, hc4]
        have hlt_j : k - (m - j) < j := by omega
        have hm_le_k : m - j ≤ k := by omega
        by_contra hnot
        have hj_le : j ≤ k - (m - j) := by
          rw [hj_eq]
          apply Nat.find_min' (hgap_ex p hp)
          refine ⟨by omega, ?_⟩
          intro hmem
          apply hnot
          have hidx : k - (m - j) + 1 = k + 1 - (m - j) := by omega
          convert hmem using 2
          · congr 1; ext; simp only [hj_eq, hm_eq]
          · congr 1; ext; simp only [← hj_eq]; omega
        omega
    have hφ_eq2 : φ (φ p) = (swapPrefixEquiv (m - j - 1) m n (by omega) hm).trans (φ p) := by
      have htmp : φ (φ p) = (swapPrefixEquiv (firstGap (φ p)) (secondGap (φ p)) n
          (by rw [hfg_φ, hsg_φ]; omega) (by rw [hsg_φ]; exact hm)).trans (φ p) := by
        change (if h1 : φ p ∈ S then
          (swapPrefixEquiv (firstGap (φ p)) (secondGap (φ p)) n
            (by rw [hfg_φ, hsg_φ]; omega) (by rw [hsg_φ]; exact hm)).trans (φ p)
        else φ p) = _
        split_ifs
        rfl
      simpa only [hfg_φ, hsg_φ] using htmp
    rw [hφ_eq2, hφ_eq]
    ext k
    simp only [Equiv.trans_apply, swapPrefixEquiv, Equiv.coe_fn_mk]
    congr 1
    ext
    have h1 : m - (m - j - 1) - 1 = j := by omega
    simpa [h1] using swapPrefixFun_inv (j := m - j - 1) (m := m) (k := k.1) (by omega)

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ F ∈ s.powerset, (-1 : ℤ) ^ F.card) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ih]
    · simp only [(Finset.insert_nonempty a s).ne_empty, ↓reduceIte]
      have hneg : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun F hF => ?_
        have haF : a ∉ F := fun h => ha (Finset.mem_powerset.mp hF h)
        rw [Finset.card_insert_of_notMem haF, pow_succ]
        ring
      rw [hneg, ih]
      split_ifs <;> ring
    · intro F hF G hG hFG
      have haF : a ∉ F := fun h => ha (Finset.mem_powerset.mp hF h)
      have haG : a ∉ G := fun h => ha (Finset.mem_powerset.mp hG h)
      have h1 := congrArg (fun t => t.erase a) hFG
      simpa [Finset.erase_insert haF, Finset.erase_insert haG] using h1
    · rw [Finset.disjoint_left]
      intro F hF1 hF2
      rw [Finset.mem_image] at hF2
      rcases hF2 with ⟨G, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self a G))

/-- For any irreflexive directed relation `D` on a nonempty finite type `V`,
the number of Hamiltonian paths of `complRel D` has the same parity as that of `D`. -/
private lemma card_hamPaths_complRel_zmod2 {V : Type*} [Fintype V] [Nonempty V]
    (D : V → V → Prop) (_hD : ∀ v, ¬ D v v) :
    ((hamPaths (complRel D)).card : ZMod 2) = ((hamPaths D).card : ZMod 2) := by
  classical
  let E : Finset (V × V) := Finset.univ.filter (fun e => D e.1 e.2)
  have hdisj : ∀ p : Fin (Fintype.card V) ≃ V,
      IsHamPath (complRel D) p ↔ Disjoint (pathArcs p) E := by
    intro p
    constructor
    · intro hp
      rw [Finset.disjoint_left]
      intro e he_p he_E
      rw [mem_pathArcs] at he_p
      rcases he_p with ⟨i, hi, rfl⟩
      have hcomp := hp i hi
      simp only [complRel] at hcomp
      have hD_e : D (p i) (p ⟨i.1 + 1, hi⟩) := (Finset.mem_filter.mp he_E).2
      exact hcomp.2 hD_e
    · intro hdisj_p i hi
      have hmem : (p i, p ⟨i.1 + 1, hi⟩) ∈ pathArcs p :=
        (mem_pathArcs p _).mpr ⟨i, hi, rfl⟩
      have hnotE := Finset.disjoint_left.mp hdisj_p hmem
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnotE
      refine ⟨fun heq => ?_, hnotE⟩
      have := p.injective heq
      simp only [Fin.ext_iff] at this
      omega
  have hsum_int : ((hamPaths (complRel D)).card : ℤ) =
      ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card *
        ((Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => F ⊆ pathArcs p)).card : ℤ) := by
    have h1 : ((hamPaths (complRel D)).card : ℤ) =
        ∑ p : Fin (Fintype.card V) ≃ V,
          ∑ F ∈ E.powerset, (if F ⊆ pathArcs p then (-1 : ℤ) ^ F.card else 0) := by
      rw [hamPaths, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsub : (∑ F ∈ E.powerset, if F ⊆ pathArcs p then (-1 : ℤ) ^ F.card else 0) =
          ∑ F ∈ (E ∩ pathArcs p).powerset, (-1 : ℤ) ^ F.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext F
        simp [Finset.mem_powerset, Finset.subset_inter_iff]
      rw [hsub, sum_powerset_neg_one_pow]
      have hemp : E ∩ pathArcs p = ∅ ↔ IsHamPath (complRel D) p := by
        rw [Finset.inter_comm, ← Finset.disjoint_iff_inter_eq_empty, hdisj]
      split_ifs with h1 h2 h2 <;> simp_all
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_zmod := congrArg (Int.cast (R := ZMod 2)) hsum_int
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hsum_zmod
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  simp only [hneg1, one_pow, one_mul] at hsum_zmod
  rw [hsum_zmod]
  let P_E : Finset (Finset (V × V)) := (hamPaths D).image pathArcs
  have hPE_sub : P_E ⊆ E.powerset := by
    intro F hF
    rw [Finset.mem_image] at hF
    rcases hF with ⟨p, hp, rfl⟩
    rw [Finset.mem_powerset]
    intro e he
    rw [mem_pathArcs] at he
    rcases he with ⟨i, hi, rfl⟩
    rw [hamPaths, Finset.mem_filter] at hp
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2 i hi
  rw [← Finset.sum_sdiff hPE_sub]
  have hzero : ∑ F ∈ E.powerset \ P_E,
      ((Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => F ⊆ pathArcs p)).card : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    have hnot : ¬ ∃ p : Fin (Fintype.card V) ≃ V, pathArcs p = F := by
      rintro ⟨p, rfl⟩
      have hFE : pathArcs p ∈ E.powerset := (Finset.mem_sdiff.mp hF).1
      have hp_ham : p ∈ hamPaths D := by
        rw [hamPaths, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
        have he : (p i, p ⟨i.1 + 1, hi⟩) ∈ E :=
          Finset.mem_powerset.mp hFE ((mem_pathArcs p _).mpr ⟨i, hi, rfl⟩)
        exact (Finset.mem_filter.mp he).2
      exact (Finset.mem_sdiff.mp hF).2 (Finset.mem_image_of_mem pathArcs hp_ham)
    obtain ⟨k, hk⟩ := even_card_of_not_hamPath F hnot
    rw [hk]
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [← two_mul, h2, zero_mul]
  rw [hzero, zero_add]
  have hone : ∀ F ∈ P_E,
      ((Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => F ⊆ pathArcs p)).card : ZMod 2) = 1 := by
    intro F hF
    rw [Finset.mem_image] at hF
    rcases hF with ⟨p, _, rfl⟩
    have huniq : Finset.univ.filter (fun q : Fin (Fintype.card V) ≃ V => pathArcs p ⊆ pathArcs q) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hsub
        have hcard_eq : (pathArcs p).card = (pathArcs q).card := by
          rw [card_pathArcs p, card_pathArcs q]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        exact (pathArcs_inj heq).symm
      · rintro rfl; exact Finset.Subset.rfl
    rw [huniq, Finset.card_singleton, Nat.cast_one]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_image_of_injective _ pathArcs_inj]

/-- Reversing a single arc `u → v` in a tournament `T` preserves the parity of the number
of Hamiltonian directed paths. -/
private lemma card_hamPaths_flip_zmod2 {V : Type*} [Fintype V] [Nonempty V]
    (T : V → V → Prop) (hT : IsTournament T) (u v : V) (huv : u ≠ v) (_hTuv : T u v) :
    let T' : V → V → Prop := fun x y =>
      if x = u ∧ y = v then False else if x = v ∧ y = u then True else T x y
    ((hamPaths T).card : ZMod 2) = ((hamPaths T').card : ZMod 2) := by
  classical
  intro T'
  let D : V → V → Prop := fun x y => T x y ∧ ¬ (x = u ∧ y = v)
  have hD_irrefl : ∀ w, ¬ D w w := fun w hw => hT.1 w hw.1
  have hcomp := card_hamPaths_complRel_zmod2 D hD_irrefl
  have hrev := card_hamPaths_revRel (complRel D)
  have hrev_eq : ∀ x y, revRel (complRel D) x y ↔ T x y ∨ (x = v ∧ y = u) := by
    intro x y
    simp only [revRel, complRel, D]
    constructor
    · rintro ⟨hyx, hnot⟩
      by_cases hvu : x = v ∧ y = u
      · exact Or.inr hvu
      · left
        have hxy : x ≠ y := hyx.symm
        have hT' : ¬ T y x := fun h => hnot ⟨h, fun ⟨hyu, hxv⟩ => hvu ⟨hxv, hyu⟩⟩
        exact (hT.2 x y hxy).mpr hT'
    · rintro (hTxy | ⟨hxv, hyu⟩)
      · have hxy : x ≠ y := fun h => hT.1 x (h ▸ hTxy)
        refine ⟨hxy.symm, fun ⟨hTyx, _⟩ => (hT.2 x y hxy).mp hTxy hTyx⟩
      · rw [hxv, hyu]
        refine ⟨huv, fun ⟨_, hnot⟩ => hnot ⟨rfl, rfl⟩⟩
  have hpart1 : (hamPaths T).card =
      (hamPaths D).card + (hamPaths T \ hamPaths D).card := by
    have hsub : hamPaths D ⊆ hamPaths T := by
      intro p hp
      rw [hamPaths, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, fun i hi => (hp.2 i hi).1⟩
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub]
  have hpart2 : (hamPaths T').card =
      (hamPaths D).card + (hamPaths T' \ hamPaths D).card := by
    have hsub : hamPaths D ⊆ hamPaths T' := by
      intro p hp
      rw [hamPaths, Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hDi := hp.2 i hi
      dsimp [T']
      split_ifs with h1 h2
      · exact hDi.2 h1
      · exact hDi.1
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub]
  have hpart3 : (hamPaths (revRel (complRel D))).card =
      (hamPaths D).card + (hamPaths T \ hamPaths D).card + (hamPaths T' \ hamPaths D).card := by
    have hset : hamPaths (revRel (complRel D)) =
        hamPaths D ∪ (hamPaths T \ hamPaths D) ∪ (hamPaths T' \ hamPaths D) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, hamPaths, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hp
        by_cases hDp : IsHamPath D p
        · exact Or.inl (Or.inl hDp)
        · by_cases hTp : IsHamPath T p
          · exact Or.inl (Or.inr ⟨hTp, hDp⟩)
          · right
            refine ⟨fun i hi => ?_, hDp⟩
            have hri := (hrev_eq _ _).mp (hp i hi)
            dsimp [T']
            split_ifs with h1 h2
            · -- (p i, p (i+1)) = (u, v) is impossible since ¬ IsHamPath T p? Wait:
              -- if p uses (u, v) AND (v, u), impossible!
              exfalso
              apply hTp
              intro j hj
              have hrj := (hrev_eq _ _).mp (hp j hj)
              rcases hrj with hTj | ⟨hjv, hju⟩
              · exact hTj
              · exfalso
                have hi_u : p i = u := h1.1
                have hi1_v : p ⟨i.1 + 1, hi⟩ = v := h1.2
                have hj_v : p j = v := hjv
                have hj1_u : p ⟨j.1 + 1, hj⟩ = u := hju
                have h_iu : i = ⟨j.1 + 1, hj⟩ := p.injective (hi_u.trans hj1_u.symm)
                have h_jv : j = ⟨i.1 + 1, hi⟩ := p.injective (hj_v.trans hi1_v.symm)
                simp only [Fin.ext_iff] at h_iu h_jv
                omega
            · exact hri.resolve_right h2
      · rintro ((hDp | ⟨hTp, _⟩) | ⟨hT'p, _⟩) i hi
        · exact (hrev_eq _ _).mpr (Or.inl (hDp i hi).1)
        · exact (hrev_eq _ _).mpr (Or.inl (hTp i hi))
        · have hT'i := hT'p i hi
          dsimp [T'] at hT'i
          split_ifs at hT'i with h1 h2
          · exact (hrev_eq _ _).mpr (Or.inr h2)
          · exact (hrev_eq _ _).mpr (Or.inl hT'i)
    have hd1 : Disjoint (hamPaths D) (hamPaths T \ hamPaths D) :=
      disjoint_sdiff_self_right
    have hd2 : Disjoint (hamPaths D ∪ (hamPaths T \ hamPaths D)) (hamPaths T' \ hamPaths D) := by
      rw [Finset.disjoint_union_left]
      refine ⟨disjoint_sdiff_self_right, ?_⟩
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_sdiff] at hp1 hp2
      rw [hamPaths, Finset.mem_filter] at hp1 hp2
      apply hp1.2
      rw [hamPaths, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      refine ⟨hp1.1.2 i hi, fun ⟨hiu, hiv⟩ => ?_⟩
      have hT'i := hp2.1.2 i hi
      dsimp [T'] at hT'i
      simp [hiu, hiv] at hT'i
    rw [hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hz : ((hamPaths (revRel (complRel D))).card : ZMod 2) = ((hamPaths D).card : ZMod 2) := by
    rw [hrev, hcomp]
  rw [hpart3] at hz
  have hsum_zero : ((hamPaths T \ hamPaths D).card : ZMod 2) +
      ((hamPaths T' \ hamPaths D).card : ZMod 2) = 0 := by
    push_cast at hz
    linear_combination hz
  rw [hpart1, hpart2]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination hsum_zero - ((hamPaths T' \ hamPaths D).card : ZMod 2) * h2

end Helpers

/-- **Rédei's theorem**: For any tournament `T` on a nonempty finite vertex set `V`,
the number of Hamiltonian directed paths in `T` is odd. -/
theorem redei_odd {V : Type*} [Fintype V] [Nonempty V]
    (T : V → V → Prop) (hT : IsTournament T) :
    Odd (hamPaths T).card := by
  classical
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let invCount (S : V → V → Prop) : ℕ :=
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ S (e p.2) (e p.1))).card
  have hmain : ∀ k : ℕ, ∀ S : V → V → Prop, IsTournament S → invCount S = k →
      ((hamPaths S).card : ZMod 2) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hk
      by_cases hk0 : k = 0
      · subst hk0
        have hno_inv : ∀ i j : Fin n, i < j → S (e i) (e j) := by
          intro i j hij
          have hne : e i ≠ e j := fun h => hij.ne (e.injective h)
          rw [hS.2 (e i) (e j) hne]
          intro hSji
          have hmem : (i, j) ∈ Finset.univ.filter
              (fun p : Fin n × Fin n => p.1 < p.2 ∧ S (e p.2) (e p.1)) := by
            simp [hij, hSji]
          have hpos : 0 < invCount S := Finset.card_pos.mpr ⟨(i, j), hmem⟩
          omega
        have huniq : hamPaths S = {e} := by
          ext p
          simp only [hamPaths, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hp
            have hmono : ∀ a b : Fin n, a < b → e.symm (p a) < e.symm (p b) := by
              have hstep : ∀ i : ℕ, ∀ hi : i + 1 < n,
                  e.symm (p ⟨i, by omega⟩) < e.symm (p ⟨i + 1, hi⟩) := by
                intro i hi
                have hSi := hp ⟨i, by omega⟩ hi
                by_contra hle
                have hlt : e.symm (p ⟨i + 1, hi⟩) < e.symm (p ⟨i, by omega⟩) := by
                  have hne : e.symm (p ⟨i + 1, hi⟩) ≠ e.symm (p ⟨i, by omega⟩) := by
                    intro h
                    have := p.injective (e.symm.injective h)
                    simp only [Fin.ext_iff] at this
                    omega
                  exact lt_of_le_of_ne (not_lt.mp hle) hne
                have hback := hno_inv _ _ hlt
                simp only [Equiv.apply_symm_apply] at hback
                have hne : p ⟨i, by omega⟩ ≠ p ⟨i + 1, hi⟩ := by
                  intro h; have := p.injective h; simp only [Fin.ext_iff] at this; omega
                exact ((hS.2 _ _ hne).mp hSi) hback
              intro a b hab
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
              induction d generalizing a with
              | zero =>
                have hb1 : a.1 + 1 < n := by omega
                have hb_eq : b = ⟨a.1 + 1, hb1⟩ := by ext; dsimp; omega
                rw [hb_eq]
                exact hstep a.1 hb1
              | succ d ihd =>
                have ha1 : a.1 + 1 < n := by omega
                have h1 := hstep a.1 ha1
                have h2 := ihd ⟨a.1 + 1, ha1⟩ (by rw [Fin.lt_def]; dsimp; omega) (by dsimp; omega)
                exact lt_trans h1 h2
            have hsm : StrictMono (p.trans e.symm) := hmono
            have hsm_symm : StrictMono (p.trans e.symm).symm := by
              intro a b hab
              by_contra hle
              rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
              · exact hab.ne ((p.trans e.symm).symm.injective heq).symm
              · exact hab.not_gt (by simpa using hsm hlt)
            ext x
            have h1 : x ≤ e.symm (p x) := hsm.id_le x
            have h2 : e.symm (p x) ≤ x := by
              have := hsm.monotone (hsm_symm.id_le x)
              simpa [Equiv.trans_apply] using this
            exact e.symm.injective (by simpa using le_antisymm h2 h1)
          · rintro rfl
            intro i hi
            exact hno_inv i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
        rw [huniq, Finset.card_singleton, Nat.cast_one]
      · have hpos : 0 < invCount S := by omega
        obtain ⟨⟨i, j⟩, hij_mem⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij_mem
        rcases hij_mem with ⟨hij, hSji⟩
        have hne : e j ≠ e i := fun h => hij.ne (e.injective h).symm
        let S' : V → V → Prop := fun x y =>
          if x = e j ∧ y = e i then False else if x = e i ∧ y = e j then True else S x y
        have hS' : IsTournament S' := by
          refine ⟨fun w => ?_, fun x y hxy => ?_⟩
          · dsimp [S']
            split_ifs with h1 h2
            · exact id
            · intro _; exact hne (h2.1.symm.trans h2.2).symm
            · exact hS.1 w
          · dsimp [S']
            split_ifs with h1 h2 h3 h4 <;> simp_all [hS.2 x y hxy, hne.symm]
        have hinv_eq :
            Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ S' (e p.2) (e p.1)) =
              (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ S (e p.2) (e p.1))).erase (i, j) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          constructor
          · rintro ⟨hab, hS'ba⟩
            dsimp [S'] at hS'ba
            split_ifs at hS'ba with h1 h2
            · exfalso
              have ha : a = j := e.injective h2.2
              have hb : b = i := e.injective h2.1
              omega
            · refine ⟨fun ⟨hai, hbj⟩ => h1 ⟨by rw [hbj], by rw [hai]⟩, hab, hS'ba⟩
          · rintro ⟨hne_ij, hab, hSba⟩
            refine ⟨hab, ?_⟩
            dsimp [S']
            split_ifs with h1 h2
            · exact hne_ij ⟨e.injective h1.2, e.injective h1.1⟩
            · exact hSba
        have hij_in : (i, j) ∈ Finset.univ.filter
            (fun p : Fin n × Fin n => p.1 < p.2 ∧ S (e p.2) (e p.1)) := by
          simp [hij, hSji]
        have hinv_lt : invCount S' < k := by
          have hinv_card : invCount S' =
              ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ S (e p.2) (e p.1))).erase (i, j)).card := by
            dsimp [invCount]
            convert congrArg Finset.card hinv_eq
          rw [hinv_card, Finset.card_erase_of_mem hij_in]
          have : 0 < invCount S := hpos
          dsimp [invCount] at this hk
          omega
        have hflip := card_hamPaths_flip_zmod2 S hS (e j) (e i) hne hSji
        have hih := ih (invCount S') hinv_lt S' hS' rfl
        rw [hflip]
        exact hih
  have hz := hmain (invCount T) T hT rfl
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact Nat.odd_iff.mpr hval

/-- **Rédei's theorem (existence form)**: Every finite tournament on a nonempty vertex set
has at least one Hamiltonian directed path. -/
theorem redei_exists {V : Type*} [Fintype V] [Nonempty V]
    (T : V → V → Prop) (hT : IsTournament T) :
    ∃ p : Fin (Fintype.card V) ≃ V, IsHamPath T p := by
  classical
  have hodd := redei_odd T hT
  have hpos : 0 < (hamPaths T).card := hodd.pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

end RedeiTheorem
