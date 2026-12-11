module

public import Mathlib.Combinatorics.Schnirelmann
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Mann's Theorem (Xerj Math Q2482753)

This file formalizes Mann's theorem (1942) on Schnirelmann density using Dyson's (1945)
`e`-transform method:

1. **Finite Dyson–Mann theorem (`mann_finset`)**: For finite sets `A, B : Finset ℕ` with
   `0 ∈ A`, `0 ∈ B`, `N : ℕ`, and `γ ≤ 1`, if
   `∀ m ≤ N, γ * m ≤ #{x ∈ Ioc 0 m | x ∈ A} + #{x ∈ Ioc 0 m | x ∈ B}`,
   then `γ * N ≤ #{x ∈ Ioc 0 N | x ∈ A + B}`.
2. **Mann's theorem for Schnirelmann density (`mann_theorem`)**: For sets `A, B : Set ℕ`
   with `0 ∈ A` and `0 ∈ B`,
   `min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤ schnirelmannDensity (A + B)`.
-/

open Finset
open scoped Pointwise

public section

namespace MannTheorem

/-- Counting function `A(n) = |A ∩ {1, ..., n}|` for a finite set `A : Finset ℕ`. -/
def count (A : Finset ℕ) (n : ℕ) : ℕ :=
  #{x ∈ Ioc 0 n | x ∈ A}

private lemma count_zero (A : Finset ℕ) : count A 0 = 0 := by
  simp [count]

private lemma count_mono_set {A B : Finset ℕ} (h : A ⊆ B) (n : ℕ) :
    count A n ≤ count B n := by
  unfold count
  exact Finset.card_le_card (fun x hx => by
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, h hx.2⟩)

private lemma count_mono_right (A : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    count A m ≤ count A n := by
  unfold count
  exact Finset.card_le_card (fun x hx => by
    simp only [mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩)

private lemma count_add_interval (A : Finset ℕ) {k m : ℕ} (h : k ≤ m) :
    count A m = count A k + #{x ∈ Ioc k m | x ∈ A} := by
  unfold count
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxm⟩, hxA⟩
      by_cases hxk : x ≤ k
      · exact Or.inl ⟨⟨hx0, hxk⟩, hxA⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_ge hxk, hxm⟩, hxA⟩
    · rintro (⟨⟨hx0, hxk⟩, hxA⟩ | ⟨⟨hxk, hxm⟩, hxA⟩)
      · exact ⟨⟨hx0, hxk.trans h⟩, hxA⟩
      · exact ⟨⟨lt_of_le_of_lt (Nat.zero_le k) hxk, hxm⟩, hxA⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_Ioc] at hx1 hx2
    omega

private lemma shift_card_le {A : Finset ℕ} (h0A : 0 ∈ A) {b m : ℕ} (hb : 1 ≤ b) (hbm : b ≤ m)
    (hshift : ∀ a ∈ A, a ≤ m - b → a + b ∈ A) :
    1 + count A (m - b) ≤ #{x ∈ Ioc (b - 1) m | x ∈ A} := by
  have hcard : #{a ∈ Icc 0 (m - b) | a ∈ A} = 1 + count A (m - b) := by
    unfold count
    have hdisj : Disjoint ({0} : Finset ℕ) {x ∈ Ioc 0 (m - b) | x ∈ A} := by
      rw [Finset.disjoint_singleton_left]
      simp
    have hunion : {a ∈ Icc 0 (m - b) | a ∈ A} =
        {0} ∪ {x ∈ Ioc 0 (m - b) | x ∈ A} := by
      ext x
      simp only [mem_filter, mem_Icc, mem_union, mem_singleton, mem_Ioc]
      constructor
      · rintro ⟨⟨_, hxm⟩, hxA⟩
        rcases eq_or_ne x 0 with rfl | hx0
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨Nat.pos_of_ne_zero hx0, hxm⟩, hxA⟩
      · rintro (rfl | ⟨⟨hx0, hxm⟩, hxA⟩)
        · exact ⟨⟨le_rfl, Nat.zero_le _⟩, h0A⟩
        · exact ⟨⟨Nat.zero_le _, hxm⟩, hxA⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  rw [← hcard]
  have hinj : ({a ∈ Icc 0 (m - b) | a ∈ A}).image (· + b) ⊆ {x ∈ Ioc (b - 1) m | x ∈ A} := by
    intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    simp only [mem_filter, mem_Icc, mem_Ioc] at ha ⊢
    exact ⟨⟨by omega, by omega⟩, hshift a ha.2 ha.1.2⟩
  calc #{a ∈ Icc 0 (m - b) | a ∈ A}
      = #((({a ∈ Icc 0 (m - b) | a ∈ A}).image (· + b))) :=
        (Finset.card_image_of_injective _ (fun x y h => by omega)).symm
    _ ≤ #{x ∈ Ioc (b - 1) m | x ∈ A} := Finset.card_le_card hinj

/-- If `a + b ∈ A` for all `a ∈ A` with `a < e` and all `b ∈ B ∩ [1, N]`, then
`γ * k ≤ count A k` for all `k ≤ N` with `k < e`. -/
private lemma count_A_ge_of_closed_below {A B : Finset ℕ} (h0A : 0 ∈ A) {N e : ℕ} {γ : ℝ}
    (hγ : γ ≤ 1)
    (hH : ∀ m ≤ N, γ * (m : ℝ) ≤ (count A m : ℝ) + (count B m : ℝ))
    (hclosed : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → b ≤ N → a + b ∈ A) :
    ∀ k ≤ N, k < e → γ * (k : ℝ) ≤ (count A k : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN hke
    by_cases hBk : count B k = 0
    · have h := hH k hkN
      rw [hBk, Nat.cast_zero, add_zero] at h
      exact h
    · have hS : ({b ∈ Ioc 0 k | b ∈ B}).Nonempty := by
        rw [← Finset.card_pos]
        exact Nat.pos_of_ne_zero hBk
      set b₀ := ({b ∈ Ioc 0 k | b ∈ B}).min' hS
      have hb₀_mem : b₀ ∈ {b ∈ Ioc 0 k | b ∈ B} := Finset.min'_mem _ hS
      simp only [mem_filter, mem_Ioc] at hb₀_mem
      have hb₀_pos : 1 ≤ b₀ := hb₀_mem.1.1
      have hb₀_le_k : b₀ ≤ k := hb₀_mem.1.2
      have hb₀_B : b₀ ∈ B := hb₀_mem.2
      have hB_prev : count B (b₀ - 1) = 0 := by
        unfold count
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hxB
        simp only [mem_Ioc] at hx
        have hle : b₀ ≤ x := Finset.min'_le _ x (by
          simp only [mem_filter, mem_Ioc]
          exact ⟨⟨hx.1, by omega⟩, hxB⟩)
        omega
      have hA_prev : γ * ((b₀ - 1 : ℕ) : ℝ) ≤ (count A (b₀ - 1) : ℝ) := by
        have h := hH (b₀ - 1) (by omega)
        rw [hB_prev, Nat.cast_zero, add_zero] at h
        exact h
      have hA_rem : γ * ((k - b₀ : ℕ) : ℝ) ≤ (count A (k - b₀) : ℝ) :=
        ih (k - b₀) (by omega) (by omega) (by omega)
      have hsplit := count_add_interval A (k := b₀ - 1) (m := k) (by omega)
      have hshift : 1 + count A (k - b₀) ≤ #{x ∈ Ioc (b₀ - 1) k | x ∈ A} :=
        shift_card_le h0A hb₀_pos hb₀_le_k (fun a ha hle =>
          hclosed a ha (by omega) b₀ hb₀_B hb₀_pos (by omega))
      have hnat : count A (b₀ - 1) + 1 + count A (k - b₀) ≤ count A k := by omega
      have hcast : (count A (b₀ - 1) : ℝ) + 1 + (count A (k - b₀) : ℝ) ≤ (count A k : ℝ) := by
        exact_mod_cast hnat
      have hsum : ((b₀ - 1 : ℕ) : ℝ) + ((k - b₀ : ℕ) : ℝ) + 1 = (k : ℝ) := by
        have : (b₀ - 1) + (k - b₀) + 1 = k := by omega
        exact_mod_cast this
      nlinarith

/-- Exact counting identity for Dyson's `e`-transform: for `e ∈ A` and `e ≤ m`,
`count A' m + count B' (m - e) = count A m + count B (m - e)`. -/
private lemma count_etransform_add {A B : Finset ℕ} (h0B : 0 ∈ B) {e m : ℕ} (heA : e ∈ A)
    (hem : e ≤ m) :
    let A' := A ∪ B.image (· + e)
    let B' := B.filter (fun b => b + e ∈ A)
    count A' m + count B' (m - e) = count A m + count B (m - e) := by
  intro A' B'
  set D := B.filter (fun b => b + e ∉ A)
  have hB_split : count B (m - e) = count B' (m - e) + count D (m - e) := by
    unfold count
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_union, B', D]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, B', D] at hx1 hx2
      exact hx2.2.2 hx1.2.2
  have hA_split : count A' m = count A m + count D (m - e) := by
    unfold count
    have hdisj : Disjoint {x ∈ Ioc 0 m | x ∈ A}
        (({b ∈ Ioc 0 (m - e) | b ∈ D}).image (· + e)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_image.mp hx2 with ⟨b, hb, rfl⟩
      simp only [mem_filter, D] at hx1 hb
      exact hb.2.2 hx1.2
    have hunion : {x ∈ Ioc 0 m | x ∈ A'} =
        {x ∈ Ioc 0 m | x ∈ A} ∪ (({b ∈ Ioc 0 (m - e) | b ∈ D}).image (· + e)) := by
      ext x
      simp only [mem_filter, mem_Ioc, mem_union, mem_image, A', D]
      constructor
      · rintro ⟨⟨hx0, hxm⟩, hxA | ⟨b, hbB, rfl⟩⟩
        · exact Or.inl ⟨⟨hx0, hxm⟩, hxA⟩
        · by_cases hbe : b + e ∈ A
          · exact Or.inl ⟨⟨hx0, hxm⟩, hbe⟩
          · refine Or.inr ⟨b, ⟨⟨?_, by omega⟩, hbB, hbe⟩, rfl⟩
            by_contra hb0
            have : b = 0 := by omega
            subst this
            simp only [zero_add] at hbe
            exact hbe heA
      · rintro (⟨⟨hx0, hxm⟩, hxA⟩ | ⟨b, ⟨⟨hb0, hbm⟩, hbB, _⟩, rfl⟩)
        · exact ⟨⟨hx0, hxm⟩, Or.inl hxA⟩
        · exact ⟨⟨by omega, by omega⟩, Or.inr ⟨b, hbB, rfl⟩⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x y h => by omega)]
  have _ := h0B
  omega

/-- **Finite Dyson–Mann theorem**: For finite sets `A, B : Finset ℕ` with `0 ∈ A`, `0 ∈ B`,
`N : ℕ`, and `γ ≤ 1`, if `γ * m ≤ A(m) + B(m)` for every `m ≤ N`, then
`γ * N ≤ (A + B)(N)`. -/
theorem mann_finset {N : ℕ} {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
      (∀ m ≤ N, γ * (m : ℝ) ≤ (count A m : ℝ) + (count B m : ℝ)) →
      γ * (N : ℝ) ≤ (count (A + B) N : ℝ) := by
  intro A B
  generalize hk : count B N = k
  induction k using Nat.strong_induction_on generalizing A B with
  | ind k ih =>
    intro h0A h0B hH
    have hA_sub : A ⊆ A + B := fun a ha => Finset.mem_add.mpr ⟨a, ha, 0, h0B, add_zero a⟩
    by_cases hk0 : k = 0
    · have h := hH N le_rfl
      rw [hk, hk0, Nat.cast_zero, add_zero] at h
      exact h.trans (by exact_mod_cast count_mono_set hA_sub N)
    · set E := A.filter (fun a => ∃ b ∈ B, 1 ≤ b ∧ b ≤ N ∧ a + b ∉ A)
      by_cases hE : E.Nonempty
      · set e := E.min' hE
        have he_mem : e ∈ E := Finset.min'_mem E hE
        simp only [mem_filter, E] at he_mem
        obtain ⟨heA, b₁, hb₁B, hb₁_pos, hb₁_le, heb₁_notA⟩ := he_mem
        have hclosed : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → b ≤ N → a + b ∈ A := by
          intro a haA hae b hbB hb1 hbN
          by_contra hab
          have haE : a ∈ E := by
            simp only [mem_filter, E]
            exact ⟨haA, b, hbB, hb1, hbN, hab⟩
          have := Finset.min'_le E a haE
          omega
        set A' := A ∪ B.image (· + e)
        set B' := B.filter (fun b => b + e ∈ A)
        have h0A' : 0 ∈ A' := Finset.mem_union_left _ h0A
        have h0B' : 0 ∈ B' := by
          simp only [mem_filter, B']
          exact ⟨h0B, by simpa using heA⟩
        have hsum_sub : A' + B' ⊆ A + B := by
          intro x hx
          rcases Finset.mem_add.mp hx with ⟨a', ha', b', hb', rfl⟩
          simp only [mem_filter, B'] at hb'
          rcases Finset.mem_union.mp ha' with haA | haImg
          · exact Finset.mem_add.mpr ⟨a', haA, b', hb'.1, rfl⟩
          · rcases Finset.mem_image.mp haImg with ⟨b, hbB, rfl⟩
            exact Finset.mem_add.mpr ⟨b' + e, hb'.2, b, hbB, by omega⟩
        have hB'_lt : count B' N < k := by
          rw [← hk]
          unfold count
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨b₁, ?_, ?_⟩
            · simp only [mem_filter, mem_Ioc]; exact ⟨⟨hb₁_pos, hb₁_le⟩, hb₁B⟩
            · simp only [mem_filter, B']; intro h; exact heb₁_notA (by rw [add_comm]; exact h.2.2)
          · intro x hx
            simp only [mem_filter, B'] at hx ⊢
            exact ⟨hx.1, hx.2.1⟩
        have hH' : ∀ m ≤ N, γ * (m : ℝ) ≤ (count A' m : ℝ) + (count B' m : ℝ) := by
          intro m hmN
          by_cases he0 : e = 0
          · have hA'eq : A' = A ∪ B := by
              simp [A', he0]
            have hB'eq : B' = B ∩ A := by
              ext x; simp [B', he0]
            have hadd : count A' m + count B' m = count A m + count B m := by
              rw [hA'eq, hB'eq]
              unfold count
              have h1 : {x ∈ Ioc 0 m | x ∈ A ∪ B} =
                  {x ∈ Ioc 0 m | x ∈ A} ∪ {x ∈ Ioc 0 m | x ∈ B} := by
                ext x; simp [and_or_left]
              have h2 : {x ∈ Ioc 0 m | x ∈ B ∩ A} =
                  {x ∈ Ioc 0 m | x ∈ A} ∩ {x ∈ Ioc 0 m | x ∈ B} := by
                ext x; simp only [mem_filter, mem_inter]; tauto
              rw [h1, h2]
              exact Finset.card_union_add_card_inter _ _
            have hcast : (count A' m : ℝ) + (count B' m : ℝ) =
                (count A m : ℝ) + (count B m : ℝ) := by exact_mod_cast hadd
            rw [hcast]
            exact hH m hmN
          · by_cases hme : m < e
            · have hA_ge := count_A_ge_of_closed_below h0A hγ hH hclosed m hmN hme
              have hA_le : count A m ≤ count A' m := count_mono_set Finset.subset_union_left m
              have hcast : (count A m : ℝ) ≤ (count A' m : ℝ) := by exact_mod_cast hA_le
              have hB'nn : (0 : ℝ) ≤ (count B' m : ℝ) := Nat.cast_nonneg _
              linarith
            · push Not at hme
              have het : count A' m + count B' (m - e) = count A m + count B (m - e) :=
                count_etransform_add h0B heA hme
              have hB'mono : count B' (m - e) ≤ count B' m := count_mono_right B' (Nat.sub_le m e)
              have hbound_et : (count A m : ℝ) + (count B (m - e) : ℝ) ≤
                  (count A' m : ℝ) + (count B' m : ℝ) := by
                have : count A m + count B (m - e) ≤ count A' m + count B' m := by omega
                exact_mod_cast this
              suffices htarget : γ * (m : ℝ) ≤ (count A m : ℝ) + (count B (m - e) : ℝ) from
                htarget.trans hbound_et
              set S := {b ∈ Ioc (m - e) m | b ∈ B}
              by_cases hS : S.Nonempty
              · set b₀ := S.min' hS
                have hb₀_mem : b₀ ∈ S := Finset.min'_mem S hS
                simp only [mem_filter, mem_Ioc, S] at hb₀_mem
                have hb₀_gt : m - e < b₀ := hb₀_mem.1.1
                have hb₀_le_m : b₀ ≤ m := hb₀_mem.1.2
                have hb₀_B : b₀ ∈ B := hb₀_mem.2
                have hb₀_pos : 1 ≤ b₀ := by omega
                have hB_eq : count B (b₀ - 1) = count B (m - e) := by
                  rw [count_add_interval B (k := m - e) (m := b₀ - 1) (by omega)]
                  have hempty : #{x ∈ Ioc (m - e) (b₀ - 1) | x ∈ B} = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro x hx hxB
                    simp only [mem_Ioc] at hx
                    have hle : b₀ ≤ x := Finset.min'_le S x (by
                      simp only [mem_filter, mem_Ioc, S]
                      exact ⟨⟨hx.1, by omega⟩, hxB⟩)
                    omega
                  omega
                have hsplit := count_add_interval A (k := b₀ - 1) (m := m) (by omega)
                have hshift : 1 + count A (m - b₀) ≤ #{x ∈ Ioc (b₀ - 1) m | x ∈ A} :=
                  shift_card_le h0A hb₀_pos hb₀_le_m (fun a ha hle =>
                    hclosed a ha (by omega) b₀ hb₀_B hb₀_pos (by omega))
                have hA_rem : γ * ((m - b₀ : ℕ) : ℝ) ≤ (count A (m - b₀) : ℝ) :=
                  count_A_ge_of_closed_below h0A hγ hH hclosed (m - b₀) (by omega) (by omega)
                have hH_prev : γ * ((b₀ - 1 : ℕ) : ℝ) ≤
                    (count A (b₀ - 1) : ℝ) + (count B (b₀ - 1) : ℝ) := hH (b₀ - 1) (by omega)
                have hnat : count A (b₀ - 1) + count B (b₀ - 1) + 1 + count A (m - b₀) ≤
                    count A m + count B (m - e) := by omega
                have hcast : (count A (b₀ - 1) : ℝ) + (count B (b₀ - 1) : ℝ) + 1 +
                    (count A (m - b₀) : ℝ) ≤ (count A m : ℝ) + (count B (m - e) : ℝ) := by
                  exact_mod_cast hnat
                have hsum : ((b₀ - 1 : ℕ) : ℝ) + ((m - b₀ : ℕ) : ℝ) + 1 = (m : ℝ) := by
                  have : (b₀ - 1) + (m - b₀) + 1 = m := by omega
                  exact_mod_cast this
                nlinarith
              · rw [Finset.not_nonempty_iff_eq_empty] at hS
                have hB_eq : count B m = count B (m - e) := by
                  rw [count_add_interval B (k := m - e) (m := m) (Nat.sub_le m e)]
                  have : #{x ∈ Ioc (m - e) m | x ∈ B} = 0 := by
                    change S.card = 0; rw [hS]; rfl
                  omega
                rw [← hB_eq]
                exact hH m hmN
        have hind := ih (count B' N) hB'_lt rfl h0A' h0B' hH'
        exact hind.trans (by exact_mod_cast count_mono_set hsum_sub N)
      · rw [Finset.not_nonempty_iff_eq_empty] at hE
        have hclosed : ∀ a ∈ A, a < N + 1 → ∀ b ∈ B, 1 ≤ b → b ≤ N → a + b ∈ A := by
          intro a haA _ b hbB hb1 hbN
          by_contra hab
          have haE : a ∈ E := by
            simp only [mem_filter, E]
            exact ⟨haA, b, hbB, hb1, hbN, hab⟩
          rw [hE] at haE
          exact Finset.notMem_empty a haE
        have hA_ge := count_A_ge_of_closed_below h0A hγ hH hclosed N le_rfl (Nat.lt_succ_self N)
        exact hA_ge.trans (by exact_mod_cast count_mono_set hA_sub N)

/-- **Finite Mann's theorem (two-density form)**: If `A(m) ≥ α * m` and `B(m) ≥ β * m`
for all `1 ≤ m ≤ N`, then `(A + B)(N) ≥ min 1 (α + β) * N`. -/
theorem mann_finset_add {A B : Finset ℕ} {N : ℕ} {α β : ℝ}
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hA : ∀ m, 1 ≤ m → m ≤ N → α * (m : ℝ) ≤ (count A m : ℝ))
    (hB : ∀ m, 1 ≤ m → m ≤ N → β * (m : ℝ) ≤ (count B m : ℝ)) :
    min 1 (α + β) * (N : ℝ) ≤ (count (A + B) N : ℝ) := by
  apply mann_finset (min_le_left 1 (α + β)) h0A h0B
  intro m hmN
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [count_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have h1 := hA m hm1 hmN
    have h2 := hB m hm1 hmN
    have hmin : min 1 (α + β) ≤ α + β := min_le_right 1 (α + β)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

/-- **Mann's theorem (1942)** for Schnirelmann density:
For any sets `A, B : Set ℕ` containing `0`,
`min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤ schnirelmannDensity (A + B)`. -/
theorem mann_theorem {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    [DecidablePred (· ∈ A + B)] (h0A : 0 ∈ A) (h0B : 0 ∈ B) :
    min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤ schnirelmannDensity (A + B) := by
  rw [le_schnirelmannDensity_iff]
  intro N hN
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN)]
  set A_N : Finset ℕ := (Finset.range (N + 1)).filter (· ∈ A)
  set B_N : Finset ℕ := (Finset.range (N + 1)).filter (· ∈ B)
  have h0AN : 0 ∈ A_N := by
    simp only [mem_filter, mem_range, A_N]
    exact ⟨Nat.succ_pos N, h0A⟩
  have h0BN : 0 ∈ B_N := by
    simp only [mem_filter, mem_range, B_N]
    exact ⟨Nat.succ_pos N, h0B⟩
  have hA_eq : ∀ m ≤ N, count A_N m = #{x ∈ Ioc 0 m | x ∈ A} := by
    intro m hmN
    unfold count
    congr 1
    ext x
    simp only [mem_filter, mem_Ioc, mem_range, A_N]
    constructor
    · rintro ⟨hx, _, hxA⟩; exact ⟨hx, hxA⟩
    · rintro ⟨hx, hxA⟩; exact ⟨hx, by omega, hxA⟩
  have hB_eq : ∀ m ≤ N, count B_N m = #{x ∈ Ioc 0 m | x ∈ B} := by
    intro m hmN
    unfold count
    congr 1
    ext x
    simp only [mem_filter, mem_Ioc, mem_range, B_N]
    constructor
    · rintro ⟨hx, _, hxB⟩; exact ⟨hx, hxB⟩
    · rintro ⟨hx, hxB⟩; exact ⟨hx, by omega, hxB⟩
  have hmann := mann_finset_add (A := A_N) (B := B_N) (N := N)
    (α := schnirelmannDensity A) (β := schnirelmannDensity B) h0AN h0BN
    (fun m _ hmN => by
      rw [hA_eq m hmN]
      exact schnirelmannDensity_mul_le_card_filter)
    (fun m _ hmN => by
      rw [hB_eq m hmN]
      exact schnirelmannDensity_mul_le_card_filter)
  have hsub : count (A_N + B_N) N ≤ #{x ∈ Ioc 0 N | x ∈ A + B} := by
    unfold count
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases Finset.mem_add.mp hx.2 with ⟨a, ha, b, hb, rfl⟩
    simp only [mem_filter, A_N, B_N] at ha hb
    exact Set.add_mem_add ha.2 hb.2
  exact hmann.trans (by exact_mod_cast hsub)

/-- Corollary: if `schnirelmannDensity A + schnirelmannDensity B ≤ 1`, then
`schnirelmannDensity A + schnirelmannDensity B ≤ schnirelmannDensity (A + B)`. -/
theorem mann_theorem_of_add_le_one {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    [DecidablePred (· ∈ A + B)] (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hle : schnirelmannDensity A + schnirelmannDensity B ≤ 1) :
    schnirelmannDensity A + schnirelmannDensity B ≤ schnirelmannDensity (A + B) := by
  simpa [min_eq_right hle] using mann_theorem h0A h0B

end MannTheorem

end
