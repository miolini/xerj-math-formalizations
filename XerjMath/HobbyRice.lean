module

public import Mathlib

public section

/-!
# Hobby-Rice theorem

This file proves the **Hobby-Rice theorem** (`Q5874979`), via **Tucker's lemma** and the
**Borsuk-Ulam theorem** on the `ℓ¹` sphere:

* `TuckerBorsukUlam.tucker_lemma`: combinatorial Tucker's lemma on the cubical grid `[-N, N]^n`.
* `TuckerBorsukUlam.borsuk_ulam_l1`: Borsuk-Ulam theorem for continuous odd maps `S^n_{ℓ¹} → ℝ^n`.
* `HobbyRice.hobby_rice`: for `n` interval-integrable functions `f : Fin n → ℝ → ℝ` on `[0, 1]`,
  there exist `0 = t 0 ≤ t 1 ≤ ... ≤ t (n + 1) = 1` and signs `ε : Fin (n + 1) → ℝ` with
  `ε k ∈ ({-1, 1} : Set ℝ)` such that `∀ i, ∑ k, ε k * ∫ x in t k.castSucc .. t k.succ, f i x = 0`.
* `HobbyRice.hobby_rice_continuousOn`: the specialization to functions continuous on `[0, 1]`.
-/

namespace TuckerBorsukUlam

noncomputable section
open Classical

section InvolutionParity

/-- If `τ : α → α` is an involution on a finite type `α` with a unique fixed point `x₀`,
then `Fintype.card α` is odd. -/
lemma card_odd_of_unique_fixed_point {α : Type*} [Fintype α] [DecidableEq α]
    (τ : α → α) (hτ : ∀ x, τ (τ x) = x) (x₀ : α)
    (hfix : ∀ x, τ x = x ↔ x = x₀) :
    Fintype.card α % 2 = 1 := by
  let S : Finset α := Finset.univ.erase x₀
  have hS_card : Fintype.card α = S.card + 1 := by
    have hx₀ : x₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ x₀
    have := Finset.card_erase_add_one hx₀
    simpa [S] using this.symm
  have hS_even : S.card % 2 = 0 := by
    have hτS : ∀ x ∈ S, τ x ∈ S := by
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨fun h => hx.1 ?_, Finset.mem_univ _⟩
      have := congrArg τ h
      rw [hτ, (hfix x₀).mpr rfl] at this
      exact this
    have hτ_ne : ∀ x ∈ S, τ x ≠ x := by
      intro x hx h
      rw [Finset.mem_erase] at hx
      exact hx.1 ((hfix x).mp h)
    have hsub : ∀ T : Finset α, (∀ x ∈ T, τ x ∈ T) → (∀ x ∈ T, τ x ≠ x) → T.card % 2 = 0 := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hmem hne
        by_cases hT : T.Nonempty
        · obtain ⟨x, hx⟩ := hT
          have hy : τ x ∈ T := hmem x hx
          have hxy : τ x ≠ x := hne x hx
          let T' := (T.erase x).erase (τ x)
          have hT'_ssub : T' ⊂ T := by
            rw [Finset.ssubset_iff_of_subset
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
            exact ⟨x, hx, fun h => Finset.notMem_erase x T (Finset.mem_of_mem_erase h)⟩
          have hT'_mem : ∀ z ∈ T', τ z ∈ T' := by
            intro z hz
            have hz1 : z ≠ τ x := (Finset.mem_erase.mp hz).1
            have hz2 : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
            have hzT : z ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hzT⟩⟩
            · intro h; apply hz2; simpa [hτ] using congrArg τ h
            · intro h; apply hz1; simpa [hτ] using congrArg τ h
          have hT'_ne : ∀ z ∈ T', τ z ≠ z := fun z hz =>
            hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          have hrec := ih T' hT'_ssub hT'_mem hT'_ne
          have hx_er : x ∈ T.erase (τ x) := Finset.mem_erase.mpr ⟨hxy.symm, hx⟩
          have hcard : T.card = T'.card + 2 := by
            have h1 := Finset.card_erase_add_one hy
            have h2 : (T.erase (τ x)).card = T'.card + 1 := by
              have hcomm : (T.erase (τ x)).erase x = T' := by ext z; simp [T', and_left_comm]
              rw [← hcomm]
              exact (Finset.card_erase_add_one hx_er).symm
            omega
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
    exact hsub S hτS hτ_ne
  omega

end InvolutionParity

section Tucker

/-- A simplex in the centrally-symmetric Kuhn triangulation of `[-N, N]^n`,
lying in the coordinate subspace spanned by `π`. -/
@[ext]
structure TSimplex (n N : ℕ) where
  π : List (Fin n)
  nodup : π.Nodup
  a : Fin n → ℤ
  ha_zero : ∀ i ∉ π, a i = 0
  ha_bounds : ∀ i ∈ π, - (N : ℤ) ≤ a i ∧ a i < N

namespace TSimplex

variable {n N : ℕ}

instance : DecidableEq (TSimplex n N) := fun S₁ S₂ =>
  if hπ : S₁.π = S₂.π then
    if ha : S₁.a = S₂.a then isTrue (TSimplex.ext hπ ha)
    else isFalse (fun h => ha (congrArg TSimplex.a h))
  else isFalse (fun h => hπ (congrArg TSimplex.π h))

/-- `TSimplex n N` is finite because `π` is a duplicate-free list of `Fin n` (length `≤ n`)
and `a` takes values in `[-N, N]`. -/
noncomputable instance : Fintype (TSimplex n N) := by
  let f : TSimplex n N → (Fin n → Option (Fin n)) × (Fin n → Set.Icc (-(N : ℤ)) N) :=
    fun S =>
      (fun j => S.π[j.1]?,
       fun i => ⟨S.a i, by
         simp only [Set.mem_Icc]
         by_cases hi : i ∈ S.π
         · have hb := S.ha_bounds i hi; omega
         · rw [S.ha_zero i hi]; omega⟩)
  refine Fintype.ofInjective f ?_
  intro S₁ S₂ h
  have hπ_len : S₁.π.length = S₂.π.length := by
    have hle : ∀ T₁ T₂ : TSimplex n N,
        (fun j : Fin n => T₁.π[j.1]?) = (fun j : Fin n => T₂.π[j.1]?) → T₁.π.length ≤ T₂.π.length := by
      intro T₁ T₂ heq
      by_contra hlt
      have hlt' : T₂.π.length < T₁.π.length := Nat.lt_of_not_ge hlt
      have hk₁ : T₁.π.length ≤ n := T₁.nodup.length_le_card.trans_eq (Fintype.card_fin n)
      have hj := congrFun heq ⟨T₂.π.length, Nat.lt_of_lt_of_le hlt' hk₁⟩
      rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_none (le_refl _)] at hj
      simp at hj
    exact le_antisymm (hle S₁ S₂ (congrArg Prod.fst h)) (hle S₂ S₁ (congrArg Prod.fst h).symm)
  have h1 : (fun j : Fin n => S₁.π[j.1]?) = (fun j : Fin n => S₂.π[j.1]?) := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have ha : S₁.a = S₂.a := funext fun i => congrArg Subtype.val (congrFun h2 i)
  have hπ : S₁.π = S₂.π := List.ext_getElem hπ_len fun m hm₁ hm₂ => by
    have hm_lt : m < n := Nat.lt_of_lt_of_le hm₁ (S₁.nodup.length_le_card.trans_eq (Fintype.card_fin n))
    have hj := congrFun h1 ⟨m, hm_lt⟩
    simp only [List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem hm₂] at hj
    exact Option.some.inj hj
  exact TSimplex.ext hπ ha

/-- The `l`-th vertex of `S : TSimplex n N`. -/
def vert (S : TSimplex n N) (l : Fin (S.π.length + 1)) : Fin n → ℤ :=
  fun i => S.a i + if i ∈ S.π.take l.1 then 1 else 0

/-- Every vertex of `S` lies in `[-N, N]^n`. -/
lemma vert_bounds (S : TSimplex n N) (hN : 0 < N) (l : Fin (S.π.length + 1)) (i : Fin n) :
    -(N : ℤ) ≤ S.vert l i ∧ S.vert l i ≤ N := by
  dsimp only [vert]
  by_cases hi : i ∈ S.π
  · have hb := S.ha_bounds i hi
    split_ifs <;> omega
  · have htake : i ∉ S.π.take l.1 := fun h => hi (List.mem_of_mem_take h)
    simp only [S.ha_zero i hi, htake, ↓reduceIte]
    omega

/-- Any two vertices of `S` differ by at most `1` in each coordinate. -/
lemma vert_diff_le_one (S : TSimplex n N) (l₁ l₂ : Fin (S.π.length + 1)) (i : Fin n) :
    |S.vert l₁ i - S.vert l₂ i| ≤ 1 := by
  dsimp only [vert]
  rw [abs_le]
  split_ifs <;> omega

/-- The orthant sign of `S` at coordinate `i`: `true` if `0 ≤ S.a i`, `false` if `S.a i < 0`. -/
def sign (S : TSimplex n N) (i : Fin n) : Bool :=
  decide (0 ≤ S.a i)

/-- The antipodal simplex `-S`. -/
def antipodal (S : TSimplex n N) : TSimplex n N where
  π := S.π.reverse
  nodup := List.nodup_reverse.mpr S.nodup
  a := fun i => if i ∈ S.π then -S.a i - 1 else 0
  ha_zero i hi := by
    have : i ∉ S.π := fun h => hi (List.mem_reverse.mpr h)
    simp [this]
  ha_bounds i hi := by
    have hi' : i ∈ S.π := List.mem_reverse.mp hi
    have hb := S.ha_bounds i hi'
    simp [hi']
    omega

@[simp]
lemma antipodal_antipodal (S : TSimplex n N) : S.antipodal.antipodal = S := by
  ext i
  · simp [antipodal]
  · dsimp only [antipodal]
    by_cases hi : i ∈ S.π
    · simp [hi]
    · simp [hi, S.ha_zero i hi]

lemma antipodal_sign (S : TSimplex n N) {i : Fin n} (hi : i ∈ S.π) :
    S.antipodal.sign i = !(S.sign i) := by
  simp only [sign, antipodal, hi, ↓reduceIte]
  by_cases h0 : 0 ≤ S.a i
  · simp [h0]; omega
  · simp [h0]; omega

lemma antipodal_vert (S : TSimplex n N) (l : Fin (S.π.length + 1)) :
    S.antipodal.vert ⟨(Fin.rev l).1, by simp [antipodal]⟩ = fun i => -(S.vert l i) := by
  ext i
  simp only [vert, antipodal, Fin.val_rev]
  by_cases hi : i ∈ S.π
  · simp only [hi, ↓reduceIte]
    have hiff : i ∈ S.π.reverse.take (S.π.length - l.1) ↔ i ∉ S.π.take l.1 := by
      rw [List.take_reverse]
      have hle : l.1 ≤ S.π.length := Nat.le_of_lt_succ l.2
      have hsub : S.π.length - (S.π.length - l.1) = l.1 := by omega
      rw [hsub, List.mem_reverse]
      have hsplit : S.π.take l.1 ++ S.π.drop l.1 = S.π := List.take_append_drop l.1 S.π
      have hnd : (S.π.take l.1 ++ S.π.drop l.1).Nodup := hsplit.symm ▸ S.nodup
      have hdisj := List.disjoint_of_nodup_append hnd
      constructor
      · intro hdrop htake
        exact hdisj htake hdrop
      · intro hntake
        have hmem := hsplit ▸ hi
        rcases List.mem_append.mp hmem with h1 | h2
        · exact absurd h1 hntake
        · exact h2
    by_cases h : i ∈ S.π.take l.1
    · have h' : i ∉ S.π.reverse.take (S.π.length - l.1) := fun hc => (hiff.mp hc) h
      simp [h, h']; ring
    · have h' : i ∈ S.π.reverse.take (S.π.length - l.1) := hiff.mpr h
      simp [h, h']
  · have h1 : i ∉ S.π.reverse.take (S.π.length - l.1) :=
      fun h => hi (List.mem_reverse.mp (List.mem_of_mem_take h))
    have h2 : i ∉ S.π.take l.1 := fun h => hi (List.mem_of_mem_take h)
    simp [hi, h1, h2, S.ha_zero i hi]

/-- Extend `S` along a new coordinate `j ∉ S.π` in direction `s : Bool`. -/
def extend (S : TSimplex n N) (j : Fin n) (hj : j ∉ S.π) (s : Bool) (hN : 0 < N) :
    TSimplex n N where
  π := if s then S.π ++ [j] else j :: S.π
  nodup := by
    split_ifs
    · exact List.nodup_append.mpr ⟨S.nodup, List.nodup_singleton j,
        fun x hx y hy hxy => hj ((hxy ▸ List.mem_singleton.mp hy) ▸ hx)⟩
    · exact List.nodup_cons.mpr ⟨hj, S.nodup⟩
  a := if s then S.a else Function.update S.a j (-1)
  ha_zero i hi := by
    split_ifs at hi ⊢ with hs
    · have hi' : i ∉ S.π := fun h => hi (List.mem_append_left _ h)
      exact S.ha_zero i hi'
    · have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
      have hi' : i ∉ S.π := fun h => hi (List.mem_cons_of_mem _ h)
      rw [Function.update_of_ne hij]
      exact S.ha_zero i hi'
  ha_bounds i hi := by
    split_ifs at hi ⊢ with hs
    · rcases List.mem_append.mp hi with hi' | hi'
      · exact S.ha_bounds i hi'
      · rw [List.mem_singleton.mp hi', S.ha_zero j hj]
        omega
    · rcases List.mem_cons.mp hi with rfl | hi'
      · rw [Function.update_self]; omega
      · have hij : i ≠ j := fun h => hj (h ▸ hi')
        rw [Function.update_of_ne hij]
        exact S.ha_bounds i hi'

lemma extend_vert_true (S : TSimplex n N) (j : Fin n) (hj : j ∉ S.π) (hN : 0 < N)
    (l : Fin (S.π.length + 1)) :
    (S.extend j hj true hN).vert ⟨l.1, by simp [extend]⟩ = S.vert l := by
  ext i
  simp only [vert, extend, ↓reduceIte]
  have htake : (S.π ++ [j]).take l.1 = S.π.take l.1 :=
    List.take_append_of_le_length (Nat.le_of_lt_succ l.2)
  rw [htake]

lemma extend_vert_false (S : TSimplex n N) (j : Fin n) (hj : j ∉ S.π) (hN : 0 < N)
    (l : Fin (S.π.length + 1)) :
    (S.extend j hj false hN).vert ⟨l.1 + 1, by simp [extend]; have := l.2; omega⟩ = S.vert l := by
  ext i
  simp only [vert, extend, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, List.mem_cons]
  by_cases hij : i = j
  · subst hij
    have hmem : i ∉ S.π.take l.1 := fun h => hj (List.mem_of_mem_take h)
    simp [Function.update_self, S.ha_zero i hj, hmem]
  · by_cases hmem : i ∈ S.π.take l.1 <;> simp [hij, hmem]

/-- Drop the head coordinate of `S` (when `S.π ≠ []` and `S.a (S.π.head _) = -1`). -/
def dropHead (S : TSimplex n N) (hne : S.π ≠ []) (_ha : S.a (S.π.head hne) = -1) :
    TSimplex n N where
  π := S.π.tail
  nodup := S.nodup.tail
  a := Function.update S.a (S.π.head hne) 0
  ha_zero i hi := by
    by_cases hhd : i = S.π.head hne
    · subst hhd; simp
    · rw [Function.update_of_ne hhd]
      apply S.ha_zero
      intro hmem
      rcases List.eq_or_mem_of_mem_cons (List.cons_head_tail hne ▸ hmem) with rfl | htl
      · exact hhd rfl
      · exact hi htl
  ha_bounds i hi := by
    have hnd := S.nodup
    rw [← List.cons_head_tail hne] at hnd
    have hhd : i ≠ S.π.head hne := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hi)
    rw [Function.update_of_ne hhd]
    exact S.ha_bounds i (List.mem_of_mem_tail hi)

lemma dropHead_vert (S : TSimplex n N) (hne : S.π ≠ []) (ha : S.a (S.π.head hne) = -1)
    (l : Fin (S.π.tail.length + 1)) :
    (S.dropHead hne ha).vert ⟨l.1, by dsimp only [dropHead]; exact l.2⟩ =
      S.vert ⟨l.1 + 1, by
        have hlen : S.π.tail.length = S.π.length - 1 := List.length_tail
        have hpos : 0 < S.π.length := List.length_pos_of_ne_nil hne
        have := l.2; omega⟩ := by
  ext i
  simp only [vert, dropHead]
  have htake : ∀ m, S.π.take (m + 1) = S.π.head hne :: S.π.tail.take m := fun m => by
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [List.take_succ_cons]
  simp only [htake l.1, List.mem_cons]
  by_cases hhd : i = S.π.head hne
  · subst hhd
    have hnot : S.π.head hne ∉ S.π.tail.take l.1 := by
      have hnd := S.nodup
      rw [← List.cons_head_tail hne] at hnd
      exact fun h => (List.nodup_cons.mp hnd).1 (List.mem_of_mem_take h)
    simp [Function.update_self, ha, hnot]
  · by_cases hmem : i ∈ S.π.tail.take l.1 <;> simp [hhd, hmem]

/-- Drop the last coordinate of `S` (when `S.π ≠ []` and `S.a (S.π.getLast _) = 0`). -/
def dropLast (S : TSimplex n N) (hne : S.π ≠ []) (ha : S.a (S.π.getLast hne) = 0) :
    TSimplex n N where
  π := S.π.dropLast
  nodup := S.nodup.sublist (List.dropLast_sublist _)
  a := S.a
  ha_zero i hi := by
    by_cases hlst : i = S.π.getLast hne
    · subst hlst; exact ha
    · apply S.ha_zero
      intro hmem
      have hsp := List.dropLast_append_getLast hne
      rw [← hsp] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hi h1
      · exact hlst (List.mem_singleton.mp h2)
  ha_bounds i hi := S.ha_bounds i (List.dropLast_sublist _ |>.mem hi)

lemma dropLast_vert (S : TSimplex n N) (hne : S.π ≠ []) (ha : S.a (S.π.getLast hne) = 0)
    (l : Fin (S.π.dropLast.length + 1)) :
    (S.dropLast hne ha).vert ⟨l.1, by dsimp only [dropLast]; exact l.2⟩ =
      S.vert ⟨l.1, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_succ (List.dropLast_sublist S.π).length_le)⟩ := by
  have hm_le : l.1 ≤ S.π.dropLast.length := Nat.le_of_lt_succ l.2
  ext i
  simp only [vert, dropLast]
  have htake : ∀ m, m ≤ S.π.dropLast.length → S.π.take m = S.π.dropLast.take m := fun m hm => by
    have hsp := List.dropLast_append_getLast hne
    conv_lhs => rw [← hsp, List.take_append_of_le_length hm]
  by_cases hmem : i ∈ S.π.dropLast.take l.1 <;> simp [htake l.1 hm_le, hmem]

/-- Rotate the head of `S.π` to the end, incrementing `a (S.π.head _)`. -/
def rotHeadToLast (S : TSimplex n N) (hne : S.π ≠ []) (hbound : S.a (S.π.head hne) + 1 < N) :
    TSimplex n N where
  π := S.π.tail ++ [S.π.head hne]
  nodup := by
    have hnd := S.nodup
    rw [← List.cons_head_tail hne] at hnd
    have hcons := List.nodup_cons.mp hnd
    exact List.nodup_append.mpr ⟨hcons.2, List.nodup_singleton _,
      fun x hx y hy hxy => hcons.1 ((hxy ▸ List.mem_singleton.mp hy) ▸ hx)⟩
  a := Function.update S.a (S.π.head hne) (S.a (S.π.head hne) + 1)
  ha_zero i hi := by
    have hhd : i ≠ S.π.head hne := fun h => hi (List.mem_append_right _ (List.mem_singleton.mpr h))
    have hmem : i ∉ S.π := by
      intro h
      rw [← List.cons_head_tail hne] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact hhd rfl
      · exact hi (List.mem_append_left _ htl)
    rw [Function.update_of_ne hhd]
    exact S.ha_zero i hmem
  ha_bounds i hi := by
    by_cases hhd : i = S.π.head hne
    · subst hhd
      rw [Function.update_self]
      have hb := S.ha_bounds _ (List.head_mem hne)
      omega
    · rw [Function.update_of_ne hhd]
      rcases List.mem_append.mp hi with h1 | h2
      · exact S.ha_bounds i (List.mem_of_mem_tail h1)
      · exact absurd (List.mem_singleton.mp h2) hhd

/-- Rotate the last element of `S.π` to the head, decrementing `a (S.π.getLast _)`. -/
def rotLastToHead (S : TSimplex n N) (hne : S.π ≠ []) (hbound : -(N : ℤ) < S.a (S.π.getLast hne)) :
    TSimplex n N where
  π := S.π.getLast hne :: S.π.dropLast
  nodup := by
    have hnd := S.nodup
    rw [← List.dropLast_append_getLast hne] at hnd
    have happ := List.nodup_append.mp hnd
    refine List.nodup_cons.mpr ⟨fun h => happ.2.2 _ h _ (List.mem_singleton.mpr rfl) rfl, happ.1⟩
  a := Function.update S.a (S.π.getLast hne) (S.a (S.π.getLast hne) - 1)
  ha_zero i hi := by
    have hlst : i ≠ S.π.getLast hne := fun h => hi (h ▸ List.mem_cons_self)
    have hmem : i ∉ S.π := by
      intro h
      rw [← List.dropLast_append_getLast hne] at h
      rcases List.mem_append.mp h with h1 | h2
      · exact hi (List.mem_cons_of_mem _ h1)
      · exact hlst (List.mem_singleton.mp h2)
    rw [Function.update_of_ne hlst]
    exact S.ha_zero i hmem
  ha_bounds i hi := by
    by_cases hlst : i = S.π.getLast hne
    · subst hlst
      rw [Function.update_self]
      have hb := S.ha_bounds _ (List.getLast_mem hne)
      omega
    · rw [Function.update_of_ne hlst]
      rcases List.mem_cons.mp hi with rfl | h1
      · exact absurd rfl hlst
      · exact S.ha_bounds i (List.dropLast_sublist _ |>.mem h1)

lemma rotHeadToLast_vert (S : TSimplex n N) (hne : S.π ≠ [])
    (hbound : S.a (S.π.head hne) + 1 < N) (l : Fin S.π.length) :
    (S.rotHeadToLast hne hbound).vert ⟨l.1, by simp [rotHeadToLast]; omega⟩ =
      S.vert ⟨l.1 + 1, by omega⟩ := by
  have hlen_tl : l.1 ≤ S.π.tail.length := by have : S.π.tail.length = S.π.length - 1 := List.length_tail; have := l.2; omega
  ext i
  simp only [vert, rotHeadToLast]
  have htake : ∀ m, S.π.take (m + 1) = S.π.head hne :: S.π.tail.take m := fun m => by
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [List.take_succ_cons]
  simp only [List.take_append_of_le_length hlen_tl, htake l.1, List.mem_cons]
  by_cases hhd : i = S.π.head hne
  · subst hhd
    have hnot : S.π.head hne ∉ S.π.tail.take l.1 := by
      have hnd := S.nodup
      rw [← List.cons_head_tail hne] at hnd
      exact fun h => (List.nodup_cons.mp hnd).1 (List.mem_of_mem_take h)
    simp [Function.update_self, hnot]
  · by_cases hmem : i ∈ S.π.tail.take l.1 <;> simp [hhd, hmem]

lemma rotLastToHead_vert (S : TSimplex n N) (hne : S.π ≠ [])
    (hbound : -(N : ℤ) < S.a (S.π.getLast hne)) (l : Fin S.π.length) :
    (S.rotLastToHead hne hbound).vert ⟨l.1 + 1, by simp [rotLastToHead]; omega⟩ =
      S.vert ⟨l.1, by omega⟩ := by
  have hlen_dl : l.1 ≤ S.π.dropLast.length := by have : S.π.dropLast.length = S.π.length - 1 := List.length_dropLast; have := l.2; omega
  ext i
  simp only [vert, rotLastToHead, List.take_succ_cons, List.mem_cons]
  have htake : ∀ m, m ≤ S.π.dropLast.length → S.π.take m = S.π.dropLast.take m := fun m hm => by
    have hsp := List.dropLast_append_getLast hne
    conv_lhs => rw [← hsp, List.take_append_of_le_length hm]
  rw [htake l.1 hlen_dl]
  by_cases hlst : i = S.π.getLast hne
  · subst hlst
    have hnot : S.π.getLast hne ∉ S.π.dropLast.take l.1 := by
      have hnd := S.nodup
      rw [← List.dropLast_append_getLast hne] at hnd
      exact fun h => (List.nodup_append.mp hnd).2.2 _ (List.mem_of_mem_take h) _
        (List.mem_singleton.mpr rfl) rfl
    simp [Function.update_self, hnot]
  · simp [hlst]

/-- Swap adjacent elements at indices `j` and `j + 1` in `S.π`. -/
def swapAdj (S : TSimplex n N) (j : ℕ) (hj : j + 1 < S.π.length) : TSimplex n N where
  π := S.π.take j ++ [S.π[j + 1], S.π[j]] ++ S.π.drop (j + 2)
  nodup := by
    have hsp : S.π = S.π.take j ++ [S.π[j], S.π[j + 1]] ++ S.π.drop (j + 2) := by
      have h1 : S.π.take j ++ S.π.drop j = S.π := List.take_append_drop j S.π
      have h2 : S.π.drop j = S.π[j] :: S.π.drop (j + 1) := by
        rw [← List.getElem_cons_drop (by omega)]
      have h3 : S.π.drop (j + 1) = S.π[j + 1] :: S.π.drop (j + 2) := by
        rw [← List.getElem_cons_drop hj]
      rw [h2, h3] at h1
      rw [List.append_assoc]
      exact h1.symm
    have hperm : (S.π.take j ++ [S.π[j + 1], S.π[j]] ++ S.π.drop (j + 2)).Perm S.π := by
      conv_rhs => rw [hsp]
      simp only [List.append_assoc]
      exact (List.Perm.swap S.π[j] S.π[j + 1] (S.π.drop (j + 2))).append_left (S.π.take j)
    exact hperm.nodup_iff.mpr S.nodup
  a := S.a
  ha_zero i hi := S.ha_zero i (fun h => by
    have hsp : S.π = S.π.take j ++ [S.π[j], S.π[j + 1]] ++ S.π.drop (j + 2) := by
      have h1 := List.take_append_drop j S.π
      have h2 : S.π.drop j = S.π[j] :: S.π.drop (j + 1) := by
        rw [← List.getElem_cons_drop (by omega)]
      have h3 : S.π.drop (j + 1) = S.π[j + 1] :: S.π.drop (j + 2) := by
        rw [← List.getElem_cons_drop hj]
      rw [h2, h3] at h1
      rw [List.append_assoc]
      exact h1.symm
    have hperm : (S.π.take j ++ [S.π[j + 1], S.π[j]] ++ S.π.drop (j + 2)).Perm S.π := by
      conv_rhs => rw [hsp]
      simp only [List.append_assoc]
      exact (List.Perm.swap S.π[j] S.π[j + 1] (S.π.drop (j + 2))).append_left (S.π.take j)
    exact hi (hperm.mem_iff.mpr h))
  ha_bounds i hi := by
    have hsp : S.π = S.π.take j ++ [S.π[j], S.π[j + 1]] ++ S.π.drop (j + 2) := by
      have h1 := List.take_append_drop j S.π
      have h2 : S.π.drop j = S.π[j] :: S.π.drop (j + 1) := by
        rw [← List.getElem_cons_drop (by omega)]
      have h3 : S.π.drop (j + 1) = S.π[j + 1] :: S.π.drop (j + 2) := by
        rw [← List.getElem_cons_drop hj]
      rw [h2, h3] at h1
      rw [List.append_assoc]
      exact h1.symm
    have hperm : (S.π.take j ++ [S.π[j + 1], S.π[j]] ++ S.π.drop (j + 2)).Perm S.π := by
      conv_rhs => rw [hsp]
      simp only [List.append_assoc]
      exact (List.Perm.swap S.π[j] S.π[j + 1] (S.π.drop (j + 2))).append_left (S.π.take j)
    exact S.ha_bounds i (hperm.mem_iff.mp hi)

lemma swapAdj_length (S : TSimplex n N) (j : ℕ) (hj : j + 1 < S.π.length) :
    (S.swapAdj j hj).π.length = S.π.length := by
  simp [swapAdj, List.length_take, List.length_drop]
  omega

lemma swapAdj_swapAdj (S : TSimplex n N) (j : ℕ) (hj : j + 1 < S.π.length) :
    (S.swapAdj j hj).swapAdj j (by rw [swapAdj_length]; exact hj) = S := by
  apply TSimplex.ext
  · change (S.swapAdj j hj).π.take j ++
        [(S.swapAdj j hj).π[j + 1]'(by rw [swapAdj_length]; exact hj),
         (S.swapAdj j hj).π[j]'(by rw [swapAdj_length]; omega)] ++
        (S.swapAdj j hj).π.drop (j + 2) = S.π
    have hlen : (S.π.take j).length = j := List.length_take_of_le (by omega)
    have htake : (S.swapAdj j hj).π.take j = S.π.take j := by
      dsimp only [swapAdj]
      rw [List.append_assoc, List.take_append_of_le_length hlen.symm.le, List.take_of_length_le hlen.le]
    have hdrop : (S.swapAdj j hj).π.drop (j + 2) = S.π.drop (j + 2) := by
      dsimp only [swapAdj]
      rw [List.append_assoc, List.drop_append]
      simp [hlen]
    have hg0 : (S.swapAdj j hj).π[j]'(by rw [swapAdj_length]; omega) = S.π[j + 1] := by
      dsimp only [swapAdj]
      simp [List.append_assoc, List.getElem_append_right, hlen]
    have hg1 : (S.swapAdj j hj).π[j + 1]'(by rw [swapAdj_length]; exact hj) = S.π[j] := by
      dsimp only [swapAdj]
      simp [List.append_assoc, List.getElem_append_right, hlen]
    rw [htake, hdrop, hg0, hg1]
    have h1 := List.take_append_drop j S.π
    have h2 : S.π.drop j = S.π[j] :: S.π.drop (j + 1) := by
      rw [← List.getElem_cons_drop (by omega)]
    have h3 : S.π.drop (j + 1) = S.π[j + 1] :: S.π.drop (j + 2) := by
      rw [← List.getElem_cons_drop hj]
    rw [h2, h3] at h1
    rw [List.append_assoc]
    exact h1
  · rfl

lemma swapAdj_vert_ne (S : TSimplex n N) (j : ℕ) (hj : j + 1 < S.π.length)
    (l : Fin (S.π.length + 1)) (hl : l.1 ≠ j + 1) :
    (S.swapAdj j hj).vert ⟨l.1, by rw [swapAdj_length]; exact l.2⟩ = S.vert l := by
  ext i
  simp only [vert, swapAdj, List.append_assoc]
  have hlen : (S.π.take j).length = j := List.length_take_of_le (by omega)
  have hsp : S.π = S.π.take j ++ S.π[j] :: S.π[j + 1] :: S.π.drop (j + 2) := by
    have h1 := List.take_append_drop j S.π
    have h2 : S.π.drop j = S.π[j] :: S.π.drop (j + 1) := by
      rw [← List.getElem_cons_drop (by omega)]
    have h3 : S.π.drop (j + 1) = S.π[j + 1] :: S.π.drop (j + 2) := by
      rw [← List.getElem_cons_drop hj]
    rw [h2, h3] at h1
    exact h1.symm
  by_cases hlt : l.1 ≤ j
  · have htake_lhs : (S.π.take j ++ ([S.π[j + 1], S.π[j]] ++ S.π.drop (j + 2))).take l.1 = (S.π.take j).take l.1 :=
      List.take_append_of_le_length (by rw [hlen]; omega)
    simp only [htake_lhs]
    have htake : ∀ m, m ≤ j → S.π.take m = (S.π.take j).take m := fun m hm => by
      conv_lhs => rw [hsp, List.take_append_of_le_length (by rw [hlen]; exact hm)]
    congr 1
    exact if_congr (by rw [← htake l.1 hlt]) rfl rfl
  · have hge : j + 2 ≤ l.1 := by omega
    have htake_j : (S.π.take j).take l.1 = S.π.take j := List.take_of_length_le (by rw [hlen]; omega)
    have htake_lhs : (S.π.take j ++ ([S.π[j + 1], S.π[j]] ++ S.π.drop (j + 2))).take l.1 =
        S.π.take j ++ (S.π[j + 1] :: S.π[j] :: S.π.drop (j + 2)).take (l.1 - (S.π.take j).length) := by
      rw [List.take_append, htake_j]; rfl
    simp only [htake_lhs]
    have htake : ∀ m, j + 2 ≤ m → S.π.take m = S.π.take j ++ (S.π[j] :: S.π[j + 1] :: S.π.drop (j + 2)).take (m - (S.π.take j).length) := fun m hm => by
      conv_lhs => rw [hsp, List.take_append, List.take_of_length_le (by rw [hlen]; omega)]
    simp only [htake l.1 hge]
    have hsub1 : (S.π[j + 1] :: S.π[j] :: S.π.drop (j + 2)).take (l.1 - (S.π.take j).length) =
        S.π[j + 1] :: S.π[j] :: (S.π.drop (j + 2)).take (l.1 - (S.π.take j).length - 2) := by
      obtain ⟨k, hk⟩ : ∃ k, l.1 - (S.π.take j).length = k + 2 := ⟨l.1 - (S.π.take j).length - 2, by omega⟩
      rw [hk]; rfl
    have hsub2 : (S.π[j] :: S.π[j + 1] :: S.π.drop (j + 2)).take (l.1 - (S.π.take j).length) =
        S.π[j] :: S.π[j + 1] :: (S.π.drop (j + 2)).take (l.1 - (S.π.take j).length - 2) := by
      obtain ⟨k, hk⟩ : ∃ k, l.1 - (S.π.take j).length = k + 2 := ⟨l.1 - (S.π.take j).length - 2, by omega⟩
      rw [hk]; rfl
    simp only [hsub1, hsub2]
    have hmem : i ∈ S.π.take j ++ S.π[j + 1] :: S.π[j] :: (S.π.drop (j + 2)).take (l.1 - (S.π.take j).length - 2) ↔
        i ∈ S.π.take j ++ S.π[j] :: S.π[j + 1] :: (S.π.drop (j + 2)).take (l.1 - (S.π.take j).length - 2) := by
      simp only [List.mem_append, List.mem_cons]; tauto
    congr 1
    exact if_congr hmem rfl rfl

lemma rotHeadToLast_rotLastToHead (S : TSimplex n N) (hne : S.π ≠ [])
    (hbound : S.a (S.π.head hne) + 1 < N) :
    have hne' : (S.rotHeadToLast hne hbound).π ≠ [] := by simp [rotHeadToLast]
    have hlast : (S.rotHeadToLast hne hbound).π.getLast hne' = S.π.head hne := by
      dsimp only [rotHeadToLast]
      exact List.getLast_append_singleton _
    have hbound' : -(N : ℤ) < (S.rotHeadToLast hne hbound).a ((S.rotHeadToLast hne hbound).π.getLast hne') := by
      rw [hlast]; dsimp only [rotHeadToLast]; simp only [Function.update_self]
      have := S.ha_bounds _ (List.head_mem hne); omega
    (S.rotHeadToLast hne hbound).rotLastToHead hne' hbound' = S := by
  intro hne' hlast hbound'
  apply TSimplex.ext
  · simp [rotHeadToLast, rotLastToHead, List.cons_head_tail hne]
  · funext i
    dsimp only [rotLastToHead]
    rw [hlast]
    dsimp only [rotHeadToLast]
    by_cases hhd : i = S.π.head hne
    · subst hhd; simp [Function.update_self]
    · simp [Function.update_of_ne hhd]

lemma rotLastToHead_rotHeadToLast (S : TSimplex n N) (hne : S.π ≠ [])
    (hbound : -(N : ℤ) < S.a (S.π.getLast hne)) :
    have hne' : (S.rotLastToHead hne hbound).π ≠ [] := by simp [rotLastToHead]
    have hhd : (S.rotLastToHead hne hbound).π.head hne' = S.π.getLast hne := by
      simp [rotLastToHead]
    have hbound' : (S.rotLastToHead hne hbound).a ((S.rotLastToHead hne hbound).π.head hne') + 1 < N := by
      rw [hhd]; simp only [rotLastToHead, Function.update_self]
      have := S.ha_bounds _ (List.getLast_mem hne); omega
    (S.rotLastToHead hne hbound).rotHeadToLast hne' hbound' = S := by
  intro hne' hhd hbound'
  ext i
  · simp [rotLastToHead, rotHeadToLast, List.dropLast_append_getLast hne]
  · simp only [rotHeadToLast, rotLastToHead]
    by_cases hlst : i = S.π.getLast hne
    · subst hlst; simp [Function.update_self]
    · simp [Function.update_of_ne hlst]

lemma extend_true_dropLast (S : TSimplex n N) (j : Fin n) (hj : j ∉ S.π) (hN : 0 < N) :
    have hne : (S.extend j hj true hN).π ≠ [] := by simp [extend]
    have ha : (S.extend j hj true hN).a ((S.extend j hj true hN).π.getLast hne) = 0 := by
      simp [extend, S.ha_zero j hj]
    (S.extend j hj true hN).dropLast hne ha = S := by
  ext i <;> simp [extend, dropLast]

lemma extend_false_dropHead (S : TSimplex n N) (j : Fin n) (hj : j ∉ S.π) (hN : 0 < N) :
    have hne : (S.extend j hj false hN).π ≠ [] := by simp [extend]
    have ha : (S.extend j hj false hN).a ((S.extend j hj false hN).π.head hne) = -1 := by
      simp [extend, Function.update_self]
    (S.extend j hj false hN).dropHead hne ha = S := by
  intro hne ha
  ext i
  · simp [extend, dropHead]
  · simp only [dropHead, extend, Bool.false_eq_true, ↓reduceIte, List.head_cons]
    by_cases hij : i = j
    · subst hij; simp [Function.update_self, S.ha_zero i hj]
    · simp [Function.update_of_ne hij]

end TSimplex

/-- **Tucker's Lemma** on the cubical grid `[-N, N]^n`: if `c : (Fin n → ℤ) → Fin n × Bool`
is antipodal on the boundary `‖u‖_∞ = N`, then there exist two vertices `u, v ∈ [-N, N]^n`
with `∀ i, |u i - v i| ≤ 1` having complementary labels `(c u).1 = (c v).1` and
`(c u).2 ≠ (c v).2`. -/
theorem tucker_lemma {n N : ℕ} (hN : 0 < N) (c : (Fin n → ℤ) → Fin n × Bool)
    (hc : ∀ u : Fin n → ℤ, (∀ i, -(N : ℤ) ≤ u i ∧ u i ≤ N) →
      (∃ i, |u i| = N) → c (fun i => -(u i)) = ((c u).1, !(c u).2)) :
    ∃ u v : Fin n → ℤ,
      (∀ i, -(N : ℤ) ≤ u i ∧ u i ≤ N) ∧
      (∀ i, -(N : ℤ) ≤ v i ∧ v i ≤ N) ∧
      (∀ i, |u i - v i| ≤ 1) ∧
      (c u).1 = (c v).1 ∧ (c u).2 ≠ (c v).2 := by
  by_contra hno
  have hno_simp : ∀ (S : TSimplex n N) (l₁ l₂ : Fin (S.π.length + 1)),
      (c (S.vert l₁)).1 = (c (S.vert l₂)).1 → (c (S.vert l₁)).2 = (c (S.vert l₂)).2 := by
    intro S l₁ l₂ h1
    by_contra h2
    exact hno ⟨S.vert l₁, S.vert l₂, S.vert_bounds hN l₁, S.vert_bounds hN l₂,
      S.vert_diff_le_one l₁ l₂, h1, h2⟩
  let isValid (S : TSimplex n N) : Prop :=
    ∀ i ∈ S.π, ∃ l : Fin (S.π.length + 1), c (S.vert l) = (i, S.sign i)
  let isValidPair (p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1))) : Prop :=
    match p with
    | ⟨S, some l⟩ => ∀ i ∈ S.π, ∃ l' : Fin (S.π.length + 1), l' ≠ l ∧ c (S.vert l') = (i, S.sign i)
    | ⟨S, none⟩ => isValid S ∧ ∃ lstar : Fin (S.π.length + 1), (c (S.vert lstar)).1 ∉ S.π
  -- Every valid simplex has exactly 2 valid pairs; non-valid simplices have 0.
  have hfiber_even : ∀ S : TSimplex n N,
      (Finset.univ.filter (fun opt : Option (Fin (S.π.length + 1)) => isValidPair ⟨S, opt⟩)).card % 2 = 0 := by
    intro S
    by_cases hv : isValid S
    · -- Pick a vertex witness for each i ∈ S.π
      choose w hw using fun i (hi : i ∈ S.π) => hv i hi
      let img : Finset (Fin (S.π.length + 1)) :=
        S.π.attach.toFinset.image (fun x => w x.1 x.2)
      have hw_inj : ∀ x y : {i // i ∈ S.π}, w x.1 x.2 = w y.1 y.2 → x = y := by
        intro x y heq
        have h1 := hw x.1 x.2
        have h2 := hw y.1 y.2
        rw [heq, h2] at h1
        exact Subtype.ext (congrArg Prod.fst h1).symm
      have himg_card : img.card = S.π.length := by
        rw [Finset.card_image_of_injective _ hw_inj,
          List.toFinset_card_of_nodup S.nodup.attach]
        simp
      have hrest : (Finset.univ \ img).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ img)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨lstar, hlstar_eq⟩ := Finset.card_eq_one.mp hrest
      have hlstar_nmem : lstar ∉ img := by
        have : lstar ∈ Finset.univ \ img := by rw [hlstar_eq]; exact Finset.mem_singleton_self _
        exact (Finset.mem_sdiff.mp this).2
      have hlstar_unique : ∀ l, l ∉ img → l = lstar := by
        intro l hl
        have : l ∈ Finset.univ \ img := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩
        rw [hlstar_eq, Finset.mem_singleton] at this
        exact this
      by_cases hmem : (c (S.vert lstar)).1 ∈ S.π
      · -- Repeated label case: (c (S.vert lstar)).1 = i₀ ∈ S.π
        let i₀ := (c (S.vert lstar)).1
        let l₀ := w i₀ hmem
        have hlstar_lab : c (S.vert lstar) = (i₀, S.sign i₀) := by
          have h1 := hw i₀ hmem
          have h2 := hno_simp S lstar l₀ (by rw [h1])
          exact Prod.ext rfl (by rw [h2, h1])
        have hl₀_ne : l₀ ≠ lstar := fun h => hlstar_nmem (h ▸ Finset.mem_image.mpr
          ⟨⟨i₀, hmem⟩, List.mem_toFinset.mpr (List.mem_attach _ _), rfl⟩)
        have hset : Finset.univ.filter (fun opt : Option (Fin (S.π.length + 1)) => isValidPair ⟨S, opt⟩) =
            {some l₀, some lstar} := by
          ext opt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rcases opt with _ | l
          · constructor
            · rintro ⟨_, l', hl'⟩
              by_cases hli : l' ∈ img
              · obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hli
                have hwi := hw i hi
                rw [congrArg Prod.fst hwi] at hl'
                exact absurd hi hl'
              · rw [hlstar_unique l' hli] at hl'
                exact absurd hmem hl'
            · rintro (h | h) <;> simp at h
          · constructor
            · intro hl
              by_cases heq1 : l = l₀
              · left; simp [heq1]
              · by_cases heq2 : l = lstar
                · right; simp [heq2]
                · exfalso
                  have hl_img : l ∈ img := by_contra fun hn => heq2 (hlstar_unique l hn)
                  obtain ⟨⟨i₁, hi₁⟩, _, hli₁⟩ := Finset.mem_image.mp hl_img
                  have hi₁_ne : i₁ ≠ i₀ := fun heq => heq1 (by subst heq; exact hli₁.symm)
                  obtain ⟨l', hl'ne, hl'eq⟩ := hl i₁ hi₁
                  by_cases hl'img : l' ∈ img
                  · obtain ⟨⟨i', hi'⟩, _, rfl⟩ := Finset.mem_image.mp hl'img
                    have hci' := hw i' hi'
                    rw [hl'eq] at hci'
                    have : i' = i₁ := (congrArg Prod.fst hci').symm
                    subst this
                    exact hl'ne hli₁
                  · rw [hlstar_unique l' hl'img, hlstar_lab] at hl'eq
                    exact hi₁_ne (congrArg Prod.fst hl'eq).symm
            · rintro (h | h) <;> obtain ⟨rfl⟩ := h <;> intro i hi
              · by_cases hi_eq : i = i₀
                · subst hi_eq; exact ⟨lstar, hl₀_ne.symm, hlstar_lab⟩
                · refine ⟨w i hi, fun heq => hi_eq ?_, hw i hi⟩
                  have := hw i hi
                  rw [heq] at this
                  have h1 := hw i₀ hmem
                  rw [this] at h1
                  exact congrArg Prod.fst h1
              · exact ⟨w i hi, fun heq => hlstar_nmem (heq ▸ Finset.mem_image.mpr
                  ⟨⟨i, hi⟩, List.mem_toFinset.mpr (List.mem_attach _ _), rfl⟩), hw i hi⟩
        rw [hset, Finset.card_pair (by intro h; exact hl₀_ne (Option.some.inj h))]
      · -- Extra label case: (c (S.vert lstar)).1 ∉ S.π
        have hset : Finset.univ.filter (fun opt : Option (Fin (S.π.length + 1)) => isValidPair ⟨S, opt⟩) =
            {none, some lstar} := by
          ext opt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rcases opt with _ | l
          · simp only [true_or, iff_true]
            exact ⟨hv, lstar, hmem⟩
          · constructor
            · intro hl
              right; congr 1
              by_contra hne_l
              have hl_img : l ∈ img := by_contra fun hn => hne_l (hlstar_unique l hn)
              obtain ⟨⟨i₁, hi₁⟩, _, hli₁⟩ := Finset.mem_image.mp hl_img
              obtain ⟨l', hl'ne, hl'eq⟩ := hl i₁ hi₁
              by_cases hl'img : l' ∈ img
              · obtain ⟨⟨i', hi'⟩, _, rfl⟩ := Finset.mem_image.mp hl'img
                have hci' := hw i' hi'
                rw [hl'eq] at hci'
                have : i' = i₁ := (congrArg Prod.fst hci').symm
                subst this
                exact hl'ne hli₁
              · rw [hlstar_unique l' hl'img] at hl'eq
                exact hmem (hl'eq ▸ hi₁)
            · rintro (h | h)
              · simp at h
              · obtain ⟨rfl⟩ := h
                intro i hi
                exact ⟨w i hi, fun heq => hlstar_nmem (heq ▸ Finset.mem_image.mpr
                  ⟨⟨i, hi⟩, List.mem_toFinset.mpr (List.mem_attach _ _), rfl⟩), hw i hi⟩
        rw [hset, Finset.card_pair (by simp)]
    · have hset : Finset.univ.filter (fun opt : Option (Fin (S.π.length + 1)) => isValidPair ⟨S, opt⟩) = ∅ := by
        ext opt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rcases opt with _ | l
        · exact fun h => hv h.1
        · exact fun h => hv fun i hi => let ⟨l', _, hl'⟩ := h i hi; ⟨l', hl'⟩
      rw [hset, Finset.card_empty]
  -- Total number of valid pairs is even
  let V := { p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) // isValidPair p }
  have hV_even : Fintype.card V % 2 = 0 := by
    have hcard : Fintype.card V =
        ∑ S : TSimplex n N, (Finset.univ.filter (fun opt : Option (Fin (S.π.length + 1)) =>
          isValidPair ⟨S, opt⟩)).card := by
      rw [Fintype.card_subtype]
      have heq : Finset.univ.filter (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) =>
          isValidPair p) =
          Finset.univ.sigma (fun S : TSimplex n N =>
            Finset.univ.filter (fun opt : Option (Fin (S.π.length + 1)) => isValidPair ⟨S, opt⟩)) := by
        ext ⟨S, opt⟩
        simp
      rw [heq, Finset.card_sigma]
    rw [hcard, Finset.sum_nat_mod]
    simp [hfiber_even]
  -- Define the involution τ on V
  let S₀ : TSimplex n N :=
    { π := []
      nodup := List.nodup_nil
      a := fun _ => 0
      ha_zero := fun _ _ => rfl
      ha_bounds := fun _ h => absurd h (List.not_mem_nil) }
  let x₀ : V := ⟨⟨S₀, some 0⟩, fun _ h => absurd h (List.not_mem_nil)⟩
  have vert_congr : ∀ {S T : TSimplex n N}, S = T →
      ∀ (l : Fin (S.π.length + 1)) (l' : Fin (T.π.length + 1)), l.1 = l'.1 → S.vert l = T.vert l' := by
    intro S T hST l l' hl; subst hST; congr 1; exact Fin.ext hl
  -- Helper: given (S, none) in V, pick lstar and (j, s)
  have hextend : ∀ (S : TSimplex n N), isValidPair ⟨S, none⟩ →
      ∃ p' : Σ S' : TSimplex n N, Option (Fin (S'.π.length + 1)),
        isValidPair p' ∧
        (∃ (lstar : Fin (S.π.length + 1)) (hj : (c (S.vert lstar)).1 ∉ S.π),
          let j := (c (S.vert lstar)).1
          let s := (c (S.vert lstar)).2
          p' = ⟨S.extend j hj s hN, some (if hs : s then ⟨S.π.length + 1, by simp [TSimplex.extend, hs]⟩
            else ⟨0, by simp [TSimplex.extend, hs]⟩)⟩) := by
    intro S ⟨hv, lstar, hlstar⟩
    let j := (c (S.vert lstar)).1
    let s := (c (S.vert lstar)).2
    let S' := S.extend j hlstar s hN
    let l' : Fin (S'.π.length + 1) :=
      if hs : s then ⟨S.π.length + 1, by simp [S', TSimplex.extend, hs]⟩
      else ⟨0, by simp [S', TSimplex.extend, hs]⟩
    have hvalid' : isValidPair ⟨S', some l'⟩ := by
      intro i hi
      by_cases hij : i = j
      · rw [hij] at *
        have hsign' : S'.sign j = s := by
          dsimp only [TSimplex.sign, S', TSimplex.extend]
          by_cases hs : s
          · simp [hs, S.ha_zero j hlstar]
          · simp [hs, Function.update_self]
        by_cases hs : s
        · refine ⟨⟨lstar.1, by simp [S', TSimplex.extend, hs]⟩, ?_, ?_⟩
          · simp [l', hs, Fin.ext_iff]; have := lstar.2; omega
          · have hv_eq : S'.vert ⟨lstar.1, by simp [S', TSimplex.extend, hs]⟩ = S.vert lstar :=
              (vert_congr (show S' = S.extend j hlstar true hN from by simp [S', hs]) _ _ rfl).trans
                (S.extend_vert_true j hlstar hN lstar)
            rw [hv_eq, hsign']
        · refine ⟨⟨lstar.1 + 1, by simp [S', TSimplex.extend, hs]; have := lstar.2; omega⟩, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [l', hs] at this
          · have hcs : (c (S.vert lstar)).2 = false := Bool.eq_false_iff.mpr hs
            have hv_eq : S'.vert ⟨lstar.1 + 1, by simp [S', TSimplex.extend, hs]; have := lstar.2; omega⟩ = S.vert lstar :=
              (vert_congr (show S' = S.extend j hlstar false hN from by simp [S', hs]) _ _ rfl).trans
                (S.extend_vert_false j hlstar hN lstar)
            rw [hv_eq, hsign']
      · have hiS : i ∈ S.π := by
          dsimp only [S', TSimplex.extend] at hi
          split_ifs at hi with hs
          · rcases List.mem_append.mp hi with h1 | h2
            · exact h1
            · exact absurd (List.mem_singleton.mp h2) hij
          · rcases List.mem_cons.mp hi with rfl | h2
            · exact absurd rfl hij
            · exact h2
        have hsign' : S'.sign i = S.sign i := by
          dsimp only [TSimplex.sign, S', TSimplex.extend]
          split_ifs <;> simp [Function.update_of_ne hij]
        obtain ⟨l, hl⟩ := hv i hiS
        by_cases hs : s
        · refine ⟨⟨l.1, by simp [S', TSimplex.extend, hs]⟩, ?_, ?_⟩
          · simp [l', hs, Fin.ext_iff]; have := l.2; omega
          · have hv_eq : S'.vert ⟨l.1, by simp [S', TSimplex.extend, hs]⟩ = S.vert l :=
              (vert_congr (show S' = S.extend j hlstar true hN from by simp [S', hs]) _ _ rfl).trans
                (S.extend_vert_true j hlstar hN l)
            rw [hv_eq, hsign']; exact hl
        · refine ⟨⟨l.1 + 1, by simp [S', TSimplex.extend, hs]; have := l.2; omega⟩, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [l', hs] at this
          · have hv_eq : S'.vert ⟨l.1 + 1, by simp [S', TSimplex.extend, hs]; have := l.2; omega⟩ = S.vert l :=
              (vert_congr (show S' = S.extend j hlstar false hN from by simp [S', hs]) _ _ rfl).trans
                (S.extend_vert_false j hlstar hN l)
            rw [hv_eq, hsign']; exact hl
    exact ⟨⟨S', some l'⟩, hvalid', lstar, hlstar, rfl⟩
  let step : V → Σ S' : TSimplex n N, Option (Fin (S'.π.length + 1)) := fun ⟨x1, hx⟩ =>
    match x1, hx with
    | ⟨S, none⟩, hnone =>
      (hextend S hnone).choose
    | ⟨S, some l⟩, _ =>
      if hne : S.π = [] then ⟨S, some l⟩
      else if hl0 : l.1 = 0 then
        let i₀ := S.π.head hne
        if ha : S.a i₀ = -1 then ⟨S.dropHead hne ha, none⟩
        else if hb : S.a i₀ = (N : ℤ) - 1 then
          ⟨S.antipodal, some ⟨S.π.length, by simp [TSimplex.antipodal]⟩⟩
        else
          have hlt : S.a i₀ + 1 < N := by have := S.ha_bounds i₀ (List.head_mem hne); omega
          ⟨S.rotHeadToLast hne hlt, some ⟨S.π.length, by simp [TSimplex.rotHeadToLast]; omega⟩⟩
      else if hll : l.1 = S.π.length then
        let i₁ := S.π.getLast hne
        if ha : S.a i₁ = 0 then ⟨S.dropLast hne ha, none⟩
        else if hb : S.a i₁ = -(N : ℤ) then
          ⟨S.antipodal, some ⟨0, by simp [TSimplex.antipodal]⟩⟩
        else
          have hgt : -(N : ℤ) < S.a i₁ := by have := S.ha_bounds i₁ (List.getLast_mem hne); omega
          ⟨S.rotLastToHead hne hgt, some ⟨0, by simp [TSimplex.rotLastToHead]⟩⟩
      else
        have hj : (l.1 - 1) + 1 < S.π.length := by omega
        ⟨S.swapAdj (l.1 - 1) hj, some ⟨l.1, by rw [TSimplex.swapAdj_length]; exact l.2⟩⟩
  have hstep_valid : ∀ x : V, isValidPair (step x) := by
    intro ⟨⟨S, opt⟩, hx⟩
    rcases opt with _ | l
    · exact (hextend S hx).choose_spec.1
    · dsimp only [step]
      split_ifs with hne hl0 ha hb hll ha' hb'
      · exact hx
      · -- dropHead -> none
        refine ⟨fun i hi => ?_, ?_⟩
        · have htl : i ∈ S.π := List.mem_of_mem_tail hi
          obtain ⟨l', hl'ne, hl'eq⟩ := hx i htl
          have hl'pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h => hl'ne (Fin.ext (by omega)))
          refine ⟨⟨l'.1 - 1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
          have hv : (S.dropHead hne ha).vert ⟨l'.1 - 1, by dsimp only [TSimplex.dropHead]; rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩ = S.vert l' :=
            (S.dropHead_vert hne ha ⟨l'.1 - 1, by rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩).trans
              (vert_congr rfl _ _ (by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega))
          have hnd := S.nodup; rw [← List.cons_head_tail hne] at hnd
          have hne_hd : i ≠ S.π.head hne := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hi)
          have hsign : (S.dropHead hne ha).sign i = S.sign i := by
            simp [TSimplex.sign, TSimplex.dropHead, Function.update_of_ne hne_hd]
          rw [hv, hsign]; exact hl'eq
        · obtain ⟨l', hl'ne, hl'eq⟩ := hx (S.π.head hne) (List.head_mem hne)
          have hl'pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h => hl'ne (Fin.ext (by omega)))
          refine ⟨⟨l'.1 - 1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
          have hv : (S.dropHead hne ha).vert ⟨l'.1 - 1, by dsimp only [TSimplex.dropHead]; rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩ = S.vert l' :=
            (S.dropHead_vert hne ha ⟨l'.1 - 1, by rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩).trans
              (vert_congr rfl _ _ (by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega))
          rw [hv]
          have hc1 : (c (S.vert l')).1 = S.π.head hne := congrArg Prod.fst hl'eq
          rw [hc1]
          have hnd := S.nodup; rw [← List.cons_head_tail hne] at hnd
          exact (List.nodup_cons.mp hnd).1
      · -- antipodal from l = 0, a i₀ = N - 1
        intro i hi
        have hiS : i ∈ S.π := List.mem_reverse.mp hi
        obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
        have hl'pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h => hl'ne (Fin.ext (by omega)))
        refine ⟨⟨(Fin.rev l').1, by simp [TSimplex.antipodal]⟩, ?_, ?_⟩
        · simp [Fin.ext_iff, Fin.val_rev]; omega
        · have hv := S.antipodal_vert l'
          have hbd_i₀ : |S.vert l' (S.π.head hne)| = N := by
            dsimp only [TSimplex.vert]
            have hmem : S.π.head hne ∈ S.π.take l'.1 := by
              refine List.mem_iff_getElem.mpr ⟨0, by rw [List.length_take]; omega, ?_⟩
              rw [List.getElem_take, List.head_eq_getElem_zero]
            simp only [hmem, ↓reduceIte, hb]
            have hN1 : (N : ℤ) - 1 + 1 = N := by ring
            rw [hN1, abs_of_nonneg (by omega)]
          have hc_anti := hc (S.vert l') (S.vert_bounds hN l') ⟨S.π.head hne, hbd_i₀⟩
          have hv_eq : S.antipodal.vert ⟨(Fin.rev l').1, by simp [TSimplex.antipodal]⟩ =
              fun k => -(S.vert l' k) := by
            convert hv using 1
          rw [hv_eq, hc_anti, hl'eq, S.antipodal_sign hiS]
      · -- rotHeadToLast
        intro i hi
        have hlt : S.a (S.π.head hne) + 1 < N := by
          have := S.ha_bounds _ (List.head_mem hne); omega
        have hiS : i ∈ S.π := by
          dsimp only [TSimplex.rotHeadToLast] at hi
          rw [← List.cons_head_tail hne]
          rcases List.mem_append.mp hi with h1 | h2
          · exact List.mem_cons_of_mem _ h1
          · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self
        obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
        have hl'pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h => hl'ne (Fin.ext (by omega)))
        have hlen_lt : l'.1 - 1 < S.π.length := by omega
        refine ⟨⟨l'.1 - 1, by simp [TSimplex.rotHeadToLast]; omega⟩, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · have hv := S.rotHeadToLast_vert hne hlt ⟨l'.1 - 1, hlen_lt⟩
          have hv' : (S.rotHeadToLast hne hlt).vert ⟨l'.1 - 1, by simp [TSimplex.rotHeadToLast]; omega⟩ =
              S.vert l' := by
            convert hv using 1; ext; simp [Nat.sub_add_cancel hl'pos]
          have hsign : (S.rotHeadToLast hne hlt).sign i = S.sign i := by
            dsimp only [TSimplex.sign, TSimplex.rotHeadToLast]
            by_cases hhd : i = S.π.head hne
            · subst hhd; simp only [Function.update_self, decide_eq_decide]; omega
            · simp [Function.update_of_ne hhd]
          rw [hv', hsign, hl'eq]
      · -- dropLast -> none
        refine ⟨fun i hi => ?_, ?_⟩
        · have hiS : i ∈ S.π := (List.dropLast_sublist _).mem hi
          obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
          have hl'lt : l'.1 < S.π.length := by
            have := l'.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
              (fun h => hl'ne (Fin.ext (by omega)))
          refine ⟨⟨l'.1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
          have hv := S.dropLast_vert hne ha' ⟨l'.1, by rw [List.length_dropLast]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩
          have hsign : (S.dropLast hne ha').sign i = S.sign i := rfl
          rw [hv, hsign]; convert hl'eq
        · obtain ⟨l', hl'ne, hl'eq⟩ := hx (S.π.getLast hne) (List.getLast_mem hne)
          have hl'lt : l'.1 < S.π.length := by
            have := l'.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
              (fun h => hl'ne (Fin.ext (by omega)))
          refine ⟨⟨l'.1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
          have hv := S.dropLast_vert hne ha' ⟨l'.1, by rw [List.length_dropLast]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩
          rw [hv, show (⟨l'.1, _⟩ : Fin (S.π.length + 1)) = l' from Fin.ext rfl]
          rw [congrArg Prod.fst hl'eq]
          have hnd := S.nodup
          rw [← List.dropLast_append_getLast hne] at hnd
          exact fun h => (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton.mpr rfl) rfl
      · -- antipodal from l = last, a i₁ = -N
        intro i hi
        have hiS : i ∈ S.π := List.mem_reverse.mp hi
        obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
        have hl'lt : l'.1 < S.π.length := by
          have := l'.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
            (fun h => hl'ne (Fin.ext (by omega)))
        refine ⟨⟨(Fin.rev l').1, by simp [TSimplex.antipodal]⟩, ?_, ?_⟩
        · simp [Fin.ext_iff, Fin.val_rev]; omega
        · have hv := S.antipodal_vert l'
          have hbd_i₁ : |S.vert l' (S.π.getLast hne)| = N := by
            dsimp only [TSimplex.vert]
            have hnot : S.π.getLast hne ∉ S.π.take l'.1 := by
              intro hmem
              obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
              have hk_lt : k < S.π.length - 1 := by rw [List.length_take] at hk; omega
              rw [List.getElem_take] at hkeq
              have hlst : S.π.getLast hne = S.π[S.π.length - 1] := List.getLast_eq_getElem hne
              rw [hlst] at hkeq
              have : k = S.π.length - 1 := S.nodup.getElem_inj_iff.mp hkeq
              omega
            simp only [hnot, ↓reduceIte, hb']
            simp [abs_neg, abs_of_nonneg (Int.natCast_nonneg N)]
          have hc_anti := hc (S.vert l') (S.vert_bounds hN l') ⟨S.π.getLast hne, hbd_i₁⟩
          rw [hv, hc_anti, hl'eq, S.antipodal_sign hiS]
      · -- rotLastToHead
        intro i hi
        have hgt : -(N : ℤ) < S.a (S.π.getLast hne) := by
          have := S.ha_bounds _ (List.getLast_mem hne); omega
        have hiS : i ∈ S.π := by
          dsimp only [TSimplex.rotLastToHead] at hi
          rw [← List.dropLast_append_getLast hne]
          rcases List.mem_cons.mp hi with rfl | h1
          · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact List.mem_append_left _ h1
        obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
        have hl'lt : l'.1 < S.π.length := by
          have := l'.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
            (fun h => hl'ne (Fin.ext (by omega)))
        refine ⟨⟨l'.1 + 1, by simp [TSimplex.rotLastToHead]; omega⟩, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; simp at this
        · have hv := S.rotLastToHead_vert hne hgt ⟨l'.1, hl'lt⟩
          have hv' : (S.rotLastToHead hne hgt).vert ⟨l'.1 + 1, by simp [TSimplex.rotLastToHead]; omega⟩ =
              S.vert l' :=
            (S.rotLastToHead_vert hne hgt ⟨l'.1, hl'lt⟩).trans (vert_congr rfl _ _ rfl)
          have hsign : (S.rotLastToHead hne hgt).sign i = S.sign i := by
            dsimp only [TSimplex.sign, TSimplex.rotLastToHead]
            by_cases hlst : i = S.π.getLast hne
            · subst hlst; simp only [Function.update_self, decide_eq_decide]; omega
            · simp [Function.update_of_ne hlst]
          rw [hv', hsign, hl'eq]
      · -- swapAdj
        intro i hi
        have hj : (l.1 - 1) + 1 < S.π.length := by omega
        have hiS : i ∈ S.π := by
          have hsp : S.π = S.π.take (l.1 - 1) ++ [S.π[l.1 - 1], S.π[l.1 - 1 + 1]] ++ S.π.drop (l.1 - 1 + 2) := by
            have h1 := List.take_append_drop (l.1 - 1) S.π
            have h2 : S.π.drop (l.1 - 1) = S.π[l.1 - 1] :: S.π.drop (l.1 - 1 + 1) := by
              rw [← List.getElem_cons_drop (by omega)]
            have h3 : S.π.drop (l.1 - 1 + 1) = S.π[l.1 - 1 + 1] :: S.π.drop (l.1 - 1 + 2) := by
              rw [← List.getElem_cons_drop hj]
            rw [h2, h3] at h1; rw [List.append_assoc]; exact h1.symm
          have hperm : (S.swapAdj (l.1 - 1) hj).π.Perm S.π := by
            dsimp only [TSimplex.swapAdj]
            conv_rhs => rw [hsp]
            simp only [List.append_assoc]
            exact (List.Perm.swap _ _ _).append_left _
          exact hperm.mem_iff.mp hi
        obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
        have hl'ne_j : l'.1 ≠ (l.1 - 1) + 1 := by
          intro h; exact hl'ne (Fin.ext (by omega))
        refine ⟨⟨l'.1, by rw [TSimplex.swapAdj_length]; exact l'.2⟩, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; simp at this; exact hl'ne (Fin.ext this)
        · have hv := S.swapAdj_vert_ne (l.1 - 1) hj l' hl'ne_j
          have hsign : (S.swapAdj (l.1 - 1) hj).sign i = S.sign i := rfl
          rw [hv, hsign, hl'eq]
  let τ : V → V := fun x => ⟨step x, hstep_valid x⟩
  have hτ : ∀ x : V, τ (τ x) = x := by
    intro ⟨⟨S, opt⟩, hx⟩
    apply Subtype.ext
    have hstep_congr : ∀ {a b : V}, a.1 = b.1 → step a = step b := by
      intro ⟨a1, ha1⟩ ⟨b1, hb1⟩ hab; subst hab; rfl
    rcases opt with _ | l
    · -- (S, none) -> (S.extend, some) -> (S, none)
      obtain ⟨hval, lstar, hlstar, hspec⟩ := (hextend S hx).choose_spec
      by_cases hs : (c (S.vert lstar)).2
      · have hspec' : (hextend S hx).choose =
            ⟨S.extend (c (S.vert lstar)).1 hlstar true hN,
              some ⟨S.π.length + 1, by simp [TSimplex.extend]⟩⟩ := by
          have aux : ∀ (b : Bool) (hb : b = true)
              (p : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))),
              p = ⟨S.extend (c (S.vert lstar)).1 hlstar b hN,
                some (if hb' : b then ⟨S.π.length + 1, by simp [TSimplex.extend, hb']⟩
                  else ⟨0, by simp [TSimplex.extend, hb']⟩)⟩ →
              p = ⟨S.extend (c (S.vert lstar)).1 hlstar true hN,
                some ⟨S.π.length + 1, by simp [TSimplex.extend]⟩⟩ := by
            intro b hb p hp; subst hb; simpa using hp
          exact aux _ hs _ hspec
        have hval' := hval
        rw [hspec'] at hval'
        dsimp only [τ]
        conv_lhs => arg 1; arg 1; dsimp only [step]
        rw [hstep_congr (a := ⟨_, (hextend S hx).choose_spec.1⟩) (b := ⟨_, hval'⟩) hspec']
        dsimp only [step]
        have hne : (S.extend (c (S.vert lstar)).1 hlstar true hN).π ≠ [] := by simp [TSimplex.extend]
        have hl0 : ¬ ((S.extend (c (S.vert lstar)).1 hlstar true hN).π.length = 0) := by
          simp [TSimplex.extend]
        have hll : S.π.length + 1 = (S.extend (c (S.vert lstar)).1 hlstar true hN).π.length := by
          simp [TSimplex.extend]
        have ha : (S.extend (c (S.vert lstar)).1 hlstar true hN).a
            ((S.extend (c (S.vert lstar)).1 hlstar true hN).π.getLast hne) = 0 := by
          simp [TSimplex.extend, S.ha_zero _ hlstar]
        simp only [hne, ↓reduceDIte, hl0, hll, ha]
        exact congrArg (fun T : TSimplex n N =>
          (⟨T, none⟩ : Σ A : TSimplex n N, Option (Fin (A.π.length + 1))))
          (S.extend_true_dropLast _ hlstar hN)
      · have hcs : (c (S.vert lstar)).2 = false := Bool.eq_false_iff.mpr hs
        have hspec' : (hextend S hx).choose =
            ⟨S.extend (c (S.vert lstar)).1 hlstar false hN,
              some ⟨0, by simp [TSimplex.extend]⟩⟩ := by
          have aux : ∀ (b : Bool) (hb : b = false)
              (p : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))),
              p = ⟨S.extend (c (S.vert lstar)).1 hlstar b hN,
                some (if hb' : b then ⟨S.π.length + 1, by simp [TSimplex.extend, hb']⟩
                  else ⟨0, by simp [TSimplex.extend, hb']⟩)⟩ →
              p = ⟨S.extend (c (S.vert lstar)).1 hlstar false hN,
                some ⟨0, by simp [TSimplex.extend]⟩⟩ := by
            intro b hb p hp; subst hb; simpa using hp
          exact aux _ hcs _ hspec
        have hval' := hval
        rw [hspec'] at hval'
        dsimp only [τ]
        conv_lhs => arg 1; arg 1; dsimp only [step]
        rw [hstep_congr (a := ⟨_, (hextend S hx).choose_spec.1⟩) (b := ⟨_, hval'⟩) hspec']
        dsimp only [step]
        have hne : (S.extend (c (S.vert lstar)).1 hlstar false hN).π ≠ [] := by simp [TSimplex.extend]
        have ha : (S.extend (c (S.vert lstar)).1 hlstar false hN).a
            ((S.extend (c (S.vert lstar)).1 hlstar false hN).π.head hne) = -1 := by
          simp [TSimplex.extend, Function.update_self]
        rw [dite_eq_right hne, dite_eq_left rfl, dite_eq_left ha]
        exact congrArg (fun T : TSimplex n N =>
          (⟨T, none⟩ : Σ A : TSimplex n N, Option (Fin (A.π.length + 1))))
          (S.extend_false_dropHead _ hlstar hN)
    · dsimp only [τ]
      conv_lhs => arg 1; arg 1; dsimp only [step]
      split_ifs with hne hl0 ha hb hll ha' hb'
      · simp [step, hne]
      · -- dropHead -> none -> extend back to (S, some l)
        have hnone_val : isValidPair ⟨S.dropHead hne ha, none⟩ := by
          refine ⟨fun i hi => ?_, ?_⟩
          · have htl : i ∈ S.π := List.mem_of_mem_tail hi
            obtain ⟨l', hl'ne, hl'eq⟩ := hx i htl
            have hl'pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h => hl'ne (Fin.ext (by omega)))
            refine ⟨⟨l'.1 - 1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
            have hv : (S.dropHead hne ha).vert ⟨l'.1 - 1, by dsimp only [TSimplex.dropHead]; rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩ = S.vert l' :=
              (S.dropHead_vert hne ha ⟨l'.1 - 1, by rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩).trans
                (vert_congr rfl _ _ (by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega))
            have hnd := S.nodup; rw [← List.cons_head_tail hne] at hnd
            have hne_hd : i ≠ S.π.head hne := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hi)
            have hsign : (S.dropHead hne ha).sign i = S.sign i := by
              simp [TSimplex.sign, TSimplex.dropHead, Function.update_of_ne hne_hd]
            rw [hv, hsign]; exact hl'eq
          · obtain ⟨l', hl'ne, hl'eq⟩ := hx (S.π.head hne) (List.head_mem hne)
            have hl'pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h => hl'ne (Fin.ext (by omega)))
            refine ⟨⟨l'.1 - 1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
            have hv : (S.dropHead hne ha).vert ⟨l'.1 - 1, by dsimp only [TSimplex.dropHead]; rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩ = S.vert l' :=
              (S.dropHead_vert hne ha ⟨l'.1 - 1, by rw [List.length_tail]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩).trans
                (vert_congr rfl _ _ (by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega))
            rw [hv, congrArg Prod.fst hl'eq]
            have hnd := S.nodup; rw [← List.cons_head_tail hne] at hnd
            exact (List.nodup_cons.mp hnd).1
        obtain ⟨hval', lstar, hlstar, hspec⟩ := (hextend (S.dropHead hne ha) hnone_val).choose_spec
        rw [hspec] at hval'
        -- Unique extra vertex in S.dropHead hne ha
        obtain ⟨l₀, hl₀ne, hl₀eq⟩ := hx (S.π.head hne) (List.head_mem hne)
        have hl₀pos : 0 < l₀.1 := Nat.pos_of_ne_zero (fun h => hl₀ne (Fin.ext (by omega)))
        let l₀' : Fin ((S.dropHead hne ha).π.length + 1) :=
          ⟨l₀.1 - 1, by dsimp only [TSimplex.dropHead]; have h1 := @List.length_tail _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l₀.2; omega⟩
        have hlstar_eq : lstar = l₀' := by
          by_contra hne_l
          choose w hw using fun i (hi : i ∈ (S.dropHead hne ha).π) => hnone_val.1 i hi
          let img : Finset (Fin ((S.dropHead hne ha).π.length + 1)) :=
            (S.dropHead hne ha).π.attach.toFinset.image (fun x => w x.1 x.2)
          have hw_inj : ∀ x y : {i // i ∈ (S.dropHead hne ha).π}, w x.1 x.2 = w y.1 y.2 → x = y := by
            intro x y heq
            have h1 := hw x.1 x.2; have h2 := hw y.1 y.2; rw [heq, h2] at h1
            exact Subtype.ext (congrArg Prod.fst h1).symm
          have himg_card : img.card = (S.dropHead hne ha).π.length := by
            rw [Finset.card_image_of_injective _ hw_inj,
              List.toFinset_card_of_nodup (S.dropHead hne ha).nodup.attach]
            simp
          have hlstar_n : lstar ∉ img := by
            intro hm; obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp hm
            exact hlstar ((heq ▸ hw i hi) ▸ hi)
          have hl₀'_n : l₀' ∉ img := by
            intro hm; obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp hm
            have hv : (S.dropHead hne ha).vert l₀' = S.vert l₀ :=
              (S.dropHead_vert hne ha l₀').trans (vert_congr rfl _ _ (by simp [l₀']; omega))
            have h1 := hw i hi; rw [heq, hv] at h1
            rw [hl₀eq] at h1
            have hnd := S.nodup; rw [← List.cons_head_tail hne] at hnd
            have hi' : i ∈ S.π.tail := hi
            have hi_eq : S.π.head hne = i := congrArg Prod.fst h1
            rw [← hi_eq] at hi'
            exact (List.nodup_cons.mp hnd).1 hi'
          have hsub : insert lstar (insert l₀' img) ⊆ Finset.univ := Finset.subset_univ _
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne_l, hlstar_n]),
            Finset.card_insert_of_notMem hl₀'_n, himg_card, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        have hc_lstar : c ((S.dropHead hne ha).vert lstar) = (S.π.head hne, false) := by
          rw [hlstar_eq]
          have hv : (S.dropHead hne ha).vert l₀' = S.vert l₀ :=
            (S.dropHead_vert hne ha l₀').trans (vert_congr rfl _ _ (by simp [l₀']; omega))
          rw [hv, hl₀eq]
          simp [TSimplex.sign, ha]
        have hc1 : (c ((S.dropHead hne ha).vert lstar)).1 = S.π.head hne := congrArg Prod.fst hc_lstar
        have hc2 : (c ((S.dropHead hne ha).vert lstar)).2 = false := congrArg Prod.snd hc_lstar
        have hstep_none : ∀ p, step ⟨⟨S.dropHead hne ha, none⟩, p⟩ = (hextend (S.dropHead hne ha) hnone_val).choose :=
          fun _ => rfl
        have hspec' : (hextend (S.dropHead hne ha) hnone_val).choose =
            ⟨(S.dropHead hne ha).extend (c ((S.dropHead hne ha).vert lstar)).1 hlstar false hN,
              some ⟨0, by simp [TSimplex.extend]⟩⟩ := by
          have aux : ∀ (b : Bool) (hb : b = false)
              (p : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))),
              p = ⟨(S.dropHead hne ha).extend (c ((S.dropHead hne ha).vert lstar)).1 hlstar b hN,
                some (if hb' : b then ⟨(S.dropHead hne ha).π.length + 1, by simp [TSimplex.extend, hb']⟩
                  else ⟨0, by simp [TSimplex.extend, hb']⟩)⟩ →
              p = ⟨(S.dropHead hne ha).extend (c ((S.dropHead hne ha).vert lstar)).1 hlstar false hN,
                some ⟨0, by simp [TSimplex.extend]⟩⟩ := by
            intro b hb p hp; subst hb; simpa using hp
          exact aux _ hc2 _ hspec
        rw [hstep_none]; swap; exact hnone_val
        rw [hspec']
        have hS_eq : (S.dropHead hne ha).extend (c ((S.dropHead hne ha).vert lstar)).1 hlstar
            false hN = S := by
          apply TSimplex.ext
          · simp only [hc1]
            simp [TSimplex.extend, TSimplex.dropHead, List.cons_head_tail hne]
          · funext i
            simp only [hc1]
            simp only [TSimplex.extend, TSimplex.dropHead, Bool.false_eq_true, ↓reduceIte]
            by_cases hhd : i = S.π.head hne
            · subst hhd; simp [Function.update_self, ha]
            · simp [Function.update_of_ne hhd]
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m k : ℕ} (ha : m < A.π.length + 1)
            (hb : k < B.π.length + 1) (hm : m = k),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨k, hb⟩⟩ := by
          intro A B h m k ha hb hm; subst h; subst hm; rfl
        have hfin : (⟨S, some ⟨l.1, l.2⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨S, some l⟩ := by
          congr 2
        refine (hsigma hS_eq (by simp [TSimplex.extend]) l.2 ?_).trans hfin
        simp [hl0]
      · -- antipodal -> antipodal
        dsimp only [step]
        have hne' : S.antipodal.π ≠ [] := by simp [TSimplex.antipodal, hne]
        have hl0' : ¬ (S.antipodal.π.length = 0) := by simp [TSimplex.antipodal, hne]
        have hll' : S.π.length = S.antipodal.π.length := by simp [TSimplex.antipodal]
        have hb'_anti : S.antipodal.a (S.antipodal.π.getLast hne') = -(N : ℤ) := by
          have hlst : S.antipodal.π.getLast hne' = S.π.head hne := by
            simp [TSimplex.antipodal, List.getLast_reverse]
          rw [hlst]
          simp only [TSimplex.antipodal, List.head_mem hne, ↓reduceIte, hb]
          ring
        have ha'_anti : S.antipodal.a (S.antipodal.π.getLast hne') ≠ 0 := by
          have : (0 : ℤ) < N := Int.natCast_pos.mpr hN
          rw [hb'_anti]; omega
        simp only [hne', ↓reduceDIte, hl0', hll']
        rw [dite_eq_right ha'_anti, dite_eq_left hb'_anti]
        have haa := S.antipodal_antipodal
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m : ℕ} (ha : m < A.π.length + 1) (hb : m < B.π.length + 1),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨m, hb⟩⟩ := by
          intro A B h m ha hb; subst h; rfl
        rw [show (⟨0, by simp [TSimplex.antipodal]⟩ : Fin (S.antipodal.antipodal.π.length + 1)) =
            ⟨l.1, by rw [haa]; exact l.2⟩ from Fin.ext (by simp [hl0])]
        have hfin : (⟨S, some ⟨l.1, l.2⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨S, some l⟩ := by
          congr 2
        exact (hsigma haa _ l.2).trans hfin
      · -- rotHeadToLast -> rotLastToHead
        dsimp only [step]
        have hlt : S.a (S.π.head hne) + 1 < N := by
          have := S.ha_bounds _ (List.head_mem hne); omega
        have hne' : (S.rotHeadToLast hne hlt).π ≠ [] := by simp [TSimplex.rotHeadToLast]
        have hl0' : ¬ ((S.rotHeadToLast hne hlt).π.length = 0) := by simp [TSimplex.rotHeadToLast]
        have hll' : S.π.length = (S.rotHeadToLast hne hlt).π.length := by
          simp [TSimplex.rotHeadToLast, List.length_tail]; have := List.length_pos_of_ne_nil hne; omega
        have hlst : (S.rotHeadToLast hne hlt).π.getLast hne' = S.π.head hne := by
          simp [TSimplex.rotHeadToLast]
        have ha'_rot : (S.rotHeadToLast hne hlt).a ((S.rotHeadToLast hne hlt).π.getLast hne') ≠ 0 := by
          rw [hlst]; simp [TSimplex.rotHeadToLast, Function.update_self]; intro h; apply ha; omega
        have hb'_rot : (S.rotHeadToLast hne hlt).a ((S.rotHeadToLast hne hlt).π.getLast hne') ≠ -(N : ℤ) := by
          rw [hlst]; simp [TSimplex.rotHeadToLast, Function.update_self]
          have := S.ha_bounds _ (List.head_mem hne); omega
        simp only [hne', ↓reduceDIte, hl0', hll', ha'_rot, hb'_rot]
        have hrr := S.rotHeadToLast_rotLastToHead hne hlt
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m : ℕ} (ha : m < A.π.length + 1) (hb : m < B.π.length + 1),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨m, hb⟩⟩ := by
          intro A B h m ha hb; subst h; rfl
        rw [show (⟨0, by simp [TSimplex.rotLastToHead]⟩ :
            Fin (((S.rotHeadToLast hne hlt).rotLastToHead _ _).π.length + 1)) =
            ⟨l.1, by rw [hrr]; exact l.2⟩ from Fin.ext (by simp [hl0])]
        have hfin : (⟨S, some ⟨l.1, l.2⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨S, some l⟩ := by
          congr 2
        exact (hsigma hrr _ l.2).trans hfin
      · -- dropLast -> none -> extend back
        have hnone_val : isValidPair ⟨S.dropLast hne ha', none⟩ := by
          refine ⟨fun i hi => ?_, ?_⟩
          · have hiS : i ∈ S.π := (List.dropLast_sublist _).mem hi
            obtain ⟨l', hl'ne, hl'eq⟩ := hx i hiS
            have hl'lt : l'.1 < S.π.length := by
              have := l'.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
                (fun h => hl'ne (Fin.ext (by omega)))
            refine ⟨⟨l'.1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
            have hv := S.dropLast_vert hne ha' ⟨l'.1, by rw [List.length_dropLast]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩
            have hsign : (S.dropLast hne ha').sign i = S.sign i := rfl
            rw [hv, hsign]; convert hl'eq
          · obtain ⟨l', hl'ne, hl'eq⟩ := hx (S.π.getLast hne) (List.getLast_mem hne)
            have hl'lt : l'.1 < S.π.length := by
              have := l'.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
                (fun h => hl'ne (Fin.ext (by omega)))
            refine ⟨⟨l'.1, by dsimp only [TSimplex.dropHead, TSimplex.dropLast]; have h1 := @List.length_tail _ S.π; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩, ?_⟩
            have hv := S.dropLast_vert hne ha' ⟨l'.1, by rw [List.length_dropLast]; have hpos := List.length_pos_of_ne_nil hne; have h3 := l'.2; omega⟩
            rw [hv, show (⟨l'.1, _⟩ : Fin (S.π.length + 1)) = l' from Fin.ext rfl]
            rw [congrArg Prod.fst hl'eq]
            have hnd := S.nodup
            rw [← List.dropLast_append_getLast hne] at hnd
            exact fun h => (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton.mpr rfl) rfl
        obtain ⟨hval', lstar, hlstar, hspec⟩ := (hextend (S.dropLast hne ha') hnone_val).choose_spec
        rw [hspec] at hval'
        obtain ⟨l₁, hl₁ne, hl₁eq⟩ := hx (S.π.getLast hne) (List.getLast_mem hne)
        have hl₁lt : l₁.1 < S.π.length := by
          have := l₁.2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
            (fun h => hl₁ne (Fin.ext (by simp [hll, h])))
        let l₁' : Fin ((S.dropLast hne ha').π.length + 1) :=
          ⟨l₁.1, by dsimp only [TSimplex.dropLast]; have h2 := @List.length_dropLast _ S.π; have hpos := List.length_pos_of_ne_nil hne; have h3 := l₁.2; omega⟩
        have hlstar_eq : lstar = l₁' := by
          by_contra hne_l
          choose w hw using fun i (hi : i ∈ (S.dropLast hne ha').π) => hnone_val.1 i hi
          let img : Finset (Fin ((S.dropLast hne ha').π.length + 1)) :=
            (S.dropLast hne ha').π.attach.toFinset.image (fun x => w x.1 x.2)
          have hw_inj : ∀ x y : {i // i ∈ (S.dropLast hne ha').π}, w x.1 x.2 = w y.1 y.2 → x = y := by
            intro x y heq
            have h1 := hw x.1 x.2; have h2 := hw y.1 y.2; rw [heq, h2] at h1
            exact Subtype.ext (congrArg Prod.fst h1).symm
          have himg_card : img.card = (S.dropLast hne ha').π.length := by
            rw [Finset.card_image_of_injective _ hw_inj,
              List.toFinset_card_of_nodup (S.dropLast hne ha').nodup.attach]
            simp
          have hlstar_n : lstar ∉ img := by
            intro hm; obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp hm
            exact hlstar ((heq ▸ hw i hi) ▸ hi)
          have hl₁'_n : l₁' ∉ img := by
            intro hm; obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp hm
            have hv := S.dropLast_vert hne ha' l₁'
            have h1 := hw i hi; rw [heq, hv] at h1
            rw [show (⟨l₁'.1, _⟩ : Fin (S.π.length + 1)) = l₁ from Fin.ext rfl, hl₁eq] at h1
            have hnd := S.nodup; rw [← List.dropLast_append_getLast hne] at hnd
            have hi' : i ∈ S.π.dropLast := hi
            have hi_eq : S.π.getLast hne = i := congrArg Prod.fst h1
            rw [← hi_eq] at hi'
            exact (List.nodup_append.mp hnd).2.2 _ hi' _
              (List.mem_singleton.mpr rfl) rfl
          have hsub : insert lstar (insert l₁' img) ⊆ Finset.univ := Finset.subset_univ _
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne_l, hlstar_n]),
            Finset.card_insert_of_notMem hl₁'_n, himg_card, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        have hc_lstar : c ((S.dropLast hne ha').vert lstar) = (S.π.getLast hne, true) := by
          rw [hlstar_eq]
          have hv := S.dropLast_vert hne ha' l₁'
          rw [hv, show (⟨l₁'.1, _⟩ : Fin (S.π.length + 1)) = l₁ from Fin.ext rfl, hl₁eq]
          simp [TSimplex.sign, ha']
        have hc1 : (c ((S.dropLast hne ha').vert lstar)).1 = S.π.getLast hne := congrArg Prod.fst hc_lstar
        have hc2 : (c ((S.dropLast hne ha').vert lstar)).2 = true := congrArg Prod.snd hc_lstar
        have hstep_none : ∀ p, step ⟨⟨S.dropLast hne ha', none⟩, p⟩ = (hextend (S.dropLast hne ha') hnone_val).choose :=
          fun _ => rfl
        have hspec' : (hextend (S.dropLast hne ha') hnone_val).choose =
            ⟨(S.dropLast hne ha').extend (c ((S.dropLast hne ha').vert lstar)).1 hlstar true hN,
              some ⟨(S.dropLast hne ha').π.length + 1, by simp [TSimplex.extend]⟩⟩ := by
          have aux : ∀ (b : Bool) (hb : b = true)
              (p : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))),
              p = ⟨(S.dropLast hne ha').extend (c ((S.dropLast hne ha').vert lstar)).1 hlstar b hN,
                some (if hb' : b then ⟨(S.dropLast hne ha').π.length + 1, by simp [TSimplex.extend, hb']⟩
                  else ⟨0, by simp [TSimplex.extend, hb']⟩)⟩ →
              p = ⟨(S.dropLast hne ha').extend (c ((S.dropLast hne ha').vert lstar)).1 hlstar true hN,
                some ⟨(S.dropLast hne ha').π.length + 1, by simp [TSimplex.extend]⟩⟩ := by
            intro b hb p hp; subst hb; simpa using hp
          exact aux _ hc2 _ hspec
        rw [hstep_none]; swap; exact hnone_val
        rw [hspec']
        have hS_eq : (S.dropLast hne ha').extend (c ((S.dropLast hne ha').vert lstar)).1 hlstar
            true hN = S := by
          apply TSimplex.ext
          · simp only [hc1]
            simp [TSimplex.extend, TSimplex.dropLast, List.dropLast_append_getLast hne]
          · simp [TSimplex.extend, TSimplex.dropLast]
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m k : ℕ} (ha : m < A.π.length + 1)
            (hb : k < B.π.length + 1) (hm : m = k),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨k, hb⟩⟩ := by
          intro A B h m k ha hb hm; subst h; subst hm; rfl
        have hfin : (⟨S, some ⟨l.1, l.2⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨S, some l⟩ := by
          congr 2
        refine (hsigma hS_eq (by simp [TSimplex.extend]) l.2 ?_).trans hfin
        rw [hll]; simp only [TSimplex.dropLast, List.length_dropLast]
        have := List.length_pos_of_ne_nil hne; omega
      · -- antipodal -> antipodal
        dsimp only [step]
        have hne' : S.antipodal.π ≠ [] := by simp [TSimplex.antipodal, hne]
        have hl0' : ¬ (S.antipodal.π.length = 0) := by simp [TSimplex.antipodal, hne]
        have hb_anti : S.antipodal.a (S.antipodal.π.head hne') = (N : ℤ) - 1 := by
          have hhd : S.antipodal.π.head hne' = S.π.getLast hne := by
            simp [TSimplex.antipodal, List.head_reverse]
          rw [hhd]
          simp only [TSimplex.antipodal, List.getLast_mem hne, ↓reduceIte, hb']
          ring
        have ha_anti : S.antipodal.a (S.antipodal.π.head hne') ≠ -1 := by
          have : (0 : ℤ) < N := Int.natCast_pos.mpr hN
          rw [hb_anti]; omega
        simp only [hne', ↓reduceDIte]
        rw [dite_eq_right ha_anti, dite_eq_left hb_anti]
        have haa := S.antipodal_antipodal
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m : ℕ} (ha : m < A.π.length + 1) (hb : m < B.π.length + 1),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨m, hb⟩⟩ := by
          intro A B h m ha hb; subst h; rfl
        rw [show (⟨S.antipodal.π.length, by simp [TSimplex.antipodal]⟩ : Fin (S.antipodal.antipodal.π.length + 1)) =
            ⟨l.1, by rw [haa]; exact l.2⟩ from Fin.ext (by simp [TSimplex.antipodal]; exact hll.symm)]
        have hfin : (⟨S, some ⟨l.1, l.2⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨S, some l⟩ := by
          congr 2
        exact (hsigma haa _ l.2).trans hfin
      · -- rotLastToHead -> rotHeadToLast
        dsimp only [step]
        have hgt : -(N : ℤ) < S.a (S.π.getLast hne) := by
          have := S.ha_bounds _ (List.getLast_mem hne); omega
        have hne' : (S.rotLastToHead hne hgt).π ≠ [] := by simp [TSimplex.rotLastToHead]
        have hhd : (S.rotLastToHead hne hgt).π.head hne' = S.π.getLast hne := by
          simp [TSimplex.rotLastToHead]
        have ha_rot : (S.rotLastToHead hne hgt).a ((S.rotLastToHead hne hgt).π.head hne') ≠ -1 := by
          rw [hhd]; simp [TSimplex.rotLastToHead, Function.update_self]; intro h; apply ha'; omega
        have hb_rot : (S.rotLastToHead hne hgt).a ((S.rotLastToHead hne hgt).π.head hne') ≠ (N : ℤ) - 1 := by
          rw [hhd]; simp [TSimplex.rotLastToHead, Function.update_self]
          have := S.ha_bounds _ (List.getLast_mem hne); omega
        simp only [hne', ↓reduceDIte, ha_rot, hb_rot]
        have hrr := S.rotLastToHead_rotHeadToLast hne hgt
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m : ℕ} (ha : m < A.π.length + 1) (hb : m < B.π.length + 1),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨m, hb⟩⟩ := by
          intro A B h m ha hb; subst h; rfl
        rw [show (⟨(S.rotLastToHead hne hgt).π.length, by
          simp [TSimplex.rotHeadToLast, TSimplex.rotLastToHead]⟩ :
            Fin (((S.rotLastToHead hne hgt).rotHeadToLast _ _).π.length + 1)) =
            ⟨l.1, by rw [hrr]; exact l.2⟩ from Fin.ext (by simp [TSimplex.rotLastToHead]; omega)]
        have hfin : (⟨S, some ⟨l.1, l.2⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨S, some l⟩ := by
          congr 2
        exact (hsigma hrr _ l.2).trans hfin
      · -- swapAdj -> swapAdj
        dsimp only [step]
        have hj : (l.1 - 1) + 1 < S.π.length := by omega
        have hne' : (S.swapAdj (l.1 - 1) hj).π ≠ [] := by
          intro h; have := congrArg List.length h; rw [TSimplex.swapAdj_length] at this; exact hne (List.eq_nil_of_length_eq_zero this)
        have hll' : ¬ (l.1 = (S.swapAdj (l.1 - 1) hj).π.length) := by
          rw [TSimplex.swapAdj_length]; exact hll
        simp only [hne', ↓reduceDIte, hl0, hll']
        have hss := S.swapAdj_swapAdj (l.1 - 1) hj
        have hsigma : ∀ {A B : TSimplex n N} (h : A = B) {m : ℕ} (ha : m < A.π.length + 1) (hb : m < B.π.length + 1),
            (⟨A, some ⟨m, ha⟩⟩ : Σ T : TSimplex n N, Option (Fin (T.π.length + 1))) = ⟨B, some ⟨m, hb⟩⟩ := by
          intro A B h m ha hb; subst h; rfl
        exact hsigma hss _ l.2
  have hτ_fix : ∀ x : V, τ x = x ↔ x = x₀ := by
    intro x
    constructor
    · intro hfix
      rcases x with ⟨⟨S, opt⟩, hx⟩
      rcases opt with _ | l
      · exfalso
        have := congrArg (fun p : V => p.1.2.isNone) hfix
        dsimp only [τ, step] at this
        obtain ⟨_, _, _, hspec⟩ := (hextend S hx).choose_spec
        rw [hspec] at this
        simp at this
      · by_cases hne : S.π = []
        · apply Subtype.ext
          have hS : S = S₀ := TSimplex.ext hne (funext fun i => by
            simp [S₀, S.ha_zero i (by rw [hne]; exact List.not_mem_nil)])
          have hl : l = 0 := Fin.ext (by have := l.2; simp [hne] at this; omega)
          subst hS; subst hl; rfl
        · exfalso
          have h1 := congrArg (fun p : V => p.1) hfix
          dsimp only [τ, step] at h1
          simp only [hne, ↓reduceDIte] at h1
          split_ifs at h1 with hl0 ha hb hll ha' hb'
          · exact Bool.noConfusion (congrArg (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) => p.2.isNone) h1)
          · have h2 := congrArg (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) => p.2.map Fin.val) h1
            simp only [Option.map_some] at h2
            have := Option.some.inj h2
            have := List.length_pos_of_ne_nil hne
            omega
          · have h2 := congrArg (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) => p.2.map Fin.val) h1
            simp only [Option.map_some] at h2
            have := Option.some.inj h2
            have := List.length_pos_of_ne_nil hne
            omega
          · exact Bool.noConfusion (congrArg (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) => p.2.isNone) h1)
          · have h2 := congrArg (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) => p.2.map Fin.val) h1
            simp only [Option.map_some] at h2
            have := Option.some.inj h2
            omega
          · have h2 := congrArg (fun p : Σ S : TSimplex n N, Option (Fin (S.π.length + 1)) => p.2.map Fin.val) h1
            simp only [Option.map_some] at h2
            have := Option.some.inj h2
            omega
          · have hj : (l.1 - 1) + 1 < S.π.length := by omega
            have hS : S.swapAdj (l.1 - 1) hj = S := by
              have := congrArg Sigma.fst h1; exact this
            have hπ := congrArg (fun T : TSimplex n N => T.π[l.1 - 1]?) hS
            have hlen_t : (S.π.take (l.1 - 1)).length = l.1 - 1 := List.length_take_of_le (by omega)
            have hlt1 : l.1 - 1 < (S.swapAdj (l.1 - 1) hj).π.length := by
              rw [TSimplex.swapAdj_length]; omega
            have hlt2 : l.1 - 1 < S.π.length := by omega
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hπ
            have hg : (S.swapAdj (l.1 - 1) hj).π[l.1 - 1] = S.π[l.1 - 1 + 1] := by
              dsimp only [TSimplex.swapAdj]
              simp only [List.append_assoc]
              rw [List.getElem_append_right hlen_t.le]
              simp [hlen_t]
            rw [hg] at hπ
            have heq_elem := Option.some.inj hπ
            have : l.1 - 1 + 1 = l.1 - 1 := S.nodup.getElem_inj_iff.mp heq_elem
            omega
    · rintro rfl
      apply Subtype.ext
      dsimp only [τ, step, x₀, S₀]
      simp
  have hV_odd := card_odd_of_unique_fixed_point τ hτ x₀ hτ_fix
  omega

end Tucker

section BorsukUlamL1

private noncomputable def argmaxFin {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : Fin n :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => |v i| = M)
  have hS : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |v i|)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  S.min' hS

private lemma argmaxFin_neg {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    argmaxFin hn (-v) = argmaxFin hn v := by
  simp only [argmaxFin, Pi.neg_apply, abs_neg]

private lemma argmaxFin_abs_le {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ |v (argmaxFin hn v)| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j => |v j|)
  let S : Finset (Fin n) := Finset.univ.filter (fun j => |v j| = M)
  have hS : S.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |v j|)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
  have heq : |v (argmaxFin hn v)| = M := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)

/-- **Borsuk-Ulam theorem on the `ℓ¹` sphere** `S^n_{ℓ¹} = {y : Fin (n+1) → ℝ | ∑ i, |y i| = 1}`:
every continuous odd map `Φ : S^n_{ℓ¹} → ℝ^n` has a zero. -/
theorem borsuk_ulam_l1 (n : ℕ) (Φ : (Fin (n + 1) → ℝ) → (Fin n → ℝ))
    (hcont : ContinuousOn Φ { y | ∑ i, |y i| = 1 })
    (hodd : ∀ y, ∑ i, |y i| = 1 → Φ (-y) = -Φ y) :
    ∃ y, ∑ i, |y i| = 1 ∧ Φ y = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 1, by simp, ?_⟩
    funext i; exact i.elim0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let linf : (Fin n → ℝ) → ℝ := fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => |z i|)
  have hlinf_cont : Continuous linf :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
      continuous_abs.comp (continuous_apply i)
  have hlinf_nonneg : ∀ z, 0 ≤ linf z := fun z =>
    le_trans (abs_nonneg (z ⟨0, hn⟩)) (Finset.le_sup' (fun i => |z i|) (Finset.mem_univ _))
  have hlinf_le_sum : ∀ z, linf z ≤ ∑ i, |z i| := fun z =>
    Finset.sup'_le _ _ fun i _ =>
      Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
  have hlinf_le_one : ∀ z, (∀ i, -1 ≤ z i ∧ z i ≤ 1) → linf z ≤ 1 := fun z hz =>
    Finset.sup'_le _ _ fun i _ => abs_le.mpr (hz i)
  have hlinf_neg : ∀ z, linf (-z) = linf z := fun z => by
    simp only [linf, Pi.neg_apply, abs_neg]
  let r : (Fin n → ℝ) → ℝ := fun z => ∑ i, |z i| + (1 - linf z)
  have hr_cont : Continuous r := by
    have hsum_cont : Continuous (fun z : Fin n → ℝ => ∑ i, |z i|) := by
      classical
      have : ∀ s : Finset (Fin n), Continuous (fun z : Fin n → ℝ => ∑ i ∈ s, |z i|) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (continuous_abs.comp (continuous_apply a)).add ih
      exact this Finset.univ
    exact hsum_cont.add (continuous_const.sub hlinf_cont)
  have hr_ge_one : ∀ z, 1 ≤ r z := fun z => by
    have := hlinf_le_sum z
    dsimp only [r]; linarith
  let fold : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun z =>
    (1 / r z) • Fin.snoc z (1 - linf z)
  have hfold_cont : Continuous fold := by
    refine (continuous_const.div hr_cont (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (hr_ge_one z)))).smul ?_
    refine continuous_pi fun k => Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last]; exact continuous_const.sub hlinf_cont
    · simp only [Fin.snoc_castSucc]; exact continuous_apply i
  have hfold_sphere : ∀ z, (∀ i, -1 ≤ z i ∧ z i ≤ 1) → ∑ k, |fold z k| = 1 := by
    intro z hz
    have hr_pos : 0 < r z := lt_of_lt_of_le zero_lt_one (hr_ge_one z)
    have h1_linf : 0 ≤ 1 - linf z := sub_nonneg.mpr (hlinf_le_one z hz)
    simp only [fold, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr hr_pos)]
    rw [← Finset.mul_sum, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, abs_of_nonneg h1_linf]
    have : ∑ i : Fin n, |z i| + (1 - linf z) = r z := rfl
    rw [this, one_div_mul_cancel hr_pos.ne']
  have hfold_odd : ∀ z, (∀ i, -1 ≤ z i ∧ z i ≤ 1) → (∃ i, |z i| = 1) →
      fold (-z) = -fold z := by
    intro z hz ⟨i₀, hi₀⟩
    have hlinf_eq : linf z = 1 :=
      le_antisymm (hlinf_le_one z hz) (hi₀ ▸ Finset.le_sup' (fun i => |z i|) (Finset.mem_univ i₀))
    have hlinf_neg_eq : linf (-z) = 1 := by rw [hlinf_neg, hlinf_eq]
    have hr_eq : r (-z) = r z := by
      simp only [r, Pi.neg_apply, abs_neg, hlinf_neg]
    ext k
    simp only [fold, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hr_eq, hlinf_eq, hlinf_neg_eq,
      sub_self]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, mul_neg]
  let B : Set (Fin n → ℝ) := { z | ∀ i, -1 ≤ z i ∧ z i ≤ 1 }
  have hB_compact : IsCompact B := by
    have hB_eq : B = Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
      ext z; simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    rw [hB_eq]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  let g : (Fin n → ℝ) → (Fin n → ℝ) := Φ ∘ fold
  have hg_cont : ContinuousOn g B :=
    hcont.comp hfold_cont.continuousOn (fun z hz => hfold_sphere z hz)
  by_contra hno_zero
  push Not at hno_zero
  have hg_ne_zero : ∀ z ∈ B, g z ≠ 0 := fun z hz => hno_zero (fold z) (hfold_sphere z hz)
  have hstep_seq : ∀ m : ℕ, ∃ u v : Fin n → ℤ,
      (∀ i, -((m + 1 : ℕ) : ℤ) ≤ u i ∧ u i ≤ ((m + 1 : ℕ) : ℤ)) ∧
      (∀ i, -((m + 1 : ℕ) : ℤ) ≤ v i ∧ v i ≤ ((m + 1 : ℕ) : ℤ)) ∧
      (∀ i, |u i - v i| ≤ 1) ∧
      argmaxFin hn (g (fun i => (u i : ℝ) / ((m + 1 : ℕ) : ℝ))) =
        argmaxFin hn (g (fun i => (v i : ℝ) / ((m + 1 : ℕ) : ℝ))) ∧
      decide (0 < g (fun i => (u i : ℝ) / ((m + 1 : ℕ) : ℝ))
          (argmaxFin hn (g (fun i => (u i : ℝ) / ((m + 1 : ℕ) : ℝ))))) ≠
        decide (0 < g (fun i => (v i : ℝ) / ((m + 1 : ℕ) : ℝ))
          (argmaxFin hn (g (fun i => (v i : ℝ) / ((m + 1 : ℕ) : ℝ))))) := by
    intro m
    let N : ℕ := m + 1
    have hN_pos : 0 < N := Nat.succ_pos m
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let zOf : (Fin n → ℤ) → (Fin n → ℝ) := fun u i => (u i : ℝ) / (N : ℝ)
    let c : (Fin n → ℤ) → Fin n × Bool := fun u =>
      let i₀ := argmaxFin hn (g (zOf u))
      (i₀, decide (0 < g (zOf u) i₀))
    have hz_mem : ∀ u, (∀ i, -(N : ℤ) ≤ u i ∧ u i ≤ (N : ℤ)) → zOf u ∈ B := by
      intro u hu i
      have h1 : -(N : ℝ) ≤ (u i : ℝ) := by exact_mod_cast (hu i).1
      have h2 : (u i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hu i).2
      constructor
      · rw [le_div_iff₀ hN_real]; linarith
      · rw [div_le_iff₀ hN_real]; linarith
    have hc_odd : ∀ u, (∀ i, -(N : ℤ) ≤ u i ∧ u i ≤ (N : ℤ)) →
        (∃ i, |u i| = (N : ℤ)) → c (fun i => -u i) = ((c u).1, !(c u).2) := by
      intro u hu ⟨i₀, hi₀⟩
      have hzu : zOf (fun i => -u i) = -zOf u := by
        ext i; simp [zOf, neg_div]
      have hz_bd : ∃ i, |zOf u i| = 1 := by
        refine ⟨i₀, ?_⟩
        simp only [zOf, abs_div, abs_of_pos hN_real]
        have habs : |(u i₀ : ℝ)| = (N : ℝ) := by exact_mod_cast hi₀
        rw [habs, div_self hN_real.ne']
      have hg_odd : g (zOf (fun i => -u i)) = -g (zOf u) := by
        rw [hzu]
        dsimp only [g, Function.comp_apply]
        rw [hfold_odd (zOf u) (hz_mem u hu) hz_bd, hodd _ (hfold_sphere (zOf u) (hz_mem u hu))]
      have hg_ne : g (zOf u) ≠ 0 := hg_ne_zero (zOf u) (hz_mem u hu)
      have hcoord_ne : g (zOf u) (argmaxFin hn (g (zOf u))) ≠ 0 := by
        intro h0
        apply hg_ne
        ext i
        have := argmaxFin_abs_le hn (g (zOf u)) i
        rw [h0, abs_zero] at this
        exact abs_nonpos_iff.mp this
      have hi_eq : argmaxFin hn (g (zOf (fun i => -u i))) = argmaxFin hn (g (zOf u)) := by
        rw [hg_odd, argmaxFin_neg]
      apply Prod.ext
      · exact hi_eq
      · simp only [c, hg_odd, argmaxFin_neg, Pi.neg_apply]
        by_cases hpos : 0 < g (zOf u) (argmaxFin hn (g (zOf u)))
        · have hneg : ¬ (0 < -g (zOf u) (argmaxFin hn (g (zOf u)))) := by linarith
          rw [decide_eq_false hneg, decide_eq_true hpos]; rfl
        · have hpos' : 0 < -g (zOf u) (argmaxFin hn (g (zOf u))) :=
            lt_of_le_of_ne (neg_nonneg.mpr (le_of_not_gt hpos)) (neg_ne_zero.mpr hcoord_ne).symm
          rw [decide_eq_true hpos', decide_eq_false hpos]; rfl
    exact tucker_lemma hN_pos c hc_odd
  choose u_seq v_seq hu_seq hv_seq hadj_seq hc1_seq hc2_seq using hstep_seq
  let x_seq : ℕ → Fin n → ℝ := fun m i => (u_seq m i : ℝ) / ((m + 1 : ℕ) : ℝ)
  let y_seq : ℕ → Fin n → ℝ := fun m i => (v_seq m i : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hx_mem : ∀ m, x_seq m ∈ B := fun m i => by
    have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h1 : -((m + 1 : ℕ) : ℝ) ≤ (u_seq m i : ℝ) := by exact_mod_cast (hu_seq m i).1
    have h2 : (u_seq m i : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (hu_seq m i).2
    constructor
    · rw [le_div_iff₀ hN]; linarith
    · rw [div_le_iff₀ hN]; linarith
  have hy_mem : ∀ m, y_seq m ∈ B := fun m i => by
    have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h1 : -((m + 1 : ℕ) : ℝ) ≤ (v_seq m i : ℝ) := by exact_mod_cast (hv_seq m i).1
    have h2 : (v_seq m i : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (hv_seq m i).2
    constructor
    · rw [le_div_iff₀ hN]; linarith
    · rw [div_le_iff₀ hN]; linarith
  obtain ⟨x_star, hx_star_mem, φ, hφ_mono, hx_tendsto⟩ := hB_compact.tendsto_subseq hx_mem
  have hxy_diff : ∀ m i, |x_seq m i - y_seq m i| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m i
    have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hadj : |(u_seq m i : ℝ) - (v_seq m i : ℝ)| ≤ 1 := by exact_mod_cast hadj_seq m i
    calc |x_seq m i - y_seq m i|
        = |((u_seq m i : ℝ) - (v_seq m i : ℝ)) / ((m + 1 : ℕ) : ℝ)| := by
          simp only [x_seq, y_seq, div_sub_div_same]
      _ = |(u_seq m i : ℝ) - (v_seq m i : ℝ)| / ((m + 1 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_pos hN]
      _ ≤ 1 / ((m + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hadj hN.le
  have hy_tendsto : Filter.Tendsto (y_seq ∘ φ) Filter.atTop (nhds x_star) := by
    rw [tendsto_pi_nhds] at hx_tendsto ⊢
    intro i
    have hdiff_tendsto : Filter.Tendsto (fun k => y_seq (φ k) i - x_seq (φ k) i) Filter.atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun k => 1 / (((φ k : ℕ) : ℝ) + 1))
        (fun k => norm_nonneg _) (fun k => ?_) ?_
      · rw [Real.norm_eq_abs, abs_sub_comm]; simpa [Nat.cast_add, Nat.cast_one] using hxy_diff (φ k) i
      · have : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact this.comp hφ_mono.tendsto_atTop
    have hsum := (hx_tendsto i).add hdiff_tendsto
    simpa using hsum
  have hgx_tendsto : Filter.Tendsto (g ∘ x_seq ∘ φ) Filter.atTop (nhds (g x_star)) :=
    (hg_cont x_star hx_star_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx_tendsto, Filter.Eventually.of_forall fun k => hx_mem (φ k)⟩)
  have hgy_tendsto : Filter.Tendsto (g ∘ y_seq ∘ φ) Filter.atTop (nhds (g x_star)) :=
    (hg_cont x_star hx_star_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy_tendsto, Filter.Eventually.of_forall fun k => hy_mem (φ k)⟩)
  have hnorm_diff : Filter.Tendsto (fun k => ‖g (x_seq (φ k)) - g (y_seq (φ k))‖) Filter.atTop (nhds 0) := by
    simpa using (hgx_tendsto.sub hgy_tendsto).norm
  have hbound : ∀ k i, |g (x_seq (φ k)) i| ≤ ‖g (x_seq (φ k)) - g (y_seq (φ k))‖ := by
    intro k i
    let m := φ k
    let i_k := argmaxFin hn (g (x_seq m))
    have hi_le : |g (x_seq m) i| ≤ |g (x_seq m) i_k| := argmaxFin_abs_le hn (g (x_seq m)) i
    have hic : i_k = argmaxFin hn (g (y_seq m)) := hc1_seq m
    have hopp : decide (0 < g (x_seq m) i_k) ≠ decide (0 < g (y_seq m) i_k) := by
      have := hc2_seq m
      simpa only [← hic, x_seq, y_seq] using this
    have hprod_le : |g (x_seq m) i_k| ≤ |g (x_seq m) i_k - g (y_seq m) i_k| := by
      by_cases hxpos : 0 < g (x_seq m) i_k
      · have hy_nonpos : g (y_seq m) i_k ≤ 0 := by
          by_contra hypos
          push Not at hypos
          simp [hxpos, hypos] at hopp
        rw [abs_of_pos hxpos, abs_of_nonneg (by linarith)]
        linarith
      · push Not at hxpos
        have hy_pos : 0 < g (y_seq m) i_k := by
          by_contra hy_nonpos
          push Not at hy_nonpos
          have h1 : ¬ (0 < g (x_seq m) i_k) := by linarith
          have h2 : ¬ (0 < g (y_seq m) i_k) := by linarith
          simp [h1, h2] at hopp
        rw [abs_of_nonpos hxpos, abs_of_nonpos (by linarith)]
        linarith
    have hle_norm : |g (x_seq m) i_k - g (y_seq m) i_k| ≤ ‖g (x_seq m) - g (y_seq m)‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (g (x_seq m) - g (y_seq m)) i_k
    exact hi_le.trans (hprod_le.trans hle_norm)
  have hgx_zero : g x_star = 0 := by
    ext i
    have hlim_abs : Filter.Tendsto (fun k => |g (x_seq (φ k)) i|) Filter.atTop (nhds |g x_star i|) :=
      ((continuous_apply i).continuousAt.tendsto.comp hgx_tendsto).abs
    have hle0 : |g x_star i| ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim_abs hnorm_diff (fun k => hbound k i)
    exact abs_nonpos_iff.mp hle0
  exact hg_ne_zero x_star hx_star_mem hgx_zero

end BorsukUlamL1

end

end TuckerBorsukUlam

namespace HobbyRice

noncomputable section

private def cuts (n : ℕ) (y : Fin (n + 1) → ℝ) (k : Fin (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1), if (j : ℕ) < (k : ℕ) then |y j| else 0

private lemma cuts_zero (n : ℕ) (y : Fin (n + 1) → ℝ) : cuts n y 0 = 0 := by
  simp [cuts]

private lemma cuts_last (n : ℕ) (y : Fin (n + 1) → ℝ) (hy : ∑ j, |y j| = 1) :
    cuts n y (Fin.last (n + 1)) = 1 := by
  simp only [cuts, Fin.val_last]
  rw [← hy]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

private lemma cuts_monotone (n : ℕ) (y : Fin (n + 1) → ℝ) : Monotone (cuts n y) := by
  intro k₁ k₂ hk
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hk) h2
  · exact abs_nonneg _
  · exact le_rfl

private lemma cuts_mem_Icc (n : ℕ) (y : Fin (n + 1) → ℝ) (hy : ∑ j, |y j| = 1)
    (k : Fin (n + 2)) : cuts n y k ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← cuts_zero n y]
    exact cuts_monotone n y (Fin.zero_le k)
  · rw [← cuts_last n y hy]
    exact cuts_monotone n y (Fin.le_last k)

private lemma cuts_neg (n : ℕ) (y : Fin (n + 1) → ℝ) : cuts n (-y) = cuts n y := by
  ext k; simp [cuts]

private lemma cuts_succ_sub_castSucc (n : ℕ) (y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    cuts n y k.succ - cuts n y k.castSucc = |y k| := by
  simp only [cuts, Fin.val_succ, Fin.val_castSucc, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hj : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
    by_cases hlt : (j : ℕ) < (k : ℕ)
    · have hlt' : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hgt' : ¬ ((j : ℕ) < (k : ℕ) + 1) := by omega
      simp [hlt, hgt']
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma continuous_cuts (n : ℕ) (k : Fin (n + 2)) : Continuous (fun y => cuts n y k) := by
  classical
  have : ∀ s : Finset (Fin (n + 1)),
      Continuous (fun y : Fin (n + 1) → ℝ => ∑ j ∈ s, if (j : ℕ) < (k : ℕ) then |y j| else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_cont : Continuous (fun y : Fin (n + 1) → ℝ => if (a : ℕ) < (k : ℕ) then |y a| else 0) := by
        by_cases h : (a : ℕ) < (k : ℕ)
        · simp only [h, ↓reduceIte]
          exact continuous_abs.comp (continuous_apply a)
        · simp only [h, ↓reduceIte]
          exact continuous_const
      exact ha_cont.add ih
  exact this Finset.univ

/-- **Hobby-Rice theorem** (`Q5874979`):
for `n` interval-integrable functions `f : Fin n → ℝ → ℝ` on `[0, 1]`, there exist
a partition `0 = t 0 ≤ t 1 ≤ ... ≤ t (n + 1) = 1` and signs `ε : Fin (n + 1) → ℝ` with
`ε k ∈ {-1, 1}` such that `∀ i, ∑ k, ε k * ∫ x in (t k.castSucc)..(t k.succ), f i x = 0`. -/
theorem hobby_rice (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    ∃ (t : Fin (n + 2) → ℝ) (ε : Fin (n + 1) → ℝ),
      t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧ Monotone t ∧
      (∀ k, ε k ∈ ({-1, 1} : Set ℝ)) ∧
      ∀ i, ∑ k : Fin (n + 1), ε k * ∫ x in (t k.castSucc)..(t k.succ), f i x = 0 := by
  let S_l1 : Set (Fin (n + 1) → ℝ) := { y | ∑ j, |y j| = 1 }
  let sgn : ℝ → ℝ := fun r => if r < 0 then -1 else 1
  let Φ : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun y i =>
    ∑ k : Fin (n + 1), sgn (y k) * ∫ x in (cuts n y k.castSucc)..(cuts n y k.succ), f i x
  have hcont : ContinuousOn Φ S_l1 := by
    rw [continuousOn_pi]
    intro i
    let F : ℝ → ℝ := fun x => ∫ a in (0 : ℝ)..x, f i a
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' (hf i)
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
      simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using h
    have hΦ_eq : ∀ y ∈ S_l1, Φ y i =
        ∑ k : Fin (n + 1), sgn (y k) * (F (cuts n y k.succ) - F (cuts n y k.castSucc)) := by
      intro y hy
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have h1 : IntervalIntegrable (f i) MeasureTheory.volume 0 (cuts n y k.castSucc) :=
        (hf i).mono_set (Set.uIcc_subset_uIcc_left (by
          simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using cuts_mem_Icc n y hy k.castSucc))
      have h2 : IntervalIntegrable (f i) MeasureTheory.volume 0 (cuts n y k.succ) :=
        (hf i).mono_set (Set.uIcc_subset_uIcc_left (by
          simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using cuts_mem_Icc n y hy k.succ))
      exact (intervalIntegral.integral_interval_sub_left h2 h1).symm
    refine ContinuousOn.congr ?_ hΦ_eq
    classical
    have hterm_cont : ∀ k : Fin (n + 1), ContinuousOn
        (fun y => sgn (y k) * (F (cuts n y k.succ) - F (cuts n y k.castSucc))) S_l1 := by
      intro k y₀ hy₀
      have hdiff_cont : ContinuousWithinAt
          (fun y => F (cuts n y k.succ) - F (cuts n y k.castSucc)) S_l1 y₀ := by
        have h1 : ContinuousWithinAt (fun y => F (cuts n y k.succ)) S_l1 y₀ :=
          ContinuousWithinAt.comp (f := fun y => cuts n y k.succ)
            (hF_cont (cuts n y₀ k.succ) (cuts_mem_Icc n y₀ hy₀ k.succ))
            ((continuous_cuts n k.succ).continuousWithinAt (s := S_l1) (x := y₀))
            (fun y (hy : y ∈ S_l1) => cuts_mem_Icc n y hy k.succ)
        have h2 : ContinuousWithinAt (fun y => F (cuts n y k.castSucc)) S_l1 y₀ :=
          ContinuousWithinAt.comp (f := fun y => cuts n y k.castSucc)
            (hF_cont (cuts n y₀ k.castSucc) (cuts_mem_Icc n y₀ hy₀ k.castSucc))
            ((continuous_cuts n k.castSucc).continuousWithinAt (s := S_l1) (x := y₀))
            (fun y (hy : y ∈ S_l1) => cuts_mem_Icc n y hy k.castSucc)
        exact h1.sub h2
      by_cases hy₀k : y₀ k = 0
      · have hcut_eq : cuts n y₀ k.succ = cuts n y₀ k.castSucc := by
          have := cuts_succ_sub_castSucc n y₀ k
          rw [hy₀k, abs_zero, sub_eq_zero] at this
          exact this
        have hdiff0 : F (cuts n y₀ k.succ) - F (cuts n y₀ k.castSucc) = 0 := by
          rw [hcut_eq, sub_self]
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hdiff_lim := Metric.continuousWithinAt_iff.mp hdiff_cont ε hε
        rcases hdiff_lim with ⟨δ, hδ, hδ_bound⟩
        refine ⟨δ, hδ, fun {y} hy hdist => ?_⟩
        have hbound := hδ_bound hy hdist
        rw [hdiff0, Real.dist_eq, sub_zero] at hbound
        rw [hdiff0, mul_zero, Real.dist_eq, sub_zero, abs_mul]
        have hsgn_abs : |sgn (y k)| = 1 := by
          dsimp only [sgn]; split_ifs <;> simp
        rw [hsgn_abs, one_mul]
        exact hbound
      · have hsgn_cont : ContinuousWithinAt (fun y : Fin (n + 1) → ℝ => sgn (y k)) S_l1 y₀ := by
          rcases lt_or_gt_of_ne hy₀k with hlt | hgt
          · have hev : ∀ᶠ y in nhdsWithin y₀ S_l1, sgn (y k) = -1 := by
              have hopen : IsOpen { y : Fin (n + 1) → ℝ | y k < 0 } :=
                isOpen_lt (continuous_apply k) continuous_const
              have hmem : ∀ᶠ y in nhdsWithin y₀ S_l1, y k < 0 :=
                mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hlt)
              exact hmem.mono fun y hy => by
                simp [sgn, hy]
            rw [ContinuousWithinAt]
            have : sgn (y₀ k) = -1 := by simp [sgn, hlt]
            rw [this]
            exact tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm)
          · have hev : ∀ᶠ y in nhdsWithin y₀ S_l1, sgn (y k) = 1 := by
              have hopen : IsOpen { y : Fin (n + 1) → ℝ | 0 < y k } :=
                isOpen_lt continuous_const (continuous_apply k)
              have hmem : ∀ᶠ y in nhdsWithin y₀ S_l1, 0 < y k :=
                mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hgt)
              exact hmem.mono fun y hy => by
                have hnot : ¬ (y k < 0) := by linarith
                simp [sgn, hnot]
            rw [ContinuousWithinAt]
            have : sgn (y₀ k) = 1 := by
              have hnot : ¬ (y₀ k < 0) := by linarith
              simp [sgn, hnot]
            rw [this]
            exact tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm)
        exact hsgn_cont.mul hdiff_cont
    have hsum_cont : ∀ s : Finset (Fin (n + 1)), ContinuousOn
        (fun y => ∑ k ∈ s, sgn (y k) * (F (cuts n y k.succ) - F (cuts n y k.castSucc))) S_l1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm_cont a).add ih
    exact hsum_cont Finset.univ
  have hodd : ∀ y, ∑ j, |y j| = 1 → Φ (-y) = -Φ y := by
    intro y _
    ext i
    simp only [Φ, Pi.neg_apply, ← Finset.sum_neg_distrib]
    have hneg_cuts : cuts n (-y) = cuts n y := cuts_neg n y
    rw [hneg_cuts]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hyk : y k = 0
    · have hcut_eq : cuts n y k.succ = cuts n y k.castSucc := by
        have := cuts_succ_sub_castSucc n y k
        rw [hyk, abs_zero, sub_eq_zero] at this
        exact this
      rw [hcut_eq, intervalIntegral.integral_same, mul_zero, mul_zero, neg_zero]
    · have hsgn_neg : sgn (-y k) = -sgn (y k) := by
        dsimp only [sgn]
        rcases lt_or_gt_of_ne hyk with hlt | hgt
        · have h1 : ¬ (-y k < 0) := by linarith
          simp [hlt, h1]
        · have h1 : -y k < 0 := by linarith
          have h2 : ¬ (y k < 0) := by linarith
          simp [h1, h2]
      rw [hsgn_neg, neg_mul]
  obtain ⟨y, hy_sphere, hy_zero⟩ := TuckerBorsukUlam.borsuk_ulam_l1 n Φ hcont hodd
  refine ⟨cuts n y, fun k => sgn (y k), cuts_zero n y, cuts_last n y hy_sphere,
    cuts_monotone n y, fun k => ?_, fun i => ?_⟩
  · dsimp only [sgn]; split_ifs <;> simp
  · exact congrFun hy_zero i

/-- **Hobby-Rice theorem** for continuous functions on `[0, 1]`. -/
theorem hobby_rice_continuousOn (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Set.Icc 0 1)) :
    ∃ (t : Fin (n + 2) → ℝ) (ε : Fin (n + 1) → ℝ),
      t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧ Monotone t ∧
      (∀ k, ε k ∈ ({-1, 1} : Set ℝ)) ∧
      ∀ i, ∑ k : Fin (n + 1), ε k * ∫ x in (t k.castSucc)..(t k.succ), f i x = 0 :=
  hobby_rice n f (fun i => (hf i).intervalIntegrable_of_Icc zero_le_one)

end

end HobbyRice
