module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lambek–Moser theorem (complementary sequences and Beatty's theorem)

This file formalizes the **Lambek–Moser theorem** (`Q6481192`), characterizing all partitions of
`ℕ` (and of the positive integers `ℕ+`) into two complementary strictly increasing sequences via
generalized inverses of monotone functions, together with **Beatty's theorem** as a direct
corollary.

## Main definitions and results

* `LambekMoser.genInv`: generalized inverse `f*(n) = #{k : ℕ | f k ≤ n}` (0-indexed) of an
  unbounded monotone function `f : ℕ → ℕ`.
* `LambekMoser.lambek_moser_nat`: for any unbounded `Monotone` `f : ℕ → ℕ`, the sequences
  `F(n) = f(n) + n` and `G(n) = genInv f hf n + n` are strictly increasing, disjoint, and
  partition `ℕ`.
* `LambekMoser.lambek_moser_nat_converse`: conversely, every complementary pair of strictly
  increasing sequences `F, G : ℕ → ℕ` partitioning `ℕ` arises uniquely as `F(n) = f(n) + n` and
  `G(n) = genInv f hf n + n` for `f(n) = F(n) - n`.
* `LambekMoser.genInvPos`: classic 1-indexed generalized inverse `f*(n) = #{k ≥ 1 | f k < n}`
  for `n : ℕ+`.
* `LambekMoser.lambek_moser_pnat`: **Lambek–Moser theorem on `ℕ+`** — `F(n) = f(n) + n` and
  `G(n) = genInvPos f hf n + n` are strictly increasing, disjoint, and partition `ℕ+`.
* `LambekMoser.lambek_moser_pnat_converse`: converse characterization on `ℕ+`.
* `LambekMoser.beatty_theorem`: **Beatty's theorem** as a corollary of `lambek_moser_pnat`:
  for irrational `α, β > 1` with `1 / α + 1 / β = 1`, the sequences `n ↦ ⌊α * n⌋₊` and
  `n ↦ ⌊β * n⌋₊` (`n : ℕ+`) are strictly increasing, disjoint, and partition `ℕ+`.
-/

public section

namespace LambekMoser

section ZeroIndexed

/-- The 0-indexed generalized inverse of an unbounded monotone function `f : ℕ → ℕ`:
`genInv f hf n` is the least `k : ℕ` with `n < f k`, which equals `#{k : ℕ | f k ≤ n}`. -/
noncomputable def genInv (f : ℕ → ℕ) (hf_unbdd : ∀ m, ∃ k, m < f k) (n : ℕ) : ℕ :=
  open Classical in
  Nat.find (hf_unbdd n)

/-- Fundamental Galois-like equivalence for `genInv`: `f k ≤ n ↔ k < genInv f hf_unbdd n`. -/
theorem le_iff_lt_genInv {f : ℕ → ℕ} (hf : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k)
    (k n : ℕ) : f k ≤ n ↔ k < genInv f hf_unbdd n := by
  classical
  unfold genInv
  constructor
  · intro hle
    by_contra hnot
    have hfind : n < f (Nat.find (hf_unbdd n)) := Nat.find_spec (hf_unbdd n)
    have hmono : f (Nat.find (hf_unbdd n)) ≤ f k := hf (by omega)
    omega
  · intro hlt
    have hnot := Nat.find_min (hf_unbdd n) hlt
    omega

/-- Dual form: `n < f k ↔ genInv f hf_unbdd n ≤ k`. -/
theorem lt_iff_genInv_le {f : ℕ → ℕ} (hf : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k)
    (k n : ℕ) : n < f k ↔ genInv f hf_unbdd n ≤ k := by
  have h := le_iff_lt_genInv hf hf_unbdd k n
  omega

/-- `genInv f hf_unbdd n` equals the cardinality of `{k ∈ range (genInv f hf_unbdd n) | f k ≤ n}`
and in fact counts all `k : ℕ` with `f k ≤ n`. -/
theorem genInv_eq_card_le {f : ℕ → ℕ} (hf : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k)
    (n : ℕ) {M : ℕ} (hM : genInv f hf_unbdd n ≤ M) :
    ((Finset.range M).filter (fun k => f k ≤ n)).card = genInv f hf_unbdd n := by
  have hfilt : (Finset.range M).filter (fun k => f k ≤ n) = Finset.range (genInv f hf_unbdd n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, le_iff_lt_genInv hf hf_unbdd]
    omega
  rw [hfilt, Finset.card_range]

/-- `genInv` of a monotone unbounded function is monotone. -/
theorem monotone_genInv {f : ℕ → ℕ} (hf : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k) :
    Monotone (genInv f hf_unbdd) := by
  intro a b hab
  by_contra hlt
  have h1 : genInv f hf_unbdd b < genInv f hf_unbdd a := by omega
  have h2 : f (genInv f hf_unbdd b) ≤ a := (le_iff_lt_genInv hf hf_unbdd _ _).mpr h1
  have h3 : b < f (genInv f hf_unbdd b) := (lt_iff_genInv_le hf hf_unbdd _ _).mpr (le_refl _)
  omega

/-- `genInv` of a monotone unbounded function is unbounded. -/
theorem unbounded_genInv {f : ℕ → ℕ} (hf : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k) :
    ∀ m, ∃ n, m < genInv f hf_unbdd n := by
  intro m
  refine ⟨f m, ?_⟩
  exact (le_iff_lt_genInv hf hf_unbdd m (f m)).mp (le_refl _)

/-- **Lambek–Moser theorem (0-indexed `ℕ` form)**: for any unbounded monotone function
`f : ℕ → ℕ`, the sequences `F(k) = f(k) + k` and `G(n) = genInv f hf_unbdd n + n` are
strictly increasing, have disjoint ranges, and partition `ℕ`. -/
theorem lambek_moser_nat {f : ℕ → ℕ} (hf : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k) :
    let F : ℕ → ℕ := fun k => f k + k
    let G : ℕ → ℕ := fun n => genInv f hf_unbdd n + n
    StrictMono F ∧
    StrictMono G ∧
    Disjoint (Set.range F) (Set.range G) ∧
    Set.range F ∪ Set.range G = Set.univ := by
  intro F G
  have hF : StrictMono F := fun a b hab => by
    have := hf (le_of_lt hab); dsimp only [F]; omega
  have hG : StrictMono G := fun a b hab => by
    have := monotone_genInv hf hf_unbdd (le_of_lt hab); dsimp only [G]; omega
  refine ⟨hF, hG, ?_, ?_⟩
  · -- Disjointness
    rw [Set.disjoint_left]
    rintro m ⟨k, rfl⟩ ⟨n, hgn⟩
    dsimp only [F, G] at hgn
    by_cases hle : f k ≤ n
    · have := (le_iff_lt_genInv hf hf_unbdd k n).mp hle
      omega
    · have := (lt_iff_genInv_le hf hf_unbdd k n).mp (by omega)
      omega
  · -- Covering all of ℕ
    ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    have hex : ∃ k, m ≤ F k := ⟨m, by dsimp only [F]; omega⟩
    classical
    let k := Nat.find hex
    have hk_ge : m ≤ F k := Nat.find_spec hex
    by_cases heq : F k = m
    · exact Or.inl ⟨k, heq⟩
    · right
      have hk_gt : m < F k := by omega
      cases hk0 : k with
      | zero =>
        rw [hk0] at hk_gt
        refine ⟨m, ?_⟩
        have hlt : m < f 0 := by dsimp only [F] at hk_gt; omega
        have hinv0 : genInv f hf_unbdd m = 0 := by
          have := (lt_iff_genInv_le hf hf_unbdd 0 m).mp hlt
          omega
        dsimp only [G]
        omega
      | succ k' =>
        have hk'_lt : F k' < m := by
          have hnot := Nat.find_min hex (show k' < k by omega)
          omega
        have hkm : k' + 1 ≤ m := by dsimp only [F] at hk'_lt; omega
        refine ⟨m - (k' + 1), ?_⟩
        have hfk'_le : f k' ≤ m - (k' + 1) := by dsimp only [F] at hk'_lt; omega
        have hfk_gt : m - (k' + 1) < f (k' + 1) := by
          rw [hk0] at hk_gt; dsimp only [F] at hk_gt; omega
        have hinv_gt : k' < genInv f hf_unbdd (m - (k' + 1)) :=
          (le_iff_lt_genInv hf hf_unbdd k' _).mp hfk'_le
        have hinv_le : genInv f hf_unbdd (m - (k' + 1)) ≤ k' + 1 :=
          (lt_iff_genInv_le hf hf_unbdd (k' + 1) _).mp hfk_gt
        dsimp only [G]
        omega

/-- Uniqueness of strictly increasing enumerations of a subset of `ℕ`: two `StrictMono`
functions `ℕ → ℕ` with the same range are equal. -/
private theorem eq_of_strictMono_range_eq {G₁ G₂ : ℕ → ℕ}
    (h1 : StrictMono G₁) (h2 : StrictMono G₂) (hrange : Set.range G₁ = Set.range G₂) :
    G₁ = G₂ := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmem1 : G₁ n ∈ Set.range G₂ := hrange ▸ Set.mem_range_self n
    have hmem2 : G₂ n ∈ Set.range G₁ := hrange.symm ▸ Set.mem_range_self n
    rcases hmem1 with ⟨b, hb⟩
    rcases hmem2 with ⟨a, ha⟩
    have hbn : n ≤ b := by
      by_contra hlt
      have hlt' : b < n := by omega
      have := ih b hlt'
      have hne := ne_of_lt (h1 hlt')
      omega
    have han : n ≤ a := by
      by_contra hlt
      have hlt' : a < n := by omega
      have := ih a hlt'
      have hne := ne_of_lt (h2 hlt')
      omega
    have hle1 : G₂ n ≤ G₁ n := by
      rw [← hb]
      exact h2.monotone hbn
    have hle2 : G₁ n ≤ G₂ n := by
      rw [← ha]
      exact h1.monotone han
    omega

/-- **Converse of the Lambek–Moser theorem (0-indexed `ℕ` form)**: every pair of strictly
increasing sequences `F, G : ℕ → ℕ` whose ranges are disjoint and partition `ℕ` arises from
the unbounded monotone function `f(k) = F(k) - k` via `F(k) = f(k) + k` and
`G(n) = genInv f hf_unbdd n + n`. -/
theorem lambek_moser_nat_converse {F G : ℕ → ℕ}
    (hF : StrictMono F) (hG : StrictMono G)
    (hdisj : Disjoint (Set.range F) (Set.range G))
    (hcover : Set.range F ∪ Set.range G = Set.univ) :
    ∃ (f : ℕ → ℕ) (_ : Monotone f) (hf_unbdd : ∀ m, ∃ k, m < f k),
      (∀ k, F k = f k + k) ∧ (∀ n, G n = genInv f hf_unbdd n + n) := by
  have hF_ge : ∀ k, k ≤ F k := fun k => hF.id_le k
  let f : ℕ → ℕ := fun k => F k - k
  have hf_add : ∀ k, F k = f k + k := fun k => by
    dsimp only [f]; have := hF_ge k; omega
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    have hstep : ∀ d : ℕ, F a + d ≤ F (a + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have := hF (show a + d < a + (d + 1) by omega)
        omega
    have h := hstep (b - a)
    have hba : a + (b - a) = b := by omega
    rw [hba] at h
    omega
  have hf_unbdd : ∀ m, ∃ k, m < f k := by
    intro m
    -- Since G is strictly increasing, G(0) < G(1) < ... < G(m) are m + 1 elements not in range F.
    -- Let M = G(m) + 1; since F(M) ≥ M, every k ≥ M satisfies F(k) ≥ M > G(m).
    -- Actually, each G(j) (j ≤ m) is in the complement of range F, so among 0..G(m) at most
    -- G(m) - m elements lie in range F, which implies F(G(m) - m) > G(m), i.e., f(G(m) - m) > m!
    have hG_ge : ∀ n, n ≤ G n := fun n => hG.id_le n
    let k := G m + 1 - (m + 1)
    have hFk_gt : G m < F k := by
      by_contra hle
      have hFk_le : F k ≤ G m := by omega
      -- Both F '' range (k + 1) and G '' range (m + 1) are disjoint subsets of range (G m + 1)
      let SF : Finset ℕ := (Finset.range (k + 1)).image F
      let SG : Finset ℕ := (Finset.range (m + 1)).image G
      have hSF_card : SF.card = k + 1 := by
        rw [Finset.card_image_of_injective _ hF.injective, Finset.card_range]
      have hSG_card : SG.card = m + 1 := by
        rw [Finset.card_image_of_injective _ hG.injective, Finset.card_range]
      have hdisjFG : Disjoint SF SG := by
        rw [Finset.disjoint_left]
        intro x hxF hxG
        rcases Finset.mem_image.mp hxF with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hxG with ⟨b, _, hab⟩
        exact Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨b, hab⟩
      have hsub : SF ∪ SG ⊆ Finset.range (G m + 1) := by
        intro x hx
        rw [Finset.mem_range]
        rcases Finset.mem_union.mp hx with hxF | hxG
        · rcases Finset.mem_image.mp hxF with ⟨a, ha, rfl⟩
          rw [Finset.mem_range] at ha
          have : F a ≤ F k := hF.monotone (by omega)
          omega
        · rcases Finset.mem_image.mp hxG with ⟨b, hb, rfl⟩
          rw [Finset.mem_range] at hb
          have : G b ≤ G m := hG.monotone (by omega)
          omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisjFG, hSF_card, hSG_card, Finset.card_range] at hcard
      have := hG_ge m
      omega
    refine ⟨k, ?_⟩
    have := hG_ge m
    dsimp only [f, k] at hFk_gt ⊢
    omega
  obtain ⟨_, hG'_strict, hdisj', hcover'⟩ := lambek_moser_nat hf_mono hf_unbdd
  have hF_eq : (fun k => f k + k) = F := funext fun k => (hf_add k).symm
  rw [hF_eq] at hdisj' hcover'
  have hrange_eq : Set.range G = Set.range (fun n => genInv f hf_unbdd n + n) := by
    ext x
    have h1 : x ∈ Set.range F ∨ x ∈ Set.range G := by
      have : x ∈ Set.range F ∪ Set.range G := hcover ▸ Set.mem_univ x
      exact this
    have h2 : x ∈ Set.range F ∨ x ∈ Set.range (fun n => genInv f hf_unbdd n + n) := by
      have : x ∈ Set.range F ∪ Set.range (fun n => genInv f hf_unbdd n + n) :=
        hcover' ▸ Set.mem_univ x
      exact this
    constructor
    · intro hxG
      have hxF : x ∉ Set.range F := fun h => Set.disjoint_left.mp hdisj h hxG
      exact h2.resolve_left hxF
    · intro hxG'
      have hxF : x ∉ Set.range F := fun h => Set.disjoint_left.mp hdisj' h hxG'
      exact h1.resolve_left hxF
  have hG_eq : G = fun n => genInv f hf_unbdd n + n :=
    eq_of_strictMono_range_eq hG hG'_strict hrange_eq
  exact ⟨f, hf_mono, hf_unbdd, hf_add, fun n => congrFun hG_eq n⟩

end ZeroIndexed

section OneIndexed

/-- The classic 1-indexed generalized inverse of an unbounded monotone function `f : ℕ+ → ℕ`:
`genInvPos f hf_unbdd n` is `#{k : ℕ+ | f k < n}` (equivalently, the number of `k ≥ 1` with
`f k < n`). -/
noncomputable def genInvPos (f : ℕ+ → ℕ) (hf_unbdd : ∀ m : ℕ, ∃ k : ℕ+, m ≤ f k) (n : ℕ+) : ℕ :=
  genInv (fun k : ℕ => f ⟨k + 1, Nat.succ_pos k⟩)
    (fun m => by
      obtain ⟨⟨k, hk⟩, hkm⟩ := hf_unbdd (m + 1)
      exact ⟨k - 1, by
        have hsub : (⟨k - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨k, hk⟩ := by
          ext; dsimp; omega
        rw [hsub]; omega⟩)
    (n.1 - 1)

/-- Fundamental equivalence for `genInvPos`: `f k < n ↔ k.1 ≤ genInvPos f hf_unbdd n`. -/
theorem lt_iff_le_genInvPos {f : ℕ+ → ℕ} (hf : Monotone f)
    (hf_unbdd : ∀ m : ℕ, ∃ k : ℕ+, m ≤ f k) (k n : ℕ+) :
    f k < n.1 ↔ k.1 ≤ genInvPos f hf_unbdd n := by
  unfold genInvPos
  have hf0 : Monotone (fun j : ℕ => f ⟨j + 1, Nat.succ_pos j⟩) := fun a b hab =>
    hf (show (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) ≤ ⟨b + 1, Nat.succ_pos b⟩ by
      change a + 1 ≤ b + 1; omega)
  have h := le_iff_lt_genInv hf0
    (fun m => by
      obtain ⟨⟨j, hj⟩, hjm⟩ := hf_unbdd (m + 1)
      exact ⟨j - 1, by
        have hsub : (⟨j - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨j, hj⟩ := by ext; dsimp; omega
        rw [hsub]; omega⟩)
    (k.1 - 1) (n.1 - 1)
  have hk_eq : (⟨k.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := by
    ext; dsimp; have := k.2; omega
  rw [hk_eq] at h
  have hn := n.2
  have hk := k.2
  omega

/-- **Lambek–Moser theorem on `ℕ+` (classic 1-indexed form)**: for any unbounded monotone
function `f : ℕ+ → ℕ`, the sequences `F(k) = ⟨f k + k, _⟩` and `G(n) = ⟨genInvPos f hf n + n, _⟩`
are strictly increasing, have disjoint ranges, and partition `ℕ+`. -/
theorem lambek_moser_pnat {f : ℕ+ → ℕ} (hf : Monotone f)
    (hf_unbdd : ∀ m : ℕ, ∃ k : ℕ+, m ≤ f k) :
    let F : ℕ+ → ℕ+ := fun k => ⟨f k + k.1, by have := k.2; omega⟩
    let G : ℕ+ → ℕ+ := fun n => ⟨genInvPos f hf_unbdd n + n.1, by have := n.2; omega⟩
    StrictMono F ∧
    StrictMono G ∧
    Disjoint (Set.range F) (Set.range G) ∧
    Set.range F ∪ Set.range G = Set.univ := by
  intro F G
  let f0 : ℕ → ℕ := fun k => f ⟨k + 1, Nat.succ_pos k⟩
  have hf0 : Monotone f0 := fun a b hab =>
    hf (show (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) ≤ ⟨b + 1, Nat.succ_pos b⟩ by
      change a + 1 ≤ b + 1; omega)
  have hf0_unbdd : ∀ m, ∃ k, m < f0 k := fun m => by
    obtain ⟨⟨k, hk⟩, hkm⟩ := hf_unbdd (m + 1)
    exact ⟨k - 1, by
      dsimp only [f0]
      have hsub : (⟨k - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨k, hk⟩ := by ext; dsimp; omega
      rw [hsub]; omega⟩
  obtain ⟨hF0, hG0, hdisj0, hcover0⟩ := lambek_moser_nat hf0 hf0_unbdd
  have hF_rel : ∀ k : ℕ+, (F k).1 = (f0 (k.1 - 1) + (k.1 - 1)) + 1 := fun k => by
    dsimp only [F, f0]
    have hk : (⟨k.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := by ext; dsimp; have := k.2; omega
    rw [hk]; have := k.2; omega
  have hG_rel : ∀ n : ℕ+, (G n).1 = (genInv f0 hf0_unbdd (n.1 - 1) + (n.1 - 1)) + 1 := fun n => by
    dsimp only [G, genInvPos, f0]
    have := n.2; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    change (F a).1 < (F b).1
    rw [hF_rel a, hF_rel b]
    have hab' : a.1 - 1 < b.1 - 1 := by
      change a.1 < b.1 at hab; have := a.2; omega
    have := hF0 hab'
    dsimp only at this
    omega
  · intro a b hab
    change (G a).1 < (G b).1
    rw [hG_rel a, hG_rel b]
    have hab' : a.1 - 1 < b.1 - 1 := by
      change a.1 < b.1 at hab; have := a.2; omega
    have := hG0 hab'
    dsimp only at this
    omega
  · rw [Set.disjoint_left]
    rintro m ⟨k, rfl⟩ ⟨n, hgn⟩
    have hval : (G n).1 = (F k).1 := congrArg PNat.val hgn
    rw [hF_rel k, hG_rel n] at hval
    exact Set.disjoint_left.mp hdisj0 ⟨k.1 - 1, rfl⟩ ⟨n.1 - 1, by dsimp only; omega⟩
  · ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    have hm : m.1 - 1 ∈ Set.range (fun k => f0 k + k) ∪
        Set.range (fun n => genInv f0 hf0_unbdd n + n) := hcover0 ▸ Set.mem_univ _
    rcases hm with ⟨k, hk⟩ | ⟨n, hn⟩
    · left
      let k' : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      refine ⟨k', PNat.eq ?_⟩
      have hrel := hF_rel k'
      change (F k').1 = m.1
      rw [hrel]
      dsimp only [k', f0] at hk ⊢
      simp only [Nat.add_sub_cancel]
      have := m.2; omega
    · right
      let n' : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      refine ⟨n', PNat.eq ?_⟩
      have hrel := hG_rel n'
      change (G n').1 = m.1
      rw [hrel]
      dsimp only [n', f0] at hn ⊢
      simp only [Nat.add_sub_cancel]
      have := m.2; omega

/-- **Converse of the Lambek–Moser theorem on `ℕ+`**: every pair of strictly increasing sequences
`F, G : ℕ+ → ℕ+` whose ranges are disjoint and partition `ℕ+` arises from an unbounded monotone
function `f : ℕ+ → ℕ` via `F(k) = f(k) + k` and `G(n) = genInvPos f hf n + n`. -/
theorem lambek_moser_pnat_converse {F G : ℕ+ → ℕ+}
    (hF : StrictMono F) (hG : StrictMono G)
    (hdisj : Disjoint (Set.range F) (Set.range G))
    (hcover : Set.range F ∪ Set.range G = Set.univ) :
    ∃ (f : ℕ+ → ℕ) (_ : Monotone f) (hf_unbdd : ∀ m : ℕ, ∃ k : ℕ+, m ≤ f k),
      (∀ k : ℕ+, (F k).1 = f k + k.1) ∧
      (∀ n : ℕ+, (G n).1 = genInvPos f hf_unbdd n + n.1) := by
  let F0 : ℕ → ℕ := fun k => (F ⟨k + 1, Nat.succ_pos k⟩).1 - 1
  let G0 : ℕ → ℕ := fun n => (G ⟨n + 1, Nat.succ_pos n⟩).1 - 1
  have hF0 : StrictMono F0 := fun a b hab => by
    dsimp only [F0]
    have hlt : F ⟨a + 1, Nat.succ_pos a⟩ < F ⟨b + 1, Nat.succ_pos b⟩ :=
      hF (show (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) < ⟨b + 1, Nat.succ_pos b⟩ by
        change a + 1 < b + 1; omega)
    change (F ⟨a + 1, Nat.succ_pos a⟩).1 < (F ⟨b + 1, Nat.succ_pos b⟩).1 at hlt
    have := (F ⟨a + 1, Nat.succ_pos a⟩).2
    omega
  have hG0 : StrictMono G0 := fun a b hab => by
    dsimp only [G0]
    have hlt : G ⟨a + 1, Nat.succ_pos a⟩ < G ⟨b + 1, Nat.succ_pos b⟩ :=
      hG (show (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) < ⟨b + 1, Nat.succ_pos b⟩ by
        change a + 1 < b + 1; omega)
    change (G ⟨a + 1, Nat.succ_pos a⟩).1 < (G ⟨b + 1, Nat.succ_pos b⟩).1 at hlt
    have := (G ⟨a + 1, Nat.succ_pos a⟩).2
    omega
  have hdisj0 : Disjoint (Set.range F0) (Set.range G0) := by
    rw [Set.disjoint_left]
    rintro m ⟨a, rfl⟩ ⟨b, hb⟩
    dsimp only [F0, G0] at hb
    have hEq : G ⟨b + 1, Nat.succ_pos b⟩ = F ⟨a + 1, Nat.succ_pos a⟩ := by
      apply Subtype.ext
      have ha := (F ⟨a + 1, Nat.succ_pos a⟩).2
      have hb' := (G ⟨b + 1, Nat.succ_pos b⟩).2
      omega
    exact Set.disjoint_left.mp hdisj ⟨⟨a + 1, Nat.succ_pos a⟩, rfl⟩
      ⟨⟨b + 1, Nat.succ_pos b⟩, hEq⟩
  have hcover0 : Set.range F0 ∪ Set.range G0 = Set.univ := by
    ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    have hm : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ∈ Set.range F ∪ Set.range G :=
      hcover ▸ Set.mem_univ _
    rcases hm with ⟨k, hk⟩ | ⟨n, hn⟩
    · left
      refine ⟨k.1 - 1, ?_⟩
      dsimp only [F0]
      have hk_eq : (⟨k.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := by ext; dsimp; have := k.2; omega
      rw [hk_eq, hk]; simp
    · right
      refine ⟨n.1 - 1, ?_⟩
      dsimp only [G0]
      have hn_eq : (⟨n.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n := by ext; dsimp; have := n.2; omega
      rw [hn_eq, hn]; simp
  obtain ⟨f0, hf0_mono, hf0_unbdd, hF0_eq, hG0_eq⟩ :=
    lambek_moser_nat_converse hF0 hG0 hdisj0 hcover0
  let f : ℕ+ → ℕ := fun k => f0 (k.1 - 1)
  have hf_mono : Monotone f := fun a b hab => by
    dsimp only [f]
    exact hf0_mono (Nat.sub_le_sub_right hab 1)
  have hf_unbdd : ∀ m : ℕ, ∃ k : ℕ+, m ≤ f k := fun m => by
    obtain ⟨k, hk⟩ := hf0_unbdd m
    exact ⟨⟨k + 1, Nat.succ_pos k⟩, by dsimp only [f]; simp only [Nat.add_sub_cancel]; omega⟩
  refine ⟨f, hf_mono, hf_unbdd, ?_, ?_⟩
  · intro k
    have h := hF0_eq (k.1 - 1)
    dsimp only [F0] at h
    have hk_eq : (⟨k.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := by ext; dsimp; have := k.2; omega
    rw [hk_eq] at h
    have hk1 := k.2
    have hFk1 := (F k).2
    dsimp only [f]
    omega
  · intro n
    have h := hG0_eq (n.1 - 1)
    dsimp only [G0] at h
    have hn_eq : (⟨n.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n := by ext; dsimp; have := n.2; omega
    rw [hn_eq] at h
    have hinv_eq : genInvPos f hf_unbdd n = genInv f0 hf0_unbdd (n.1 - 1) := by
      unfold genInvPos
      have hfun : (fun k : ℕ => f ⟨k + 1, Nat.succ_pos k⟩) = f0 := by
        funext k; dsimp only [f]; simp
      congr 1
    rw [hinv_eq]
    have hn1 := n.2
    have hGn1 := (G n).2
    omega

end OneIndexed

section Beatty

/-- **Beatty's theorem** (derived as a corollary of the Lambek–Moser theorem):
if `α, β : ℝ` are irrational with `1 < α`, `1 < β`, and `1 / α + 1 / β = 1`, then the
Beatty sequences `n ↦ ⌊α * n⌋₊` and `n ↦ ⌊β * n⌋₊` on `ℕ+` are strictly increasing, disjoint,
and partition `ℕ+`. -/
theorem beatty_theorem {α β : ℝ} (hα_irr : Irrational α)
    (hα : 1 < α) (hβ : 1 < β) (hsum : 1 / α + 1 / β = 1) :
    let A : ℕ+ → ℕ+ := fun k => ⟨⌊α * k.1⌋₊, by
      have hk : (1 : ℝ) ≤ k.1 := by exact_mod_cast k.2
      exact Nat.floor_pos.mpr (by nlinarith)⟩
    let B : ℕ+ → ℕ+ := fun n => ⟨⌊β * n.1⌋₊, by
      have hn : (1 : ℝ) ≤ n.1 := by exact_mod_cast n.2
      exact Nat.floor_pos.mpr (by nlinarith)⟩
    StrictMono A ∧
    StrictMono B ∧
    Disjoint (Set.range A) (Set.range B) ∧
    Set.range A ∪ Set.range B = Set.univ := by
  intro A B
  have hα_sub_pos : 0 < α - 1 := by linarith
  have hβ_sub_pos : 0 < β - 1 := by linarith
  have hrecip : (α - 1) * (β - 1) = 1 := by
    have hα0 : α ≠ 0 := by linarith
    have hβ0 : β ≠ 0 := by linarith
    field_simp at hsum
    nlinarith
  let f : ℕ+ → ℕ := fun k => ⌊(α - 1) * k.1⌋₊
  have hf_mono : Monotone f := fun a b hab => by
    dsimp only [f]
    apply Nat.floor_mono
    have hab' : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab
    nlinarith
  have hf_unbdd : ∀ m : ℕ, ∃ k : ℕ+, m ≤ f k := fun m => by
    obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / (α - 1))
    refine ⟨⟨N + 1, Nat.succ_pos N⟩, ?_⟩
    dsimp only [f]
    rw [Nat.le_floor_iff (by positivity)]
    have h1 : (m : ℝ) < (α - 1) * N := (div_lt_iff₀ hα_sub_pos).mp hN |>.trans_eq (mul_comm _ _)
    have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    nlinarith
  -- Key identity: genInvPos f hf_unbdd n = ⌊(β - 1) * n⌋₊
  have hgenInv_eq : ∀ n : ℕ+, genInvPos f hf_unbdd n = ⌊(β - 1) * n.1⌋₊ := by
    intro n
    have hn_pos : (0 : ℝ) < n.1 := by exact_mod_cast n.2
    -- For every k : ℕ+, f k < n ↔ k ≤ ⌊(β - 1) * n⌋₊
    have hiff : ∀ k : ℕ+, f k < n.1 ↔ k.1 ≤ ⌊(β - 1) * n.1⌋₊ := fun k => by
      dsimp only [f]
      rw [Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]
      -- Show (α - 1) * k < n ↔ k ≤ (β - 1) * n (no equality since α is irrational!)
      have hne : (α - 1) * (k.1 : ℝ) ≠ (n.1 : ℝ) := by
        intro heq
        apply hα_irr
        refine ⟨(n.1 : ℚ) / (k.1 : ℚ) + 1, ?_⟩
        have hk0 : (k.1 : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
        push_cast
        field_simp
        linarith
      constructor
      · intro hlt
        have : (β - 1) * ((α - 1) * k.1) < (β - 1) * n.1 :=
          mul_lt_mul_of_pos_left hlt hβ_sub_pos
        have hmul : (β - 1) * ((α - 1) * k.1) = k.1 := by
          calc (β - 1) * ((α - 1) * k.1) = ((α - 1) * (β - 1)) * k.1 := by ring
            _ = 1 * k.1 := by rw [hrecip]
            _ = k.1 := one_mul _
        linarith
      · intro hle
        have : (α - 1) * (k.1 : ℝ) ≤ (α - 1) * ((β - 1) * n.1) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hα_sub_pos)
        have hmul : (α - 1) * ((β - 1) * n.1) = n.1 := by
          calc (α - 1) * ((β - 1) * n.1) = ((α - 1) * (β - 1)) * n.1 := by ring
            _ = 1 * n.1 := by rw [hrecip]
            _ = n.1 := one_mul _
        have hle' : (α - 1) * (k.1 : ℝ) ≤ n.1 := by linarith
        exact lt_of_le_of_ne hle' hne
    -- Deduce genInvPos f hf_unbdd n = ⌊(β - 1) * n⌋₊
    set g := genInvPos f hf_unbdd n
    set m := ⌊(β - 1) * n.1⌋₊
    have hle1 : g ≤ m := by
      cases hg : g with
      | zero => exact Nat.zero_le m
      | succ g' =>
        have hlt : f ⟨g' + 1, Nat.succ_pos g'⟩ < n.1 :=
          (lt_iff_le_genInvPos hf_mono hf_unbdd ⟨g' + 1, Nat.succ_pos g'⟩ n).mpr (by dsimp; omega)
        exact (hiff ⟨g' + 1, Nat.succ_pos g'⟩).mp hlt
    have hle2 : m ≤ g := by
      cases hm : m with
      | zero => exact Nat.zero_le g
      | succ m' =>
        have hlt : f ⟨m' + 1, Nat.succ_pos m'⟩ < n.1 :=
          (hiff ⟨m' + 1, Nat.succ_pos m'⟩).mpr (by dsimp; omega)
        exact (lt_iff_le_genInvPos hf_mono hf_unbdd ⟨m' + 1, Nat.succ_pos m'⟩ n).mp hlt
    omega
  -- Show A k = ⟨f k + k, _⟩ and B n = ⟨genInvPos f hf n + n, _⟩
  have hA_eq : A = fun k : ℕ+ => ⟨f k + k.1, by have := k.2; omega⟩ := by
    funext k
    apply Subtype.ext
    dsimp only [A, f]
    have hadd : α * (k.1 : ℝ) = (α - 1) * k.1 + (k.1 : ℕ) := by ring
    rw [hadd, Nat.floor_add_natCast (by positivity)]
  have hB_eq : B = fun n : ℕ+ => ⟨genInvPos f hf_unbdd n + n.1, by have := n.2; omega⟩ := by
    funext n
    apply Subtype.ext
    dsimp only [B]
    rw [hgenInv_eq n]
    have hadd : β * (n.1 : ℝ) = (β - 1) * n.1 + (n.1 : ℕ) := by ring
    rw [hadd, Nat.floor_add_natCast (by positivity)]
  rw [hA_eq, hB_eq]
  exact lambek_moser_pnat hf_mono hf_unbdd

end Beatty

end LambekMoser
