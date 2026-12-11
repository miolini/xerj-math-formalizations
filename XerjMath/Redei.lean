/-
Rédei's theorem (1934): every finite tournament has an odd number of directed Hamiltonian paths
(and in particular, every finite tournament has at least one directed Hamiltonian path).
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

public section

namespace Redei

/-- A relation `T : V → V → Prop` is a **tournament** if it is irreflexive and between every
pair of distinct vertices `u ≠ v`, exactly one of `T u v` or `T v u` holds. -/
structure IsTournament {V : Type*} (T : V → V → Prop) : Prop where
  irrefl : ∀ u : V, ¬ T u u
  total : ∀ u v : V, u ≠ v → (T u v ∧ ¬ T v u) ∨ (T v u ∧ ¬ T u v)

/-- A bijection `p : Fin (Fintype.card V) ≃ V` is a **directed Hamiltonian path** in a digraph
`D : V → V → Prop` if every consecutive pair `(p i, p (i + 1))` is an arc of `D`. -/
def IsHamPath {V : Type*} [Fintype V] (D : V → V → Prop)
    (p : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i : Fin (Fintype.card V - 1),
    D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)

instance {V : Type*} [Fintype V] (D : V → V → Prop) [DecidableRel D]
    (p : Fin (Fintype.card V) ≃ V) : Decidable (IsHamPath D p) :=
  inferInstanceAs (Decidable (∀ i : Fin (Fintype.card V - 1),
    D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)))

end Redei

end

namespace Redei

open Finset

section FixedPointFreeInvolution

/-- A finite set with a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fp_free_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  suffices ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) → Even s.card from
    this s.card s rfl hmem hinv hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hmem hinv hne
    by_cases hemp : s = ∅
    · subst hemp; simp
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      have hfx : f x ∈ s := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      let s' := (s.erase x).erase (f x)
      have hcard' : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        have h3 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hs'_sub : ∀ y ∈ s', y ∈ s := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hmem' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy_ne_fx : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hys : y ∈ s := hs'_sub y hy
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hys⟩⟩
        · intro heq; exact hy_ne_x (by rw [← hinv y hys, heq, hinv x hx])
        · intro heq; exact hy_ne_fx (by rw [← hinv y hys, heq])
      have heven' : Even s'.card :=
        ih s'.card (by omega) s' rfl hmem' (fun y hy => hinv y (hs'_sub y hy))
          (fun y hy => hne y (hs'_sub y hy))
      rw [← hcard']
      exact heven'.add ⟨1, rfl⟩

end FixedPointFreeInvolution

section BlockSplitting

variable {V : Type*}

/-- Split a nonempty list `x :: xs` into contiguous nonempty blocks according to a boolean list
`bs` of the same length as `xs`: `true` keeps the next element in the current block, `false`
starts a new block. -/
private def splitByBools : V → List V → List Bool → List (List V)
  | x, [], _ => [[x]]
  | x, _ :: _, [] => [[x]]
  | x, y :: ys, true :: bs =>
    match splitByBools y ys bs with
    | [] => [[x]]
    | b :: rest => (x :: b) :: rest
  | x, y :: ys, false :: bs => [x] :: splitByBools y ys bs

/-- Inverse of `splitByBools`: recover the boolean list from a list of nonempty blocks. -/
private def blocksToBools : List (List V) → List Bool
  | [] => []
  | [b] => List.replicate (b.length - 1) true
  | b :: b' :: rest => List.replicate (b.length - 1) true ++ false :: blocksToBools (b' :: rest)

private lemma splitByBools_ne_nil (x : V) (xs : List V) (bs : List Bool) :
    splitByBools x xs bs ≠ [] := by
  cases xs with
  | nil => simp [splitByBools]
  | cons y ys =>
    cases bs with
    | nil => simp [splitByBools]
    | cons b bs' =>
      cases b
      · simp [splitByBools]
      · dsimp only [splitByBools]
        cases splitByBools y ys bs' <;> simp

private lemma splitByBools_mem_ne_nil (x : V) (xs : List V) (bs : List Bool) :
    ∀ b ∈ splitByBools x xs bs, b ≠ [] := by
  induction xs generalizing x bs with
  | nil => intro b hb; simp [splitByBools] at hb; subst hb; simp
  | cons y ys ih =>
    cases bs with
    | nil => intro b hb; simp [splitByBools] at hb; subst hb; simp
    | cons flag bs' =>
      cases flag
      · intro b hb
        simp only [splitByBools, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · simp
        · exact ih y bs' b hb'
      · dsimp only [splitByBools]
        cases hsp : splitByBools y ys bs' with
        | nil => exact absurd hsp (splitByBools_ne_nil y ys bs')
        | cons b₀ rest =>
          intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb'
          · simp
          · exact ih y bs' b (hsp ▸ List.mem_cons_of_mem _ hb')

private lemma splitByBools_flatten (x : V) (xs : List V) (bs : List Bool)
    (hlen : bs.length = xs.length) :
    (splitByBools x xs bs).flatten = x :: xs := by
  induction xs generalizing x bs with
  | nil => simp [splitByBools]
  | cons y ys ih =>
    cases bs with
    | nil => simp at hlen
    | cons flag bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases flag
      · simp only [splitByBools, List.flatten_cons, List.singleton_append]
        exact congrArg (x :: ·) (ih y bs' hlen)
      · dsimp only [splitByBools]
        cases hsp : splitByBools y ys bs' with
        | nil => exact absurd hsp (splitByBools_ne_nil y ys bs')
        | cons b₀ rest =>
          have hfl := ih y bs' hlen
          rw [hsp, List.flatten_cons] at hfl
          simp only [List.flatten_cons, List.cons_append, hfl]

private lemma blocksToBools_splitByBools (x : V) (xs : List V) (bs : List Bool)
    (hlen : bs.length = xs.length) :
    blocksToBools (splitByBools x xs bs) = bs := by
  induction xs generalizing x bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons y ys ih =>
    cases bs with
    | nil => simp at hlen
    | cons flag bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases flag
      · dsimp only [splitByBools]
        cases hsp : splitByBools y ys bs' with
        | nil => exact absurd hsp (splitByBools_ne_nil y ys bs')
        | cons b₀ rest =>
          simp only [blocksToBools, List.length_singleton, Nat.sub_self, List.replicate_zero,
            List.nil_append]
          have := ih y bs' hlen
          rw [hsp] at this
          rw [this]
      · dsimp only [splitByBools]
        cases hsp : splitByBools y ys bs' with
        | nil => exact absurd hsp (splitByBools_ne_nil y ys bs')
        | cons b₀ rest =>
          have hb₀_ne : b₀ ≠ [] := splitByBools_mem_ne_nil y ys bs' b₀ (hsp ▸ List.mem_cons_self)
          have hb₀_pos : 0 < b₀.length := List.length_pos_of_ne_nil hb₀_ne
          have hih := ih y bs' hlen
          rw [hsp] at hih
          cases rest with
          | nil =>
            simp only [blocksToBools, List.length_cons, Nat.add_sub_cancel] at hih ⊢
            have hrep : List.replicate b₀.length true = true :: List.replicate (b₀.length - 1) true := by
              cases hlen0 : b₀.length with
              | zero => omega
              | succ m => simp [List.replicate_succ]
            rw [hrep, hih]
          | cons b₁ rest' =>
            simp only [blocksToBools, List.length_cons, Nat.add_sub_cancel] at hih ⊢
            have hrep : List.replicate b₀.length true = true :: List.replicate (b₀.length - 1) true := by
              cases hlen0 : b₀.length with
              | zero => omega
              | succ m => simp [List.replicate_succ]
            rw [hrep, List.cons_append, hih]

private lemma blocksToBools_length :
    ∀ (B : List (List V)), B ≠ [] → (∀ b ∈ B, b ≠ []) →
      (blocksToBools B).length + 1 = B.flatten.length
  | [], hne, _ => absurd rfl hne
  | [b], _, hmem => by
    have hb : 0 < b.length := List.length_pos_of_ne_nil (hmem b List.mem_cons_self)
    simp only [blocksToBools, List.length_replicate, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    omega
  | b :: b' :: rest, _, hmem => by
    have hb : 0 < b.length := List.length_pos_of_ne_nil (hmem b List.mem_cons_self)
    have hih := blocksToBools_length (b' :: rest) (by simp)
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    simp only [blocksToBools, List.length_append, List.length_replicate, List.length_cons,
      List.flatten_cons] at hih ⊢
    omega

private lemma splitByBools_blocksToBools :
    ∀ (B : List (List V)) (x : V) (xs : List V),
      (∀ b ∈ B, b ≠ []) → B.flatten = x :: xs →
      splitByBools x xs (blocksToBools B) = B
  | [], _, _, _, hfl => by simp at hfl
  | [b], x, xs, hmem, hfl => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hfl
    subst hfl
    simp only [blocksToBools, List.length_cons, Nat.add_sub_cancel]
    induction xs generalizing x with
    | nil => simp [splitByBools]
    | cons y ys ih =>
      simp only [List.length_cons, List.replicate_succ, splitByBools]
      rw [ih y (fun b hb => by simp at hb; subst hb; simp)]
  | b :: b' :: rest, x, xs, hmem, hfl => by
    have hb_ne : b ≠ [] := hmem b List.mem_cons_self
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons a as =>
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
      obtain ⟨rfl, rfl⟩ := hfl
      have hih_tail : ∀ (a : V) (as : List V),
          splitByBools a (as ++ (b' :: rest).flatten)
            (List.replicate as.length true ++ false :: blocksToBools (b' :: rest)) =
          (a :: as) :: (b' :: rest) := by
        intro a as
        induction as generalizing a with
        | nil =>
          simp only [List.nil_append, List.length_nil, List.replicate_zero, List.nil_append]
          cases hb'fl : (b' :: rest).flatten with
          | nil =>
            have hb'_ne : b' ≠ [] := hmem b' (List.mem_cons_of_mem _ List.mem_cons_self)
            simp [List.flatten_cons, hb'_ne] at hb'fl
          | cons y ys =>
            simp only [splitByBools]
            have hrec := splitByBools_blocksToBools (b' :: rest) y ys
              (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) hb'fl
            rw [hrec]
        | cons a' as' ih_as =>
          simp only [List.cons_append, List.length_cons, List.replicate_succ, splitByBools]
          rw [ih_as a']
      simpa [blocksToBools] using hih_tail a as

private lemma splitByBools_length_eq_one_iff (x : V) (xs : List V) (bs : List Bool)
    (hlen : bs.length = xs.length) :
    (splitByBools x xs bs).length = 1 ↔ ∀ b ∈ bs, b = true := by
  induction xs generalizing x bs with
  | nil =>
    cases bs with
    | nil => simp [splitByBools]
    | cons _ _ => simp at hlen
  | cons y ys ih =>
    cases bs with
    | nil => simp at hlen
    | cons flag bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases flag
      · simp only [splitByBools, List.length_cons, List.mem_cons, forall_eq_or_imp,
          Bool.false_eq_true, false_and, iff_false]
        have hne := splitByBools_ne_nil y ys bs'
        have hpos : 0 < (splitByBools y ys bs').length := List.length_pos_of_ne_nil hne
        omega
      · dsimp only [splitByBools]
        cases hsp : splitByBools y ys bs' with
        | nil => exact absurd hsp (splitByBools_ne_nil y ys bs')
        | cons b₀ rest =>
          have hih := ih y bs' hlen
          rw [hsp] at hih
          simpa using hih

private lemma splitByBools_blocks_valid_iff (D : V → V → Prop) (x : V) (xs : List V)
    (bs : List Bool) (hlen : bs.length = xs.length) :
    (∀ b ∈ splitByBools x xs bs, ∀ (i : ℕ) (hi : i + 1 < b.length), D b[i] b[i + 1]) ↔
      ∀ (i : ℕ) (hi : i < bs.length), bs[i] = true →
        D ((x :: xs)[i]'(by simp; omega)) ((x :: xs)[i + 1]'(by simp; omega)) := by
  induction xs generalizing x bs with
  | nil =>
    cases bs with
    | nil => simp [splitByBools]
    | cons _ _ => simp at hlen
  | cons y ys ih =>
    cases bs with
    | nil => simp at hlen
    | cons flag bs' =>
      have hlen' : bs'.length = ys.length := by simpa using hlen
      cases flag
      · simp only [splitByBools, List.mem_cons, forall_eq_or_imp]
        have h1 : ∀ (i : ℕ) (hi : i + 1 < [x].length), D [x][i] [x][i + 1] := fun i hi => by
          simp at hi
        rw [and_iff_right h1, ih y bs' hlen']
        constructor
        · intro h i hi htrue
          cases i with
          | zero => simp at htrue
          | succ j => exact h j (by simp at hi; omega) (by simpa using htrue)
        · intro h i hi htrue
          exact h (i + 1) (by simp; omega) (by simpa using htrue)
      · dsimp only [splitByBools]
        cases hsp : splitByBools y ys bs' with
        | nil => exact absurd hsp (splitByBools_ne_nil y ys bs')
        | cons b₀ rest =>
          have hfl := splitByBools_flatten y ys bs' hlen'
          rw [hsp, List.flatten_cons] at hfl
          have hb₀_ne : b₀ ≠ [] := splitByBools_mem_ne_nil y ys bs' b₀ (hsp ▸ List.mem_cons_self)
          have hb₀_head : b₀[0]'(List.length_pos_of_ne_nil hb₀_ne) = y := by
            have h0 := congrArg (fun l : List V => l[0]?) hfl
            rw [List.getElem?_append_left (List.length_pos_of_ne_nil hb₀_ne),
              List.getElem?_eq_getElem (List.length_pos_of_ne_nil hb₀_ne)] at h0
            simpa using h0
          have hih := ih y bs' hlen'
          rw [hsp] at hih
          constructor
          · intro h i hi htrue
            cases i with
            | zero =>
              have h0 := h (x :: b₀) List.mem_cons_self 0 (by simp [List.length_pos_of_ne_nil hb₀_ne])
              simpa [hb₀_head] using h0
            | succ j =>
              have hrest : ∀ b ∈ b₀ :: rest, ∀ (k : ℕ) (hk : k + 1 < b.length), D b[k] b[k + 1] := by
                intro b hb k hk
                simp only [List.mem_cons] at hb
                rcases hb with rfl | hb'
                · exact h (x :: b) List.mem_cons_self (k + 1) (by simp; omega)
                · exact h b (List.mem_cons_of_mem _ hb') k hk
              exact (hih.mp hrest) j (by simp at hi; omega) (by simpa using htrue)
          · intro h b hb
            simp only [List.mem_cons] at hb
            have hrest : ∀ b ∈ b₀ :: rest, ∀ (k : ℕ) (hk : k + 1 < b.length), D b[k] b[k + 1] :=
              hih.mpr fun j hj htrue => h (j + 1) (by simp; omega) (by simpa using htrue)
            rcases hb with rfl | hb'
            · intro k hk
              cases k with
              | zero =>
                have h0 := h 0 (by simp) rfl
                simpa [hb₀_head] using h0
              | succ j =>
                exact hrest b₀ List.mem_cons_self j (by simp at hk; omega)
            · exact hrest b (List.mem_cons_of_mem _ hb')

end BlockSplitting

section BergeParity

variable {V : Type*} [Fintype V] [DecidableEq V]

private def complementDigraph (D : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ D u v

private def reverseDigraph (D : V → V → Prop) (u v : V) : Prop :=
  D v u

private noncomputable def hamSet (D : V → V → Prop) : Finset (Fin (Fintype.card V) ≃ V) := by
  classical
  exact Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => IsHamPath D p)

private lemma mem_hamSet {D : V → V → Prop} {p : Fin (Fintype.card V) ≃ V} :
    p ∈ hamSet D ↔ IsHamPath D p := by
  classical
  unfold hamSet
  simp

private noncomputable def hamCount (D : V → V → Prop) : ℕ :=
  (hamSet D).card

private lemma hamCount_eq_card (D : V → V → Prop) [DecidableRel D] :
    hamCount D = (Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => IsHamPath D p)).card := by
  unfold hamCount
  congr 1
  ext p
  simp [mem_hamSet]

private lemma hamCount_reverse (D : V → V → Prop) :
    hamCount (reverseDigraph D) = hamCount D := by
  unfold hamCount
  let revFin : Equiv.Perm (Fin (Fintype.card V)) := Fin.revPerm
  refine Finset.card_bij (fun p _ => revFin.trans p) ?_ ?_ ?_
  · intro p hp
    rw [mem_hamSet] at hp ⊢
    intro i
    have h1 := hp ⟨Fintype.card V - 2 - i.1, by omega⟩
    have heq1 : revFin ⟨i.1, by omega⟩ = ⟨Fintype.card V - 2 - i.1 + 1, by omega⟩ := by
      ext; simp [revFin, Fin.revPerm, Fin.rev]; omega
    have heq2 : revFin ⟨i.1 + 1, by omega⟩ = ⟨Fintype.card V - 2 - i.1, by omega⟩ := by
      ext; simp [revFin, Fin.revPerm, Fin.rev]; omega
    simp only [Equiv.trans_apply, heq1, heq2]
    exact h1
  · intro p₁ _ p₂ _ h
    ext i
    have := congrArg (fun e : Fin (Fintype.card V) ≃ V => e (revFin.symm i)) h
    simpa using this
  · intro p hp
    refine ⟨revFin.trans p, ?_, ?_⟩
    · rw [mem_hamSet] at hp ⊢
      intro i
      have h1 := hp ⟨Fintype.card V - 2 - i.1, by omega⟩
      have heq1 : revFin ⟨i.1, by omega⟩ = ⟨Fintype.card V - 2 - i.1 + 1, by omega⟩ := by
        ext; simp [revFin, Fin.revPerm, Fin.rev]; omega
      have heq2 : revFin ⟨i.1 + 1, by omega⟩ = ⟨Fintype.card V - 2 - i.1, by omega⟩ := by
        ext; simp [revFin, Fin.revPerm, Fin.rev]; omega
      simp only [Equiv.trans_apply, heq1, heq2]
      exact h1
    · ext i; simp [revFin, Fin.revPerm]

/-- Build a bijection `Fin n ≃ V` from a nodup list `l : List V` of length `n = Fintype.card V`. -/
private noncomputable def equivOfNodupList (l : List V) (hnodup : l.Nodup)
    (hlen : l.length = Fintype.card V) : Fin (Fintype.card V) ≃ V :=
  Equiv.ofBijective (fun i : Fin (Fintype.card V) => l[i.1]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij), by simp⟩)

private lemma sum_modEq_of_forall {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℕ) (m : ℕ) (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∑ x ∈ s, f x) ≡ ∑ x ∈ s, g x [MOD m] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- **Berge's parity theorem**: for any digraph `D` on `n ≥ 2` vertices, the number of directed
Hamiltonian paths in `D` has the same parity as in its complement `Dᶜ`. -/
private lemma even_hamCount_add_complement (hn : 2 ≤ Fintype.card V)
    (D : V → V → Prop) :
    Even (hamCount D + hamCount (complementDigraph D)) := by
  classical
  set n := Fintype.card V
  let Valid (bs : Fin (n - 1) → Bool) (p : Fin n ≃ V) : Prop :=
    ∀ i : Fin (n - 1), bs i = true → D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)
  let Pairs : Finset ((Fin (n - 1) → Bool) × (Fin n ≃ V)) :=
    Finset.univ.filter (fun x => Valid x.1 x.2)
  -- Way 1: Pairs.card ≡ hamCount (complementDigraph D) (mod 2)
  have hway1 : Pairs.card ≡ hamCount (complementDigraph D) [MOD 2] := by
    have hsum : Pairs.card = ∑ p : Fin n ≃ V,
        (Finset.univ.filter (fun bs : Fin (n - 1) → Bool => Valid bs p)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter]
    have hpow : ∀ p : Fin n ≃ V,
        (Finset.univ.filter (fun bs : Fin (n - 1) → Bool => Valid bs p)).card =
        2 ^ (Finset.univ.filter (fun i : Fin (n - 1) =>
          D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))).card := by
      intro p
      let A := Finset.univ.filter (fun i : Fin (n - 1) =>
        D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
      rw [← Finset.card_powerset A]
      refine Finset.card_bij (fun bs _ => Finset.univ.filter (fun i => bs i = true)) ?_ ?_ ?_
      · intro bs hbs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbs
        rw [Finset.mem_powerset]
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbs i hi
      · intro bs₁ _ bs₂ _ h
        funext i
        have hiff : bs₁ i = true ↔ bs₂ i = true := by
          simpa using Finset.ext_iff.mp h i
        cases h1 : bs₁ i <;> cases h2 : bs₂ i <;> simp_all
      · intro S hS
        rw [Finset.mem_powerset] at hS
        refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Valid]
          intro i hi
          have hiS : i ∈ S := of_decide_eq_true hi
          exact (Finset.mem_filter.mp (hS hiS)).2
        · ext i; simp
    have hterm_mod : ∀ p : Fin n ≃ V,
        (Finset.univ.filter (fun bs : Fin (n - 1) → Bool => Valid bs p)).card ≡
        (if IsHamPath (complementDigraph D) p then 1 else 0) [MOD 2] := by
      intro p
      rw [hpow p]
      by_cases hcomp : IsHamPath (complementDigraph D) p
      · have hemp : Finset.univ.filter (fun i : Fin (n - 1) =>
            D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          exact (hcomp i).2
        simp only [hemp, Finset.card_empty, pow_zero, hcomp, ↓reduceIte]
        rfl
      · have hne : (Finset.univ.filter (fun i : Fin (n - 1) =>
            D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
          apply hcomp
          intro i
          exact ⟨fun heq => by
              have := congrArg Fin.val (p.injective heq); simp at this,
            hemp (Finset.mem_univ i)⟩
        have hpos : 0 < (Finset.univ.filter (fun i : Fin (n - 1) =>
            D (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))).card := Finset.card_pos.mpr hne
        simp only [hcomp, ↓reduceIte, Nat.ModEq, Nat.zero_mod]
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (Nat.ne_of_gt hpos))
    rw [hsum]
    calc (∑ p : Fin n ≃ V, (Finset.univ.filter (fun bs => Valid bs p)).card)
        ≡ ∑ p : Fin n ≃ V, (if IsHamPath (complementDigraph D) p then 1 else 0) [MOD 2] :=
          sum_modEq_of_forall Finset.univ _ _ 2 fun p _ => hterm_mod p
      _ = hamCount (complementDigraph D) := by
          unfold hamCount
          have hset : hamSet (complementDigraph D) =
              Finset.univ.filter (fun p : Fin n ≃ V => IsHamPath (complementDigraph D) p) := by
            ext p; simp [mem_hamSet]
          rw [hset]; exact (Finset.card_filter _ _).symm
  -- Way 2: Pairs.card ≡ hamCount D (mod 2) via block-reversal involution on bs ≠ all-true
  let allTrue : Fin (n - 1) → Bool := fun _ => true
  let PairsTrue := Pairs.filter (fun x => x.1 = allTrue)
  let PairsRest := Pairs.filter (fun x => x.1 ≠ allTrue)
  have hsplit : Pairs.card = PairsTrue.card + PairsRest.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun x => x.1 = allTrue)]
  have htrue_card : PairsTrue.card = hamCount D := by
    unfold hamCount
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      simp only [PairsTrue, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Valid] at hx
      rw [mem_hamSet]
      intro i
      exact hx.1 i (by rw [hx.2])
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [PairsTrue, Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (hx₁.2.trans hx₂.2.symm) h
    · intro p hp
      rw [mem_hamSet] at hp
      refine ⟨(allTrue, p), ?_, rfl⟩
      simp only [PairsTrue, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Valid, allTrue]
      exact ⟨fun i _ => hp i, trivial⟩
  -- Define block-reversal involution on PairsRest
  let toBlocks (x : (Fin (n - 1) → Bool) × (Fin n ≃ V)) : List (List V) :=
    splitByBools (x.2 ⟨0, by omega⟩) ((List.ofFn x.2).tail) (List.ofFn x.1)
  have htail_len : ∀ p : Fin n ≃ V, (List.ofFn p).tail.length = n - 1 := fun p => by
    simp [List.length_tail, List.length_ofFn]
  have hofFn_cons : ∀ p : Fin n ≃ V,
      p ⟨0, by omega⟩ :: (List.ofFn p).tail = List.ofFn p := fun p => by
    cases h : List.ofFn p with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons a as =>
      have ha : a = p ⟨0, by omega⟩ := by
        have := congrArg (fun l : List V => l[0]?) h
        simp only [List.getElem?_cons_zero, List.getElem?_ofFn, show 0 < n by omega,
          ↓reduceDIte, Option.some.injEq] at this
        exact this.symm
      simp [ha]
  have hblocks_flatten : ∀ x, (toBlocks x).flatten = List.ofFn x.2 := fun x => by
    dsimp only [toBlocks]
    rw [splitByBools_flatten _ _ _ (by simp [htail_len]), hofFn_cons]
  have hblocks_nodup : ∀ x, (toBlocks x).flatten.Nodup := fun x => by
    rw [hblocks_flatten]
    exact List.nodup_ofFn.mpr x.2.injective
  have hblocks_ne_nil : ∀ x, toBlocks x ≠ [] := fun x => splitByBools_ne_nil _ _ _
  have hblocks_mem_ne : ∀ x, ∀ b ∈ toBlocks x, b ≠ [] := fun x => splitByBools_mem_ne_nil _ _ _
  have hperm_rev_flatten : ∀ L : List (List V), L.reverse.flatten.Perm L.flatten := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact (ih.append_right a).trans List.perm_append_comm
  -- Reverse blocks and map back to (Fin (n - 1) → Bool) × (Fin n ≃ V)
  let revPair (x : (Fin (n - 1) → Bool) × (Fin n ≃ V)) :
      (Fin (n - 1) → Bool) × (Fin n ≃ V) :=
    let B := (toBlocks x).reverse
    let bsList := blocksToBools B
    have hB_ne : B ≠ [] := List.reverse_ne_nil_iff.mpr (hblocks_ne_nil x)
    have hB_mem : ∀ b ∈ B, b ≠ [] := fun b hb => hblocks_mem_ne x b (List.mem_reverse.mp hb)
    have hB_perm : B.flatten.Perm (toBlocks x).flatten := hperm_rev_flatten (toBlocks x)
    have hB_len : B.flatten.length = n := by
      rw [hB_perm.length_eq, hblocks_flatten, List.length_ofFn]
    have hB_nodup : B.flatten.Nodup := hB_perm.nodup_iff.mpr (hblocks_nodup x)
    have hbs_len : bsList.length = n - 1 := by
      have := blocksToBools_length B hB_ne hB_mem
      dsimp only [bsList]; rw [hB_len] at this; omega
    (fun i => bsList[i.1]'(by omega), equivOfNodupList B.flatten hB_nodup hB_len)
  have htoBlocks_rev : ∀ x, toBlocks (revPair x) = (toBlocks x).reverse := by
    intro x
    dsimp only [toBlocks, revPair]
    set B := (toBlocks x).reverse
    have hB_ne : B ≠ [] := List.reverse_ne_nil_iff.mpr (hblocks_ne_nil x)
    have hB_mem : ∀ b ∈ B, b ≠ [] := fun b hb => hblocks_mem_ne x b (List.mem_reverse.mp hb)
    have hB_perm : B.flatten.Perm (toBlocks x).flatten := hperm_rev_flatten (toBlocks x)
    have hB_len : B.flatten.length = n := by
      rw [hB_perm.length_eq, hblocks_flatten, List.length_ofFn]
    have hB_nodup : B.flatten.Nodup := hB_perm.nodup_iff.mpr (hblocks_nodup x)
    have hbs_len : (blocksToBools B).length = n - 1 := by
      have := blocksToBools_length B hB_ne hB_mem; rw [hB_len] at this; omega
    have hofFn_bs : List.ofFn (fun i : Fin (n - 1) => (blocksToBools B)[i.1]'(by omega)) =
        blocksToBools B := by
      apply List.ext_getElem (by simp [hbs_len])
      intro i h1 h2; simp
    have hofFn_p : List.ofFn (equivOfNodupList B.flatten hB_nodup hB_len) = B.flatten := by
      apply List.ext_getElem (by simp [hB_len, n])
      intro i h1 h2; simp [equivOfNodupList]
    have hcons_eq : B.flatten =
        equivOfNodupList B.flatten hB_nodup hB_len ⟨0, by omega⟩ ::
          (List.ofFn (equivOfNodupList B.flatten hB_nodup hB_len)).tail := by
      rw [hofFn_cons, hofFn_p]
    rw [hofFn_bs]
    exact splitByBools_blocksToBools B _ _ hB_mem hcons_eq
  have hvalid_iff : ∀ x, Valid x.1 x.2 ↔
      ∀ b ∈ toBlocks x, ∀ (i : ℕ) (hi : i + 1 < b.length), D b[i] b[i + 1] := by
    intro x
    dsimp only [toBlocks, Valid]
    rw [splitByBools_blocks_valid_iff D _ _ _ (by simp [htail_len])]
    simp only [hofFn_cons, List.length_ofFn, List.getElem_ofFn]
    constructor
    · intro h i hi htrue
      exact h ⟨i, hi⟩ htrue
    · intro h i htrue
      exact h i.1 i.2 htrue
  have hrest_iff : ∀ x, x.1 ≠ allTrue ↔ 2 ≤ (toBlocks x).length := by
    intro x
    have h1 : (toBlocks x).length = 1 ↔ ∀ b ∈ List.ofFn x.1, b = true :=
      splitByBools_length_eq_one_iff (x.2 ⟨0, by omega⟩) (List.ofFn x.2).tail
        (List.ofFn x.1) (by simp [htail_len])
    have hpos : 0 < (toBlocks x).length := List.length_pos_of_ne_nil (hblocks_ne_nil x)
    have hall : (∀ b ∈ List.ofFn x.1, b = true) ↔ x.1 = allTrue := by
      constructor
      · intro h; funext i; exact h (x.1 i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      · intro h b hb; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; rw [h]
    change x.1 ≠ allTrue ↔ 2 ≤ (toBlocks x).length
    rw [ne_eq, ← hall, ← h1]
    constructor <;> intro h <;> omega
  have heven_rest : Even PairsRest.card := by
    refine even_card_of_fp_free_involution PairsRest revPair ?_ ?_ ?_
    · intro x hx
      simp only [PairsRest, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [hvalid_iff, htoBlocks_rev]
        intro b hb
        exact (hvalid_iff x).mp hx.1 b (List.mem_reverse.mp hb)
      · rw [hrest_iff, htoBlocks_rev, List.length_reverse]
        exact (hrest_iff x).mp hx.2
    · intro x _
      have hB : toBlocks (revPair (revPair x)) = toBlocks x := by
        rw [htoBlocks_rev, htoBlocks_rev, List.reverse_reverse]
      apply Prod.ext
      · funext i
        have h1 := blocksToBools_splitByBools (x.2 ⟨0, by omega⟩) (List.ofFn x.2).tail
          (List.ofFn x.1) (by simp [htail_len])
        have h2 := blocksToBools_splitByBools
          ((revPair (revPair x)).2 ⟨0, by omega⟩)
          (List.ofFn (revPair (revPair x)).2).tail
          (List.ofFn (revPair (revPair x)).1) (by simp [htail_len])
        change blocksToBools (toBlocks x) = List.ofFn x.1 at h1
        change blocksToBools (toBlocks (revPair (revPair x))) =
          List.ofFn (revPair (revPair x)).1 at h2
        rw [hB, h1] at h2
        have := congrArg (fun l : List Bool => l[i.1]?) h2
        simpa using this.symm
      · ext i
        have hfl := congrArg List.flatten hB
        rw [hblocks_flatten, hblocks_flatten] at hfl
        have := congrArg (fun l : List V => l[i.1]?) hfl
        simpa using this
    · intro x hx heq
      simp only [PairsRest, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hlen2 : 2 ≤ (toBlocks x).length := (hrest_iff x).mp hx.2
      have hrev_eq : (toBlocks x).reverse = toBlocks x := by
        rw [← htoBlocks_rev, heq]
      cases hB : toBlocks x with
      | nil => simp [hB] at hlen2
      | cons b₁ rest =>
        cases hrest : rest.reverse with
        | nil =>
          have : rest = [] := List.reverse_eq_nil_iff.mp hrest
          simp [hB, this] at hlen2
        | cons b_last mid =>
          have hrest_eq : rest = mid.reverse ++ [b_last] := by
            have := congrArg List.reverse hrest
            simpa using this
          have hb_eq : b_last = b₁ := by
            rw [hB, hrest_eq] at hrev_eq
            simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
              List.cons_append, List.cons.injEq] at hrev_eq
            exact hrev_eq.1
          have hb₁_ne : b₁ ≠ [] := hblocks_mem_ne x b₁ (hB ▸ List.mem_cons_self)
          cases b₁ with
          | nil => exact absurd rfl hb₁_ne
          | cons v vs =>
            have hnodup := hblocks_nodup x
            rw [hB, hrest_eq, hb_eq] at hnodup
            simp only [List.flatten_cons, List.flatten_append, List.cons_append,
              List.nodup_cons] at hnodup
            exact hnodup.1 (by simp)
  have hway2 : Pairs.card ≡ hamCount D [MOD 2] := by
    rw [hsplit, htrue_card]
    obtain ⟨m, hm⟩ := heven_rest
    rw [hm, Nat.ModEq]
    omega
  have hmod : hamCount D ≡ hamCount (complementDigraph D) [MOD 2] := hway2.symm.trans hway1
  rw [Nat.even_iff]
  unfold Nat.ModEq at hmod
  omega

end BergeParity

section TournamentFlip

variable {V : Type*} [Fintype V] [DecidableEq V]

private def flipArc (T : V → V → Prop) (a b : V) (u v : V) : Prop :=
  if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then ¬ T u v else T u v

omit [Fintype V] in
private lemma isTournament_flipArc {T : V → V → Prop} (hT : IsTournament T)
    {a b : V} (hab : a ≠ b) : IsTournament (flipArc T a b) := by
  refine ⟨fun u => ?_, fun u v huv => ?_⟩
  · simp only [flipArc]
    split_ifs with h
    · exfalso; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hab h
      · exact hab h.symm
    · exact hT.irrefl u
  · by_cases hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · have hpair' : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by tauto
      simp only [flipArc, hpair, hpair', ↓reduceIte]
      rcases hT.total u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, not_not.mpr h1⟩
      · exact Or.inl ⟨h2, not_not.mpr h1⟩
    · have hpair' : ¬ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by tauto
      simp only [flipArc, hpair, hpair', ↓reduceIte]
      exact hT.total u v huv

/-- Reversing a single arc `(a, b)` of a tournament `T` preserves the parity of the number of
directed Hamiltonian paths. -/
private lemma even_hamCount_add_flipArc (hn : 2 ≤ Fintype.card V)
    {T : V → V → Prop} (hT : IsTournament T)
    {a b : V} (hab : a ≠ b) (hTab : T a b) :
    Even (hamCount T + hamCount (flipArc T a b)) := by
  classical
  let D : V → V → Prop := fun u v => T u v ∧ ¬ (u = a ∧ v = b)
  let Tplus : V → V → Prop := fun u v => T u v ∨ (u = b ∧ v = a)
  have hTba : ¬ T b a := by
    rcases hT.total a b hab with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd hTab h
  have hcomp_eq : reverseDigraph (complementDigraph D) = Tplus := by
    funext u v
    apply propext
    simp only [reverseDigraph, complementDigraph, D, Tplus]
    by_cases huv : u = v
    · subst huv
      simp only [ne_eq, not_true_eq_false, false_and, hT.irrefl u, false_or, false_iff, not_and]
      intro h1 h2; exact hab (h2.symm.trans h1)
    · by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hab.symm, hTba, hTab]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hab]
        · have hne_ba : ¬ (v = a ∧ u = b) := fun h => h2 ⟨h.2, h.1⟩
          simp only [hne_ba, not_false_eq_true, and_true, h2, or_false]
          rcases hT.total u v huv with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
          · simp [Ne.symm huv, ht1, ht2]
          · simp [Ne.symm huv, ht1, ht2]
  have hTplus_eq : hamCount Tplus = hamCount (complementDigraph D) := by
    rw [← hcomp_eq, hamCount_reverse]
  -- Exact identity: hamCount T + hamCount (flipArc T a b) = hamCount D + hamCount Tplus
  have h_inter : hamSet T ∩ hamSet (flipArc T a b) = hamSet D := by
    ext p
    simp only [Finset.mem_inter, mem_hamSet, IsHamPath, flipArc, D]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine ⟨h1 i, ?_⟩
      rintro ⟨ha, hb⟩
      have h2i := h2 i
      simp only [ha, hb, true_and, true_or, ↓reduceIte] at h2i
      exact h2i hTab
    · intro h
      refine ⟨fun i => (h i).1, fun i => ?_⟩
      obtain ⟨hTi, hnab⟩ := h i
      split_ifs with hpair
      · rcases hpair with hpair | ⟨hb, ha⟩
        · exact absurd hpair hnab
        · rw [hb, ha] at hTi; exact absurd hTi hTba
      · exact hTi
  have h_union : hamSet T ∪ hamSet (flipArc T a b) = hamSet Tplus := by
    ext p
    simp only [Finset.mem_union, mem_hamSet, IsHamPath, flipArc, Tplus]
    constructor
    · rintro (h | h) i
      · exact Or.inl (h i)
      · have hi' := h i
        split_ifs at hi' with hpair
        · rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [ha, hb] at hi'; exact absurd hTab hi'
          · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl hi'
    · intro h
      by_cases huses_ba : ∃ i : Fin (Fintype.card V - 1),
          p ⟨i.1, by omega⟩ = b ∧ p ⟨i.1 + 1, by omega⟩ = a
      · right
        obtain ⟨i₀, hb₀, ha₀⟩ := huses_ba
        intro i
        rcases h i with hTi | ⟨hb, ha⟩
        · split_ifs with hpair
          · rcases hpair with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
            · exfalso
              have h1 : i.1 = i₀.1 + 1 := congrArg Fin.val (p.injective (ha'.trans ha₀.symm))
              have h2 : i.1 + 1 = i₀.1 := congrArg Fin.val (p.injective (hb'.trans hb₀.symm))
              omega
            · rw [hb', ha'] at hTi; exact absurd hTi hTba
          · exact hTi
        · simp [hb, ha, hTba]
      · left
        intro i
        rcases h i with hTi | ⟨hb, ha⟩
        · exact hTi
        · exact absurd ⟨i, hb, ha⟩ huses_ba
  have hcard_eq : hamCount T + hamCount (flipArc T a b) = hamCount D + hamCount Tplus := by
    unfold hamCount
    rw [← h_inter, ← h_union, add_comm (hamSet T ∩ hamSet (flipArc T a b)).card]
    exact (Finset.card_union_add_card_inter (hamSet T) (hamSet (flipArc T a b))).symm
  rw [hcard_eq, hTplus_eq]
  exact even_hamCount_add_complement hn D

end TournamentFlip

end Redei

public section

namespace Redei

/-- **Rédei's theorem** (1934): the number of directed Hamiltonian paths in any finite tournament
is odd. -/
theorem odd_card_hamPaths {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hT : IsTournament T) :
    Odd (Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => IsHamPath T p)).card := by
  rw [← hamCount_eq_card T]
  classical
  by_cases hn : Fintype.card V < 2
  · -- n = 0 or n = 1: there is exactly 1 bijection Fin n ≃ V, vacuously a Hamiltonian path
    have hcard_all : hamSet T = Finset.univ := by
      ext p
      simp only [mem_hamSet, Finset.mem_univ, iff_true, IsHamPath]
      intro i; have := i.2; omega
    unfold hamCount
    rw [hcard_all, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin V).symm,
      Fintype.card_fin]
    have h01 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  · push Not at hn
    -- Base transitive tournament T₀ induced by e := (Fintype.equivFin V).symm
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let T₀ : V → V → Prop := fun u v => e.symm u < e.symm v
    have hT₀_ham : hamCount T₀ = 1 := by
      unfold hamCount
      have hsing : hamSet T₀ = {e} := by
        ext p
        simp only [mem_hamSet, Finset.mem_singleton]
        constructor
        · intro hp
          have hmono : StrictMono (fun i : Fin (Fintype.card V) => e.symm (p i)) := by
            intro i j hij
            have hstep : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d < Fintype.card V),
                e.symm (p ⟨k, by omega⟩) ≤ e.symm (p ⟨k + d, hk⟩) := by
              intro d
              induction d with
              | zero => intro k _; exact le_refl _
              | succ d ih =>
                intro k hk
                exact le_trans (ih k (by omega)) (le_of_lt (hp ⟨k + d, by omega⟩))
            have h1 := hstep (j.1 - (i.1 + 1)) (i.1 + 1) (by omega)
            have h0 := hp ⟨i.1, by omega⟩
            have hidx : (⟨i.1 + 1 + (j.1 - (i.1 + 1)), by omega⟩ : Fin (Fintype.card V)) = j := by
              ext; simp; omega
            rw [hidx] at h1
            exact lt_of_lt_of_le h0 h1
          have hid : ∀ i : Fin (Fintype.card V), e.symm (p i) = i := fun i =>
            StrictMono.id_le hmono i |> fun hge =>
              le_antisymm (by
                by_contra hlt
                push Not at hlt
                have hgt : i < e.symm (p i) := hlt
                have hlt_le : ∀ k : Fin (Fintype.card V), k ≤ e.symm (p k) :=
                  StrictMono.id_le hmono
                have hsum_eq : (∑ k : Fin (Fintype.card V), (e.symm (p k)).1) =
                    ∑ k : Fin (Fintype.card V), k.1 :=
                  Equiv.sum_comp (p.trans e.symm) (fun k : Fin (Fintype.card V) => k.1)
                have hsum_lt : (∑ k : Fin (Fintype.card V), k.1) <
                    ∑ k : Fin (Fintype.card V), (e.symm (p k)).1 :=
                  Finset.sum_lt_sum (fun k _ => hlt_le k) ⟨i, Finset.mem_univ i, hgt⟩
                omega) hge
          ext i
          exact e.symm.injective (by simpa using hid i)
        · rintro rfl i
          simp [T₀]
      rw [hsing, Finset.card_singleton]
    -- Induct on number of arcs where T differs from T₀
    let diffCount (T' : V → V → Prop) : ℕ :=
      (Finset.univ.filter (fun p : V × V => T' p.1 p.2 ∧ ¬ T₀ p.1 p.2)).card
    suffices ∀ m : ℕ, ∀ (T' : V → V → Prop),
        IsTournament T' → diffCount T' = m → Odd (hamCount T') from
      this (diffCount T) T hT rfl
    intro m
    induction m with
    | zero =>
      intro T' hT' hdiff
      have heq : T' = T₀ := by
        funext u v
        apply propext
        by_cases huv : u = v
        · subst huv; simp [hT'.irrefl u, T₀]
        · have hno : ∀ a b : V, T' a b → T₀ a b := by
            intro a b hab
            by_contra hnot
            have hmem : (a, b) ∈ Finset.univ.filter (fun p : V × V => T' p.1 p.2 ∧ ¬ T₀ p.1 p.2) := by
              simp [hab, hnot]
            have hpos : 0 < diffCount T' := Finset.card_pos.mpr ⟨(a, b), hmem⟩
            omega
          constructor
          · exact hno u v
          · intro h0
            rcases hT'.total u v huv with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact h1
            · have := hno v u h2
              dsimp only [T₀] at h0 this
              exact absurd (lt_trans h0 this) (lt_irrefl _)
      have hcount : hamCount T' = hamCount T₀ := by
        unfold hamCount; congr 1; ext p; simp [heq]
      rw [hcount, hT₀_ham]
      exact odd_one
    | succ m ih =>
      intro T' hT' hdiff
      have hne : (Finset.univ.filter (fun p : V × V => T' p.1 p.2 ∧ ¬ T₀ p.1 p.2)).Nonempty :=
        Finset.card_pos.mp (by dsimp only [diffCount] at hdiff; omega)
      obtain ⟨⟨a, b⟩, hab_mem⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab_mem
      obtain ⟨hT'ab, hnT₀ab⟩ := hab_mem
      have hab : a ≠ b := fun h => hT'.irrefl a (h ▸ hT'ab)
      have hT₀ba : T₀ b a := by
        dsimp only [T₀] at hnT₀ab ⊢
        have hne_e : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
        exact lt_of_le_of_ne (le_of_not_gt hnT₀ab) hne_e.symm
      let T'' := flipArc T' a b
      have hT'' : IsTournament T'' := isTournament_flipArc hT' hab
      have hdiff' : diffCount T'' = m := by
        have hset : Finset.univ.filter (fun p : V × V => T'' p.1 p.2 ∧ ¬ T₀ p.1 p.2) =
            (Finset.univ.filter (fun p : V × V => T' p.1 p.2 ∧ ¬ T₀ p.1 p.2)).erase (a, b) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            T'', flipArc]
          by_cases h1 : u = a ∧ v = b
          · rcases h1 with ⟨rfl, rfl⟩; simp [hT'ab]
          · by_cases h2 : u = b ∧ v = a
            · rcases h2 with ⟨rfl, rfl⟩; simp [hT₀ba]
            · simp [h1, h2]
        have hcard_er : diffCount T'' + 1 = diffCount T' := by
          dsimp only [diffCount]
          rw [hset]
          exact Finset.card_erase_add_one (by simp [hT'ab, hnT₀ab])
        omega
      have hodd'' : Odd (hamCount T'') := ih T'' hT'' hdiff'
      have heven := even_hamCount_add_flipArc hn hT' hab hT'ab
      obtain ⟨r, hr⟩ := hodd''
      obtain ⟨q, hq⟩ := heven
      change hamCount T' + hamCount T'' = q + q at hq
      refine ⟨q - r - 1, ?_⟩
      omega

/-- **Corollary of Rédei's theorem**: every finite tournament has at least one directed
Hamiltonian path. -/
theorem exists_hamPath {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hT : IsTournament T) :
    ∃ p : Fin (Fintype.card V) ≃ V, IsHamPath T p := by
  have hodd := odd_card_hamPaths T hT
  have hpos : 0 < (Finset.univ.filter (fun p : Fin (Fintype.card V) ≃ V => IsHamPath T p)).card := by
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

end Redei

end
