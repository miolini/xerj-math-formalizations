/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Duggan–Schwartz Theorem

This file formalizes the **Duggan–Schwartz theorem** (John Duggan and Thomas Schwartz,
*Strategic manipulability without resoluteness or shared beliefs: Gibbard–Satterthwaite
generalized*, Social Choice and Welfare 17(1):85–93, 2000; Xerj Math `Q3984011`):

Let `V` be a finite nonempty set of voters and `A` a finite set of at least 3 alternatives
(`3 ≤ Fintype.card A`). Let `F : (V → LinearOrder A) → Finset A` be a nonempty-valued social
choice correspondence (where `a < b` in `R : LinearOrder A` means `b` is strictly preferred to `a`).
If `F` is:
1. **Non-imposed** (every alternative `a : A` is the unique winner `{a}` at some profile), and
2. **Strategy-proof against optimists and pessimists** (no voter can unilaterally improve either
   the best element `max'` or the worst element `min'` of the outcome set according to their true
   preference),

then `F` has a **nominator**: there exists a voter `i : V` whose unique top-ranked alternative
always belongs to `F P` for every preference profile `P`.

## Main results

* `DugganSchwartz.topChoice` / `DugganSchwartz.botChoice`: unique top-ranked and bottom-ranked
  alternatives of a strict linear order `R : LinearOrder A`.
* `DugganSchwartz.NonImposed`: every alternative can be selected as the unique winner `{a}`.
* `DugganSchwartz.OptimistStrategyProof` / `DugganSchwartz.PessimistStrategyProof`: non-manipulability
  by optimists (comparing `Finset.max'`) and pessimists (comparing `Finset.min'`).
* `DugganSchwartz.IsNominator`: voter `i` is a nominator iff `∀ P, topChoice (P i) ∈ F P`.
* `DugganSchwartz.duggan_schwartz_fin`: the Duggan–Schwartz theorem for `V = Fin n`.
* `DugganSchwartz.duggan_schwartz`: the Duggan–Schwartz theorem for any finite nonempty `V`.
* `DugganSchwartz.duggan_schwartz_manipulable`: contrapositive form — any non-imposed SCC with no
  nominator on `≥ 3` alternatives is manipulable by an optimist or a pessimist.
* `DugganSchwartz.duggan_schwartz_resolute_dictator`: when `F` is resolute (`∀ P, (F P).card = 1`),
  the nominator is a dictator (`∀ P, F P = {topChoice (P i)}`), recovering Gibbard–Satterthwaite.
-/

namespace DugganSchwartz

public section

variable {V A : Type*}

/-! ### Basic social choice definitions -/

/-- The unique top-ranked (maximum) alternative under a linear order `R : LinearOrder A`. -/
def topChoice [Fintype A] [Nonempty A] (R : LinearOrder A) : A :=
  letI := R
  Finset.univ.max' Finset.univ_nonempty

/-- The unique bottom-ranked (minimum) alternative under a linear order `R : LinearOrder A`. -/
def botChoice [Fintype A] [Nonempty A] (R : LinearOrder A) : A :=
  letI := R
  Finset.univ.min' Finset.univ_nonempty

/-- Non-imposition (citizen sovereignty): every alternative `a : A` can be the unique winner
`F P = {a}` for some preference profile `P`. -/
def NonImposed (F : (V → LinearOrder A) → Finset A) : Prop :=
  ∀ a : A, ∃ P : V → LinearOrder A, F P = {a}

/-- Optimist strategy-proofness: no voter `i` can strictly improve the best (`max'`) element of
the choice set `F P` under their true preference `P i` by misreporting `R'`. -/
def OptimistStrategyProof [DecidableEq V] (F : (V → LinearOrder A) → Finset A)
    (hne : ∀ P, (F P).Nonempty) : Prop :=
  ∀ (P : V → LinearOrder A) (i : V) (R' : LinearOrder A),
    letI := P i
    (F (Function.update P i R')).max' (hne _) ≤ (F P).max' (hne _)

/-- Pessimist strategy-proofness: no voter `i` can strictly improve the worst (`min'`) element of
the choice set `F P` under their true preference `P i` by misreporting `R'`. -/
def PessimistStrategyProof [DecidableEq V] (F : (V → LinearOrder A) → Finset A)
    (hne : ∀ P, (F P).Nonempty) : Prop :=
  ∀ (P : V → LinearOrder A) (i : V) (R' : LinearOrder A),
    letI := P i
    (F (Function.update P i R')).min' (hne _) ≤ (F P).min' (hne _)

/-- Voter `i : V` is a **nominator** for `F` if `i`'s unique top-ranked alternative always belongs
to `F P` for every profile `P`. -/
def IsNominator [Fintype A] [Nonempty A] (F : (V → LinearOrder A) → Finset A) (i : V) : Prop :=
  ∀ P : V → LinearOrder A, topChoice (P i) ∈ F P

/-! ### Clean existential characterizations of Opt-SP and Pes-SP -/

private lemma opt_sp_iff [DecidableEq V] {F : (V → LinearOrder A) → Finset A}
    {hne : ∀ P, (F P).Nonempty} :
    OptimistStrategyProof F hne ↔
      ∀ (P : V → LinearOrder A) (i : V) (R' : LinearOrder A),
        ∀ y ∈ F (Function.update P i R'), ∃ x ∈ F P, (P i).le y x := by
  constructor
  · intro hopt P i R' y hy
    let _ := P i
    exact ⟨(F P).max' (hne P), Finset.max'_mem _ _, le_trans (Finset.le_max' _ y hy) (hopt P i R')⟩
  · intro h P i R'
    let _ := P i
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨x, hx, hle⟩ := h P i R' y hy
    exact le_trans hle (Finset.le_max' _ x hx)

private lemma pes_sp_iff [DecidableEq V] {F : (V → LinearOrder A) → Finset A}
    {hne : ∀ P, (F P).Nonempty} :
    PessimistStrategyProof F hne ↔
      ∀ (P : V → LinearOrder A) (i : V) (R' : LinearOrder A),
        ∀ x ∈ F P, ∃ y ∈ F (Function.update P i R'), (P i).le y x := by
  constructor
  · intro hpes P i R' x hx
    let _ := P i
    exact ⟨(F (Function.update P i R')).min' (hne _), Finset.min'_mem _ _,
      le_trans (hpes P i R') (Finset.min'_le _ x hx)⟩
  · intro h P i R'
    let _ := P i
    refine Finset.le_min' _ _ _ fun x hx => ?_
    obtain ⟨y, hy, hle⟩ := h P i R' x hx
    exact le_trans (Finset.min'_le _ y hy) hle

private lemma opt_sp_apply [DecidableEq V] {F : (V → LinearOrder A) → Finset A}
    {hne : ∀ P, (F P).Nonempty} (hopt : OptimistStrategyProof F hne)
    {P P' : V → LinearOrder A} {i : V} {R : LinearOrder A}
    (hPi : P i = R) (hdiff : ∀ j, j ≠ i → P' j = P j) :
    ∀ y ∈ F P', ∃ x ∈ F P, R.le y x := by
  have hP' : P' = Function.update P i (P' i) := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hdiff j hj]
  rw [hP', ← hPi]
  exact opt_sp_iff.mp hopt P i (P' i)

private lemma pes_sp_apply [DecidableEq V] {F : (V → LinearOrder A) → Finset A}
    {hne : ∀ P, (F P).Nonempty} (hpes : PessimistStrategyProof F hne)
    {P P' : V → LinearOrder A} {i : V} {R : LinearOrder A}
    (hPi : P i = R) (hdiff : ∀ j, j ≠ i → P' j = P j) :
    ∀ x ∈ F P, ∃ y ∈ F P', R.le y x := by
  have hP' : P' = Function.update P i (P' i) := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hdiff j hj]
  rw [hP', ← hPi]
  exact pes_sp_iff.mp hpes P i (P' i)

/-! ### Helper lemmas for linear orders on `A` -/

private lemma le_topChoice [Fintype A] [Nonempty A] (R : LinearOrder A) (x : A) :
    R.le x (topChoice R) := by
  let _ := R
  exact Finset.le_max' Finset.univ x (Finset.mem_univ x)

private lemma botChoice_le [Fintype A] [Nonempty A] (R : LinearOrder A) (x : A) :
    R.le (botChoice R) x := by
  let _ := R
  exact Finset.min'_le Finset.univ x (Finset.mem_univ x)

private lemma lt_topChoice_of_ne [Fintype A] [Nonempty A] {R : LinearOrder A} {x : A}
    (h : x ≠ topChoice R) : R.lt x (topChoice R) := by
  let _ := R
  exact lt_of_le_of_ne (le_topChoice R x) h

private lemma botChoice_lt_of_ne [Fintype A] [Nonempty A] {R : LinearOrder A} {x : A}
    (h : x ≠ botChoice R) : R.lt (botChoice R) x := by
  let _ := R
  exact lt_of_le_of_ne (botChoice_le R x) h.symm

set_option warn.classDefReducibility false in
/-- Build a `LinearOrder A` from an injective rank function `f : A → ℕ`. -/
private noncomputable def orderOfRank {f : A → ℕ} (hf : Function.Injective f) : LinearOrder A :=
  LinearOrder.lift' f hf

private lemma orderOfRank_lt_iff {f : A → ℕ} (hf : Function.Injective f) (x y : A) :
    (orderOfRank hf).lt x y ↔ f x < f y := Iff.rfl

private lemma topChoice_orderOfRank [Fintype A] [Nonempty A] {f : A → ℕ}
    (hf : Function.Injective f) {a : A} (ha : ∀ x : A, f x ≤ f a) :
    topChoice (orderOfRank hf) = a := by
  let _ := orderOfRank hf
  exact le_antisymm (Finset.max'_le _ _ _ fun x _ => ha x) (Finset.le_max' _ a (Finset.mem_univ a))

private lemma botChoice_orderOfRank [Fintype A] [Nonempty A] {f : A → ℕ}
    (hf : Function.Injective f) {a : A} (ha : ∀ x : A, f a ≤ f x) :
    botChoice (orderOfRank hf) = a := by
  let _ := orderOfRank hf
  exact le_antisymm (Finset.min'_le _ a (Finset.mem_univ a)) (Finset.le_min' _ _ _ fun x _ => ha x)

private noncomputable def rankTop [Fintype A] [DecidableEq A] (a : A) (x : A) : ℕ :=
  if x = a then Fintype.card A else (Fintype.equivFin A x).val

private lemma rankTop_inj [Fintype A] [DecidableEq A] (a : A) :
    Function.Injective (rankTop a) := by
  intro x y hxy
  dsimp only [rankTop] at hxy
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp only [hx, hy, ↓reduceIte] at hxy
  · exact hx.trans hy.symm
  · have := (Fintype.equivFin A y).isLt; omega
  · have := (Fintype.equivFin A x).isLt; omega
  · exact (Fintype.equivFin A).injective (Fin.ext hxy)

set_option warn.classDefReducibility false in
/-- Order with `a` at the very top. -/
private noncomputable def orderTop [Fintype A] [DecidableEq A] (a : A) : LinearOrder A :=
  orderOfRank (rankTop_inj a)

private lemma topChoice_orderTop [Fintype A] [DecidableEq A] [Nonempty A] (a : A) :
    topChoice (orderTop a) = a := by
  apply topChoice_orderOfRank
  intro x
  dsimp only [rankTop]
  simp only [↓reduceIte]
  split_ifs
  · exact le_refl _
  · exact le_of_lt (Fintype.equivFin A x).isLt

private noncomputable def rankBot [Fintype A] [DecidableEq A] (a : A) (x : A) : ℕ :=
  if x = a then 0 else (Fintype.equivFin A x).val + 1

private lemma rankBot_inj [Fintype A] [DecidableEq A] (a : A) :
    Function.Injective (rankBot a) := by
  intro x y hxy
  dsimp only [rankBot] at hxy
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp only [hx, hy, ↓reduceIte] at hxy
  · exact hx.trans hy.symm
  · omega
  · omega
  · exact (Fintype.equivFin A).injective (Fin.ext (by omega))

set_option warn.classDefReducibility false in
/-- Order with `a` at the very bottom. -/
private noncomputable def orderBot [Fintype A] [DecidableEq A] (a : A) : LinearOrder A :=
  orderOfRank (rankBot_inj a)

private lemma botChoice_orderBot [Fintype A] [DecidableEq A] [Nonempty A] (a : A) :
    botChoice (orderBot a) = a := by
  apply botChoice_orderOfRank
  intro x
  dsimp only [rankBot]
  simp only [↓reduceIte]
  split_ifs <;> omega

private noncomputable def rankTopBot [Fintype A] [DecidableEq A] (a b : A) (x : A) : ℕ :=
  if x = b then Fintype.card A + 2 else if x = a then 0 else (Fintype.equivFin A x).val + 1

private lemma rankTopBot_inj [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b) :
    Function.Injective (rankTopBot a b) := by
  intro x y hxy
  dsimp only [rankTopBot] at hxy
  have hltX := (Fintype.equivFin A x).isLt
  have hltY := (Fintype.equivFin A y).isLt
  by_cases hxb : x = b
  · by_cases hyb : y = b
    · exact hxb.trans hyb.symm
    · simp only [hxb, hyb, ↓reduceIte] at hxy; split_ifs at hxy; omega
  · by_cases hxa : x = a
    · by_cases hyb : y = b
      · simp only [hxa, hyb, hab, ↓reduceIte] at hxy; omega
      · by_cases hya : y = a
        · exact hxa.trans hya.symm
        · simp only [hxa, hyb, hya, hab, ↓reduceIte] at hxy; omega
    · by_cases hyb : y = b
      · simp only [hxb, hxa, hyb, ↓reduceIte] at hxy; omega
      · by_cases hya : y = a
        · simp only [hxb, hxa, hya, hab, ↓reduceIte] at hxy; omega
        · simp only [hxb, hxa, hyb, hya, ↓reduceIte] at hxy
          exact (Fintype.equivFin A).injective (Fin.ext (by omega))

set_option warn.classDefReducibility false in
/-- Order with `b` at the top and `a` at the bottom (`a ≠ b`). -/
private noncomputable def orderTopBot [Fintype A] [DecidableEq A]
    {a b : A} (hab : a ≠ b) : LinearOrder A :=
  orderOfRank (rankTopBot_inj hab)

private lemma topChoice_orderTopBot [Fintype A] [DecidableEq A] [Nonempty A]
    {a b : A} (hab : a ≠ b) : topChoice (orderTopBot hab) = b := by
  apply topChoice_orderOfRank
  intro x
  dsimp only [rankTopBot]
  simp only [↓reduceIte]
  split_ifs
  · exact le_refl _
  · omega
  · have := (Fintype.equivFin A x).isLt; omega

private lemma botChoice_orderTopBot [Fintype A] [DecidableEq A] [Nonempty A]
    {a b : A} (hab : a ≠ b) : botChoice (orderTopBot hab) = a := by
  apply botChoice_orderOfRank
  intro x
  dsimp only [rankTopBot]
  simp only [hab, ↓reduceIte]
  split_ifs <;> omega

private noncomputable def rankTop2 [Fintype A] [DecidableEq A] (a b : A) (x : A) : ℕ :=
  if x = a then Fintype.card A + 2 else if x = b then Fintype.card A + 1 else (Fintype.equivFin A x).val

private lemma rankTop2_inj [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b) :
    Function.Injective (rankTop2 a b) := by
  intro x y hxy
  dsimp only [rankTop2] at hxy
  have hltX := (Fintype.equivFin A x).isLt
  have hltY := (Fintype.equivFin A y).isLt
  by_cases hxa : x = a
  · by_cases hya : y = a
    · exact hxa.trans hya.symm
    · simp only [hxa, hya, ↓reduceIte] at hxy; split_ifs at hxy <;> omega
  · by_cases hxb : x = b
    · by_cases hya : y = a
      · simp only [hxb, hya, hab.symm, ↓reduceIte] at hxy; omega
      · by_cases hyb : y = b
        · exact hxb.trans hyb.symm
        · simp only [hxb, hya, hyb, hab.symm, ↓reduceIte] at hxy; omega
    · by_cases hya : y = a
      · simp only [hxa, hxb, hya, ↓reduceIte] at hxy; omega
      · by_cases hyb : y = b
        · simp only [hxa, hxb, hyb, hab.symm, ↓reduceIte] at hxy; omega
        · simp only [hxa, hxb, hya, hyb, ↓reduceIte] at hxy
          exact (Fintype.equivFin A).injective (Fin.ext hxy)

set_option warn.classDefReducibility false in
/-- Order with `a` first and `b` second (`a ≠ b`), above all other alternatives. -/
private noncomputable def orderTop2 [Fintype A] [DecidableEq A]
    {a b : A} (hab : a ≠ b) : LinearOrder A :=
  orderOfRank (rankTop2_inj hab)

private lemma topChoice_orderTop2 [Fintype A] [DecidableEq A] [Nonempty A]
    {a b : A} (hab : a ≠ b) : topChoice (orderTop2 hab) = a := by
  apply topChoice_orderOfRank
  intro x
  dsimp only [rankTop2]
  simp only [↓reduceIte]
  split_ifs
  · exact le_refl _
  · omega
  · have := (Fintype.equivFin A x).isLt; omega

private lemma orderTop2_gt_of_not_mem [Fintype A] [DecidableEq A]
    {a b x : A} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (orderTop2 hab).lt x b ∧ (orderTop2 hab).lt x a := by
  rw [orderTop2, orderOfRank_lt_iff, orderOfRank_lt_iff]
  dsimp only [rankTop2]
  have hlt := (Fintype.equivFin A x).isLt
  simp only [hxa, hxb, hab.symm, ↓reduceIte]
  exact ⟨by omega, by omega⟩

private noncomputable def rankTop3 [Fintype A] [DecidableEq A] (a b c : A) (x : A) : ℕ :=
  if x = a then Fintype.card A + 3
  else if x = b then Fintype.card A + 2
  else if x = c then Fintype.card A + 1
  else (Fintype.equivFin A x).val

private lemma rankTop3_inj [Fintype A] [DecidableEq A]
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (rankTop3 a b c) := by
  intro x y hxy
  dsimp only [rankTop3] at hxy
  have hltX := (Fintype.equivFin A x).isLt
  have hltY := (Fintype.equivFin A y).isLt
  by_cases hxa : x = a
  · by_cases hya : y = a
    · exact hxa.trans hya.symm
    · simp only [hxa, hya, ↓reduceIte] at hxy; split_ifs at hxy <;> omega
  · by_cases hxb : x = b
    · by_cases hya : y = a
      · simp only [hxb, hya, hab.symm, ↓reduceIte] at hxy; omega
      · by_cases hyb : y = b
        · exact hxb.trans hyb.symm
        · simp only [hxb, hya, hyb, hab.symm, ↓reduceIte] at hxy; split_ifs at hxy <;> omega
    · by_cases hxc : x = c
      · by_cases hya : y = a
        · simp only [hxc, hya, hac.symm, hbc.symm, ↓reduceIte] at hxy; omega
        · by_cases hyb : y = b
          · simp only [hxc, hyb, hab.symm, hac.symm, hbc.symm, ↓reduceIte] at hxy; omega
          · by_cases hyc : y = c
            · exact hxc.trans hyc.symm
            · simp only [hxc, hya, hyb, hyc, hac.symm, hbc.symm, ↓reduceIte] at hxy; omega
      · by_cases hya : y = a
        · simp only [hxa, hxb, hxc, hya, ↓reduceIte] at hxy; omega
        · by_cases hyb : y = b
          · simp only [hxa, hxb, hxc, hyb, hab.symm, ↓reduceIte] at hxy; omega
          · by_cases hyc : y = c
            · simp only [hxa, hxb, hxc, hyc, hac.symm, hbc.symm, ↓reduceIte] at hxy; omega
            · simp only [hxa, hxb, hxc, hya, hyb, hyc, ↓reduceIte] at hxy
              exact (Fintype.equivFin A).injective (Fin.ext hxy)

set_option warn.classDefReducibility false in
/-- Order with `a` first, `b` second, `c` third (for pairwise distinct `a, b, c`), above all
other alternatives. -/
private noncomputable def orderTop3 [Fintype A] [DecidableEq A]
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : LinearOrder A :=
  orderOfRank (rankTop3_inj hab hac hbc)

private lemma topChoice_orderTop3 [Fintype A] [DecidableEq A] [Nonempty A]
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    topChoice (orderTop3 hab hac hbc) = a := by
  apply topChoice_orderOfRank
  intro x
  dsimp only [rankTop3]
  simp only [↓reduceIte]
  split_ifs
  · exact le_refl _
  · omega
  · omega
  · have := (Fintype.equivFin A x).isLt; omega

private lemma orderTop3_chain [Fintype A] [DecidableEq A]
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (orderTop3 hab hac hbc).lt c b ∧ (orderTop3 hab hac hbc).lt b a := by
  rw [orderTop3, orderOfRank_lt_iff, orderOfRank_lt_iff]
  dsimp only [rankTop3]
  simp only [hab.symm, hac.symm, hbc.symm, ↓reduceIte]
  exact ⟨by omega, by omega⟩

private lemma orderTop3_gt_of_not_mem [Fintype A] [DecidableEq A]
    {a b c x : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    (orderTop3 hab hac hbc).lt x c ∧
    (orderTop3 hab hac hbc).lt x b ∧
    (orderTop3 hab hac hbc).lt x a := by
  rw [orderTop3, orderOfRank_lt_iff, orderOfRank_lt_iff, orderOfRank_lt_iff]
  dsimp only [rankTop3]
  have hlt := (Fintype.equivFin A x).isLt
  simp only [hxa, hxb, hxc, hab.symm, hac.symm, hbc.symm, ↓reduceIte]
  exact ⟨by omega, by omega, by omega⟩

/-! ### Core strategy-proofness lemmas -/

/-- **Singleton Push-Up Lemma**: if `F P = {a}` and voter `i` changes to any `R'` with
`topChoice R' = a`, then `F (Function.update P i R') = {a}`. -/
private lemma singleton_push_up [Fintype A] [Nonempty A] [DecidableEq V]
    {F : (V → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hpes : PessimistStrategyProof F hne)
    {P P' : V → LinearOrder A} {i : V} {a : A}
    (hFP : F P = {a}) (htop : topChoice (P' i) = a) (hdiff : ∀ j, j ≠ i → P' j = P j) :
    F P' = {a} := by
  let _ := P' i
  have hpes' := pes_sp_apply hpes (P := P') (P' := P) (i := i) rfl (fun j hj => (hdiff j hj).symm)
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨y, hy, hle⟩ := hpes' x hx
    rw [hFP, Finset.mem_singleton] at hy
    rw [hy] at hle
    exact le_antisymm (htop ▸ le_topChoice (P' i) x) hle
  · intro hxa
    obtain ⟨z, hz⟩ := hne P'
    obtain ⟨y, hy, hle⟩ := hpes' z hz
    rw [hFP, Finset.mem_singleton] at hy
    rw [hy] at hle
    have hza : z = a := le_antisymm (htop ▸ le_topChoice (P' i) z) hle
    exact (hxa.trans hza.symm) ▸ hz

/-- **Unanimity Lemma**: for a non-imposed pessimist-strategy-proof SCC on `Fin n`, if every
voter ranks `a` at the top, then `F P = {a}`. -/
private lemma unanimity_fin [Fintype A] [Nonempty A] {n : ℕ}
    {F : (Fin n → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hpes : PessimistStrategyProof F hne)
    {P : Fin n → LinearOrder A} {a : A} (hall : ∀ i : Fin n, topChoice (P i) = a) :
    F P = {a} := by
  obtain ⟨Q, hQ⟩ := hni a
  have hstep : ∀ k : ℕ, k ≤ n →
      F (fun i : Fin n => if i.val < k then P i else Q i) = {a} := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (fun i : Fin n => if i.val < 0 then P i else Q i) = Q := by funext i; simp
      rw [h0]; exact hQ
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      apply singleton_push_up hpes (i := idx) (ih (Nat.le_of_succ_le hk))
      · simp [idx, hall idx]
      · intro j hj
        have hne' : j.val ≠ k := fun h => hj (Fin.ext h)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hiff]
  have hfinal := hstep n (le_refl n)
  have hPn : (fun i : Fin n => if i.val < n then P i else Q i) = P := by
    funext i; simp [i.isLt]
  rwa [hPn] at hfinal

/-- **Top-Set Lemma**: if `S : Finset A` is nonempty and every voter ranks every element of `S`
strictly above every element outside `S`, then `F P ⊆ S`. -/
private lemma top_set_subset_fin [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}
    {F : (Fin n → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hpes : PessimistStrategyProof F hne)
    {S : Finset A} (hS : S.Nonempty)
    {P : Fin n → LinearOrder A}
    (htop : ∀ (i : Fin n), ∀ x ∈ S, ∀ y ∉ S, (P i).lt y x) :
    F P ⊆ S := by
  obtain ⟨a, ha⟩ := hS
  let Q : Fin n → LinearOrder A := fun _ => orderTop a
  have hQ : F Q ⊆ S := by
    rw [unanimity_fin hni hpes (fun _ => topChoice_orderTop a)]
    exact Finset.singleton_subset_iff.mpr ha
  have hstep : ∀ k : ℕ, k ≤ n →
      F (fun i : Fin n => if i.val < k then P i else Q i) ⊆ S := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (fun i : Fin n => if i.val < 0 then P i else Q i) = Q := by funext i; simp
      rw [h0]; exact hQ
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      let Pk : Fin n → LinearOrder A := fun i => if i.val < k then P i else Q i
      let Pk1 : Fin n → LinearOrder A := fun i => if i.val < k + 1 then P i else Q i
      have hsub_k : F Pk ⊆ S := ih (Nat.le_of_succ_le hk)
      have hpes' := pes_sp_apply hpes (P := Pk1) (P' := Pk) (i := idx) (R := P idx)
        (by simp [Pk1, idx])
        (fun j hj => by
          have hne' : j.val ≠ k := fun h => hj (Fin.ext h)
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          simp [Pk, Pk1, hiff])
      intro y hy
      by_contra hyS
      obtain ⟨x, hx, hle⟩ := hpes' y hy
      have hlt : (P idx).lt y x := htop idx x (hsub_k hx) y hyS
      let _ := P idx
      exact not_lt_of_ge hle hlt
  have hfinal := hstep n (le_refl n)
  have hPn : (fun i : Fin n => if i.val < n then P i else Q i) = P := by
    funext i; simp [i.isLt]
  rwa [hPn] at hfinal

/-- **Magic Nominator Lemma (Top-Exclusion Invariance)**: if voter `i` has `topChoice (P i) = a`
and `a ∉ F P`, then `a ∉ F P'` for EVERY profile `P'` agreeing with `P` outside `i`. -/
private lemma not_mem_of_top_not_mem [Fintype A] [Nonempty A] [DecidableEq V]
    {F : (V → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hopt : OptimistStrategyProof F hne)
    {P P' : V → LinearOrder A} {i : V} {a : A}
    (htop : topChoice (P i) = a) (hnot : a ∉ F P) (hdiff : ∀ j, j ≠ i → P' j = P j) :
    a ∉ F P' := by
  intro hmem
  obtain ⟨x, hx, hle⟩ := opt_sp_apply hopt (i := i) rfl hdiff a hmem
  have hxa : x ≠ a := fun h => hnot (h ▸ hx)
  let _ := P i
  have hlt : x < a := htop ▸ lt_topChoice_of_ne (htop.symm ▸ hxa)
  exact not_lt_of_ge hle hlt

/-- **Bottom-Push Exclusion Lemma**: if `a ∉ F P` and `botChoice (P' i) = a` (with `P'` agreeing
with `P` outside `i`), then `a ∉ F P'`. -/
private lemma not_mem_of_bot_push [Fintype A] [Nonempty A] [DecidableEq V]
    {F : (V → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hpes : PessimistStrategyProof F hne)
    {P P' : V → LinearOrder A} {i : V} {a : A}
    (hnot : a ∉ F P) (hbot : botChoice (P' i) = a) (hdiff : ∀ j, j ≠ i → P' j = P j) :
    a ∉ F P' := by
  intro hmem
  obtain ⟨x, hx, hle⟩ := pes_sp_apply hpes (P := P') (P' := P) (i := i) rfl
    (fun j hj => (hdiff j hj).symm) a hmem
  have hxa : x ≠ a := fun h => hnot (h ▸ hx)
  let _ := P' i
  have hlt : a < x := hbot ▸ botChoice_lt_of_ne (hbot.symm ▸ hxa)
  exact not_lt_of_ge hle hlt

/-- **Non-Nominator Bottom Characterization**: if voter `i` fails to nominate `a` at some profile,
then `a ∉ F Q` for EVERY profile `Q` in which every voter `j ≠ i` puts `a` at the bottom. -/
private lemma not_mem_of_all_others_bot [Fintype A] [Nonempty A] {n : ℕ}
    {F : (Fin n → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hopt : OptimistStrategyProof F hne) (hpes : PessimistStrategyProof F hne)
    {i : Fin n} {a : A}
    (hfail : ∃ P : Fin n → LinearOrder A, topChoice (P i) = a ∧ a ∉ F P)
    {Q : Fin n → LinearOrder A} (hbot : ∀ j : Fin n, j ≠ i → botChoice (Q j) = a) :
    a ∉ F Q := by
  obtain ⟨P, htopP, hnotP⟩ := hfail
  have hstep : ∀ k : ℕ, k ≤ n →
      a ∉ F (fun j : Fin n => if j = i then P i else if j.val < k then Q j else P j) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (fun j : Fin n => if j = i then P i else if j.val < 0 then Q j else P j) = P := by
        funext j; by_cases h : j = i <;> simp [h]
      rw [h0]; exact hnotP
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      by_cases hidx : idx = i
      · have heq : (fun j : Fin n => if j = i then P i else if j.val < k + 1 then Q j else P j) =
            (fun j : Fin n => if j = i then P i else if j.val < k then Q j else P j) := by
          funext j
          by_cases hj : j = i
          · simp [hj]
          · have hne' : j.val ≠ k := fun h => hj (by rw [← hidx]; exact Fin.ext h)
            have hiff : j.val < k + 1 ↔ j.val < k := by omega
            simp [hj, hiff]
        rw [heq]; exact ih (Nat.le_of_succ_le hk)
      · apply not_mem_of_bot_push hpes (i := idx) (ih (Nat.le_of_succ_le hk))
        · simp [hidx, idx, hbot idx hidx]
        · intro j hj
          by_cases hji : j = i
          · simp [hji]
          · have hne' : j.val ≠ k := fun h => hj (Fin.ext h)
            have hiff : j.val < k + 1 ↔ j.val < k := by omega
            simp [hji, hiff]
  have hfinal := hstep n (le_refl n)
  have hQ' : (fun j : Fin n => if j = i then P i else Q j) =
      (fun j : Fin n => if j = i then P i else if j.val < n then Q j else P j) := by
    funext j; simp [j.isLt]
  rw [← hQ'] at hfinal
  apply not_mem_of_top_not_mem hopt (P := fun j => if j = i then P i else Q j) (i := i)
    (by simpa using htopP) hfinal
  intro j hj; simp [hj]

/-! ### 2-voter Failure-Transfer Lemmas and 2-voter Duggan–Schwartz Theorem -/

set_option warn.classDefReducibility false in
private def prof2 (R₀ R₁ : LinearOrder A) : Fin 2 → LinearOrder A :=
  fun i => if i = 0 then R₀ else R₁

/-- In a 2-voter SCC, if voter `0` fails to nominate `a`, then for every `x ≠ a`,
`F (orderTop2 a x, orderTop2 x a) = {x}`. -/
private lemma two_voter_failure_pair [Fintype A] [DecidableEq A] [Nonempty A]
    {F : (Fin 2 → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne) (hpes : PessimistStrategyProof F hne)
    {a x : A} (hax : a ≠ x)
    (hfail : ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = a ∧ a ∉ F P) :
    F (prof2 (orderTop2 hax) (orderTop2 hax.symm)) = {x} := by
  have hnot_a : a ∉ F (prof2 (orderTop2 hax) (orderTopBot hax)) := by
    apply not_mem_of_all_others_bot hopt hpes hfail
    intro j hj
    have hj1 : j = 1 := by fin_cases j; exact absurd rfl hj; rfl
    subst hj1
    exact botChoice_orderTopBot hax
  have hunan : F (prof2 (orderTop2 hax.symm) (orderTopBot hax)) = {x} := by
    apply unanimity_fin hni hpes
    intro i; fin_cases i
    · exact topChoice_orderTop2 hax.symm
    · exact topChoice_orderTopBot hax
  have hmid : F (prof2 (orderTop2 hax) (orderTopBot hax)) = {x} := by
    have hp := pes_sp_apply hpes
      (P := prof2 (orderTop2 hax) (orderTopBot hax))
      (P' := prof2 (orderTop2 hax.symm) (orderTopBot hax))
      (i := 0) (R := orderTop2 hax) rfl (fun j hj => by fin_cases j; exact absurd rfl hj; rfl)
    let _ := orderTop2 hax
    have hall_x : ∀ y ∈ F (prof2 (orderTop2 hax) (orderTopBot hax)), y = x := by
      intro y hy
      have hya : y ≠ a := fun h => hnot_a (h ▸ hy)
      by_contra hyx
      obtain ⟨z, hz, hle⟩ := hp y hy
      rw [hunan, Finset.mem_singleton] at hz
      rw [hz] at hle
      exact not_lt_of_ge hle (orderTop2_gt_of_not_mem hax hya hyx).1
    ext y
    rw [Finset.mem_singleton]
    refine ⟨hall_x y, fun hy => ?_⟩
    obtain ⟨z, hz⟩ := hne (prof2 (orderTop2 hax) (orderTopBot hax))
    exact (hy.trans (hall_x z hz).symm) ▸ hz
  apply singleton_push_up hpes (P := prof2 (orderTop2 hax) (orderTopBot hax))
    (P' := prof2 (orderTop2 hax) (orderTop2 hax.symm)) (i := 1) hmid (topChoice_orderTop2 hax.symm)
  intro j hj; fin_cases j; rfl; exact absurd rfl hj

/-- In a 2-voter SCC, if voter `0` fails to nominate `a`, then for any distinct `b, c ∈ A \ {a}`,
`F (orderTop3 a b c, orderTop3 c a b) = {c}` and `F (orderTop3 b c a, orderTop3 c b a) = {c}`. -/
private lemma two_voter_failure_transfer [Fintype A] [DecidableEq A] [Nonempty A]
    {F : (Fin 2 → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne) (hpes : PessimistStrategyProof F hne)
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfail : ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = a ∧ a ∉ F P) :
    F (prof2 (orderTop3 hab hac hbc) (orderTop3 hac.symm hbc.symm hab)) = {c} ∧
    F (prof2 (orderTop3 hbc hab.symm hac.symm) (orderTop3 hbc.symm hac.symm hab.symm)) = {c} := by
  let R_abc := orderTop3 hab hac hbc
  let R_acb := orderTop3 hac hab hbc.symm
  let R_bac := orderTop3 hab.symm hbc hac
  let R_bca := orderTop3 hbc hab.symm hac.symm
  let R_cab := orderTop3 hac.symm hbc.symm hab
  let R_cba := orderTop3 hbc.symm hac.symm hab.symm
  have hpair : F (prof2 (orderTop2 hac) (orderTop2 hac.symm)) = {c} :=
    two_voter_failure_pair hni hopt hpes hac hfail
  have h1 : F (prof2 (orderTop2 hac) R_cab) = {c} :=
    singleton_push_up hpes (i := 1) hpair (topChoice_orderTop3 hac.symm hbc.symm hab)
      (fun j hj => by fin_cases j; rfl; exact absurd rfl hj)
  have hnot_a : a ∉ F (prof2 R_abc R_cab) :=
    not_mem_of_top_not_mem hopt (P := prof2 (orderTop2 hac) R_cab) (P' := prof2 R_abc R_cab)
      (i := 0) (a := a)
      (topChoice_orderTop2 hac) (by rw [h1]; simp [hac])
      (fun j hj => by fin_cases j; exact absurd rfl hj; rfl)
  have hunan_a : F (prof2 R_abc R_acb) = {a} := by
    apply unanimity_fin hni hpes
    intro i; fin_cases i
    · exact topChoice_orderTop3 hab hac hbc
    · exact topChoice_orderTop3 hac hab hbc.symm
  have hstep1 : F (prof2 R_abc R_cab) = {c} := by
    have hp := pes_sp_apply hpes (P := prof2 R_abc R_cab) (P' := prof2 R_abc R_acb) (i := 1)
      (R := R_cab) rfl (fun j hj => by fin_cases j; rfl; exact absurd rfl hj)
    let _ := R_cab
    have hall_c : ∀ y ∈ F (prof2 R_abc R_cab), y = c := by
      intro y hy
      have hya : y ≠ a := fun h => hnot_a (h ▸ hy)
      by_contra hyc
      obtain ⟨z, hz, hle⟩ := hp y hy
      rw [hunan_a, Finset.mem_singleton] at hz
      rw [hz] at hle
      have hlt : y < a := by
        by_cases hyb : y = b
        · subst hyb; exact (orderTop3_chain hac.symm hbc.symm hab).1
        · exact (orderTop3_gt_of_not_mem hac.symm hbc.symm hab hyc hya hyb).2.1
      exact not_lt_of_ge hle hlt
    ext y
    rw [Finset.mem_singleton]
    refine ⟨hall_c y, fun hy => ?_⟩
    obtain ⟨z, hz⟩ := hne (prof2 R_abc R_cab)
    have hzc : z = c := hall_c z hz
    rw [hy, ← hzc]; exact hz
  have hstep2 : F (prof2 R_bac R_cab) = {c} := by
    have hsub3 : F (prof2 R_bac R_cab) ⊆ {a, b, c} := by
      apply top_set_subset_fin hni hpes ⟨a, by simp⟩
      intro i x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
      fin_cases i
      · have hgt := orderTop3_gt_of_not_mem hab.symm hbc hac hy.2.1 hy.1 hy.2.2
        rcases hx with rfl | rfl | rfl; exact hgt.2.1; exact hgt.2.2; exact hgt.1
      · have hgt := orderTop3_gt_of_not_mem hac.symm hbc.symm hab hy.2.2 hy.1 hy.2.1
        rcases hx with rfl | rfl | rfl; exact hgt.2.1; exact hgt.1; exact hgt.2.2
    have ho := opt_sp_apply hopt (P := prof2 R_abc R_cab) (P' := prof2 R_bac R_cab) (i := 0)
      (R := R_abc) rfl (fun j hj => by fin_cases j; exact absurd rfl hj; rfl)
    let _ := R_abc
    have hchain := orderTop3_chain hab hac hbc
    have hall_c : ∀ y ∈ F (prof2 R_bac R_cab), y = c := by
      intro y hy
      obtain ⟨z, hz, hle⟩ := ho y hy
      rw [hstep1, Finset.mem_singleton] at hz
      rw [hz] at hle
      have hy3 := hsub3 hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
      rcases hy3 with rfl | rfl | rfl
      · exact absurd (lt_trans hchain.1 hchain.2) (not_lt_of_ge hle)
      · exact absurd hchain.1 (not_lt_of_ge hle)
      · rfl
    ext y
    rw [Finset.mem_singleton]
    refine ⟨hall_c y, fun hy => ?_⟩
    obtain ⟨z, hz⟩ := hne (prof2 R_bac R_cab)
    have hzc : z = c := hall_c z hz
    rw [hy, ← hzc]; exact hz
  have hstep3 : F (prof2 R_bac R_cba) = {c} :=
    singleton_push_up hpes (i := 1) hstep2 (topChoice_orderTop3 hbc.symm hac.symm hab.symm)
      (fun j hj => by fin_cases j; rfl; exact absurd rfl hj)
  have hnot_b : b ∉ F (prof2 R_bca R_cba) :=
    not_mem_of_top_not_mem hopt (P := prof2 R_bac R_cba) (P' := prof2 R_bca R_cba)
      (i := 0) (a := b)
      (topChoice_orderTop3 hab.symm hbc hac) (by rw [hstep3]; simp [hbc])
      (fun j hj => by fin_cases j; exact absurd rfl hj; rfl)
  have hsub2 : F (prof2 R_bca R_cba) ⊆ {b, c} := by
    apply top_set_subset_fin hni hpes ⟨b, by simp⟩
    intro i x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
    fin_cases i
    · let _ := R_bca
      rcases hx with rfl | rfl
      · by_cases hya : y = a
        · subst hya
          exact lt_trans (orderTop3_chain hbc hab.symm hac.symm).1
            (orderTop3_chain hbc hab.symm hac.symm).2
        · exact (orderTop3_gt_of_not_mem hbc hab.symm hac.symm hy.1 hy.2 hya).2.2
      · by_cases hya : y = a
        · subst hya; exact (orderTop3_chain hbc hab.symm hac.symm).1
        · exact (orderTop3_gt_of_not_mem hbc hab.symm hac.symm hy.1 hy.2 hya).2.1
    · let _ := R_cba
      rcases hx with rfl | rfl
      · by_cases hya : y = a
        · subst hya; exact (orderTop3_chain hbc.symm hac.symm hab.symm).1
        · exact (orderTop3_gt_of_not_mem hbc.symm hac.symm hab.symm hy.2 hy.1 hya).2.1
      · by_cases hya : y = a
        · subst hya
          exact lt_trans (orderTop3_chain hbc.symm hac.symm hab.symm).1
            (orderTop3_chain hbc.symm hac.symm hab.symm).2
        · exact (orderTop3_gt_of_not_mem hbc.symm hac.symm hab.symm hy.2 hy.1 hya).2.2
  have hstep4 : F (prof2 R_bca R_cba) = {c} := by
    have hall_c : ∀ y ∈ F (prof2 R_bca R_cba), y = c := by
      intro y hy
      have hy2 := hsub2 hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
      rcases hy2 with rfl | rfl
      · exact absurd hy hnot_b
      · rfl
    ext y
    rw [Finset.mem_singleton]
    refine ⟨hall_c y, fun hy => ?_⟩
    obtain ⟨z, hz⟩ := hne (prof2 R_bca R_cba)
    have hzc : z = c := hall_c z hz
    rw [hy, ← hzc]; exact hz
  exact ⟨hstep1, hstep4⟩

/-- In a 2-voter SCC with `3 ≤ Fintype.card A`, if voter `0` fails to nominate SOME alternative `a`,
then voter `0` fails to nominate EVERY alternative `x : A`. -/
private lemma two_voter_failure_all [Fintype A] [DecidableEq A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A)
    {F : (Fin 2 → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne) (hpes : PessimistStrategyProof F hne)
    {a : A} (hfail : ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = a ∧ a ∉ F P) :
    ∀ x : A, ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = x ∧ x ∉ F P := by
  intro x
  by_cases hxa : x = a
  · subst hxa; exact hfail
  · have hex : ∃ c : A, c ≠ a ∧ c ≠ x := by
      have hlt : ({a, x} : Finset A).card < (Finset.univ : Finset A).card := by
        rw [Finset.card_univ, Finset.card_pair (Ne.symm hxa)]; omega
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact ⟨c, hc.1, hc.2⟩
    obtain ⟨c, hca, hcx⟩ := hex
    have htr := (two_voter_failure_transfer hni hopt hpes (Ne.symm hxa) hca.symm hcx.symm hfail).2
    refine ⟨prof2 (orderTop3 hcx.symm hxa hca) (orderTop3 hcx hca hxa), ?_, ?_⟩
    · simp [prof2, topChoice_orderTop3]
    · rw [htr]; simp [hcx.symm]

/-- **2-voter Duggan–Schwartz Theorem**: every nonempty, non-imposed, optimist- and
pessimist-strategy-proof SCC on 2 voters and `≥ 3` alternatives has a nominator. -/
private lemma duggan_schwartz_two [Fintype A] [DecidableEq A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A)
    {F : (Fin 2 → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne) (hpes : PessimistStrategyProof F hne) :
    ∃ i : Fin 2, IsNominator F i := by
  by_contra hno
  push Not at hno
  have hfail0 : ∃ a : A, ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = a ∧ a ∉ F P := by
    have h0 := hno 0
    unfold IsNominator at h0; push Not at h0
    obtain ⟨P, hP⟩ := h0
    exact ⟨topChoice (P 0), P, rfl, hP⟩
  have hfail1 : ∃ b : A, ∃ P : Fin 2 → LinearOrder A, topChoice (P 1) = b ∧ b ∉ F P := by
    have h1 := hno 1
    unfold IsNominator at h1; push Not at h1
    obtain ⟨P, hP⟩ := h1
    exact ⟨topChoice (P 1), P, rfl, hP⟩
  let swap (P : Fin 2 → LinearOrder A) : Fin 2 → LinearOrder A := fun i => if i = 0 then P 1 else P 0
  let F' : (Fin 2 → LinearOrder A) → Finset A := fun P => F (swap P)
  have hne' : ∀ P, (F' P).Nonempty := fun P => hne (swap P)
  have hswap_inv : ∀ P, swap (swap P) = P := fun P => by
    funext i; fin_cases i <;> simp [swap]
  have hni' : NonImposed F' := fun a => by
    obtain ⟨P, hP⟩ := hni a
    exact ⟨swap P, by dsimp only [F']; rw [hswap_inv]; exact hP⟩
  have hopt' : OptimistStrategyProof F' hne' := opt_sp_iff.mpr fun P i R' y hy => by
    fin_cases i
    · exact opt_sp_apply hopt (P := swap P) (P' := swap (Function.update P 0 R')) (i := 1)
        (R := P 0) rfl (fun j hj => by fin_cases j; rfl; exact absurd rfl hj) y hy
    · exact opt_sp_apply hopt (P := swap P) (P' := swap (Function.update P 1 R')) (i := 0)
        (R := P 1) rfl (fun j hj => by fin_cases j; exact absurd rfl hj; rfl) y hy
  have hpes' : PessimistStrategyProof F' hne' := pes_sp_iff.mpr fun P i R' x hx => by
    fin_cases i
    · exact pes_sp_apply hpes (P := swap P) (P' := swap (Function.update P 0 R')) (i := 1)
        (R := P 0) rfl (fun j hj => by fin_cases j; rfl; exact absurd rfl hj) x hx
    · exact pes_sp_apply hpes (P := swap P) (P' := swap (Function.update P 1 R')) (i := 0)
        (R := P 1) rfl (fun j hj => by fin_cases j; exact absurd rfl hj; rfl) x hx
  obtain ⟨a, hfa⟩ := hfail0
  obtain ⟨b, P1, htop1, hnot1⟩ := hfail1
  have hfail1' : ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = b ∧ b ∉ F' P :=
    ⟨swap P1, by simp [swap, htop1], by dsimp only [F']; rw [hswap_inv]; exact hnot1⟩
  have hall0 := two_voter_failure_all hcard hni hopt hpes hfa
  have hall1 := two_voter_failure_all hcard hni' hopt' hpes' hfail1'
  have hex : ∃ x y : A, x ≠ y := by
    have hlt : (1 : ℕ) < (Finset.univ : Finset A).card := by rw [Finset.card_univ]; omega
    obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hlt
    exact ⟨x, y, hxy⟩
  obtain ⟨x, y, hxy⟩ := hex
  have h0 := two_voter_failure_pair hni hopt hpes hxy (hall0 x)
  have h1 := two_voter_failure_pair hni' hopt' hpes' hxy.symm (hall1 y)
  have hswap_prof : swap (prof2 (orderTop2 hxy.symm) (orderTop2 hxy)) =
      prof2 (orderTop2 hxy) (orderTop2 hxy.symm) := by
    funext i; fin_cases i <;> simp [swap, prof2]
  dsimp only [F'] at h1
  rw [hswap_prof, h0] at h1
  exact hxy (Finset.singleton_injective h1).symm

/-! ### Merging coalitions and lifting to `n` voters -/

/-- Pullback of an SCC along a voter-merging map `φ : Fin n → Fin m`. -/
private def mergeSCC {n m : ℕ} (F : (Fin n → LinearOrder A) → Finset A) (φ : Fin n → Fin m) :
    (Fin m → LinearOrder A) → Finset A :=
  fun Q => F (Q ∘ φ)

private lemma mergeSCC_opt [Fintype A] [Nonempty A] {n m : ℕ}
    {F : (Fin n → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hopt : OptimistStrategyProof F hne) (φ : Fin n → Fin m) :
    OptimistStrategyProof (mergeSCC F φ) (fun Q => hne (Q ∘ φ)) := by
  apply opt_sp_iff.mpr
  intro Q j R'
  let _ := Q j
  have hstep : ∀ k : ℕ, k ≤ n →
      ∀ y ∈ F (fun i : Fin n => if i.val < k ∧ φ i = j then R' else Q (φ i)),
        ∃ x ∈ F (Q ∘ φ), (Q j).le y x := by
    intro k hk
    induction k with
    | zero =>
      intro y hy
      have h0 : (fun i : Fin n => if i.val < 0 ∧ φ i = j then R' else Q (φ i)) = Q ∘ φ := by
        funext i; simp
      rw [h0] at hy
      exact ⟨y, hy, le_refl y⟩
    | succ k ih =>
      intro y hy
      let idx : Fin n := ⟨k, hk⟩
      by_cases hφ : φ idx = j
      · obtain ⟨z, hz, hle1⟩ := opt_sp_apply hopt
          (P := fun i : Fin n => if i.val < k ∧ φ i = j then R' else Q (φ i))
          (P' := fun i : Fin n => if i.val < k + 1 ∧ φ i = j then R' else Q (φ i))
          (i := idx) (R := Q j)
          (by simp [idx, hφ])
          (fun i hi => by
            have hne' : i.val ≠ k := fun h => hi (Fin.ext h)
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            simp [hiff]) y hy
        obtain ⟨x, hx, hle2⟩ := ih (Nat.le_of_succ_le hk) z hz
        exact ⟨x, hx, le_trans hle1 hle2⟩
      · have heq : (fun i : Fin n => if i.val < k + 1 ∧ φ i = j then R' else Q (φ i)) =
            (fun i : Fin n => if i.val < k ∧ φ i = j then R' else Q (φ i)) := by
          funext i
          by_cases hi : i = idx
          · subst hi; simp [hφ]
          · have hne' : i.val ≠ k := fun h => hi (Fin.ext h)
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            simp [hiff]
        rw [heq] at hy
        exact ih (Nat.le_of_succ_le hk) y hy
  have hfinal := hstep n (le_refl n)
  have heq : (fun i : Fin n => if i.val < n ∧ φ i = j then R' else Q (φ i)) =
      (Function.update Q j R') ∘ φ := by
    funext i
    by_cases hφ : φ i = j
    · simp [hφ, i.isLt]
    · simp [hφ]
  rw [heq] at hfinal
  exact hfinal

private lemma mergeSCC_pes [Fintype A] [Nonempty A] {n m : ℕ}
    {F : (Fin n → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hpes : PessimistStrategyProof F hne) (φ : Fin n → Fin m) :
    PessimistStrategyProof (mergeSCC F φ) (fun Q => hne (Q ∘ φ)) := by
  apply pes_sp_iff.mpr
  intro Q j R'
  let _ := Q j
  have hstep : ∀ k : ℕ, k ≤ n →
      ∀ x ∈ F (Q ∘ φ),
        ∃ y ∈ F (fun i : Fin n => if i.val < k ∧ φ i = j then R' else Q (φ i)),
          (Q j).le y x := by
    intro k hk
    induction k with
    | zero =>
      intro x hx
      have h0 : (fun i : Fin n => if i.val < 0 ∧ φ i = j then R' else Q (φ i)) = Q ∘ φ := by
        funext i; simp
      rw [h0]
      exact ⟨x, hx, le_refl x⟩
    | succ k ih =>
      intro x hx
      obtain ⟨z, hz, hle1⟩ := ih (Nat.le_of_succ_le hk) x hx
      let idx : Fin n := ⟨k, hk⟩
      by_cases hφ : φ idx = j
      · obtain ⟨y, hy, hle2⟩ := pes_sp_apply hpes
          (P := fun i : Fin n => if i.val < k ∧ φ i = j then R' else Q (φ i))
          (P' := fun i : Fin n => if i.val < k + 1 ∧ φ i = j then R' else Q (φ i))
          (i := idx) (R := Q j)
          (by simp [idx, hφ])
          (fun i hi => by
            have hne' : i.val ≠ k := fun h => hi (Fin.ext h)
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            simp [hiff]) z hz
        exact ⟨y, hy, le_trans hle2 hle1⟩
      · have heq : (fun i : Fin n => if i.val < k + 1 ∧ φ i = j then R' else Q (φ i)) =
            (fun i : Fin n => if i.val < k ∧ φ i = j then R' else Q (φ i)) := by
          funext i
          by_cases hi : i = idx
          · subst hi; simp [hφ]
          · have hne' : i.val ≠ k := fun h => hi (Fin.ext h)
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            simp [hiff]
        rw [heq]
        exact ⟨z, hz, hle1⟩
  have hfinal := hstep n (le_refl n)
  have heq : (fun i : Fin n => if i.val < n ∧ φ i = j then R' else Q (φ i)) =
      (Function.update Q j R') ∘ φ := by
    funext i
    by_cases hφ : φ i = j
    · simp [hφ, i.isLt]
    · simp [hφ]
  rw [heq] at hfinal
  exact hfinal

private lemma mergeSCC_nonImposed [Fintype A] [DecidableEq A] [Nonempty A] {n m : ℕ}
    {F : (Fin n → LinearOrder A) → Finset A} {hne : ∀ P, (F P).Nonempty}
    (hni : NonImposed F) (hpes : PessimistStrategyProof F hne) (φ : Fin n → Fin m) :
    NonImposed (mergeSCC F φ) := by
  intro a
  refine ⟨fun _ => orderTop a, ?_⟩
  exact unanimity_fin hni hpes (fun _ => topChoice_orderTop a)

/-- **Duggan–Schwartz Theorem (`Fin n` voters)**:
For `n ≥ 1` voters and `≥ 3` alternatives, every nonempty, non-imposed, optimist- and
pessimist-strategy-proof social choice correspondence has a nominator. -/
theorem duggan_schwartz_fin [Fintype A] [DecidableEq A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A) {n : ℕ} (hn : 1 ≤ n)
    (F : (Fin n → LinearOrder A) → Finset A) (hne : ∀ P, (F P).Nonempty)
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne)
    (hpes : PessimistStrategyProof F hne) :
    ∃ i : Fin n, IsNominator F i := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, fun P => ?_⟩
      have hu : F P = {topChoice (P 0)} :=
        unanimity_fin hni hpes (fun i => by fin_cases i; rfl)
      rw [hu]; exact Finset.mem_singleton_self _
    · by_cases hm1 : m = 1
      · subst hm1
        exact duggan_schwartz_two hcard hni hopt hpes
      · have hm_ge2 : 2 ≤ m := by omega
        by_contra hno
        push Not at hno
        let φ : Fin (m + 1) → Fin m := fun i =>
          if h : i.val = 0 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩
        have hG_nom := ih (by omega) (mergeSCC F φ) (fun Q => hne (Q ∘ φ))
          (mergeSCC_nonImposed hni hpes φ) (mergeSCC_opt hopt φ) (mergeSCC_pes hpes φ)
        obtain ⟨j, hj⟩ := hG_nom
        by_cases hj0 : j.val = 0
        · -- Case 1: {0, 1} is a nominator coalition: P 0 = P 1 → topChoice (P 0) ∈ F P
          have h01 : ∀ (P : Fin (m + 1) → LinearOrder A),
              P ⟨0, by omega⟩ = P ⟨1, by omega⟩ → topChoice (P ⟨0, by omega⟩) ∈ F P := by
            intro P hP01
            let Q : Fin m → LinearOrder A := fun t =>
              if h : t.val = 0 then P ⟨0, by omega⟩ else P ⟨t.val + 1, by omega⟩
            have hcomp : Q ∘ φ = P := by
              funext i
              dsimp only [Function.comp_apply, φ, Q]
              by_cases hi0 : i.val = 0
              · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
                simp only [↓reduceDIte, hi]
              · by_cases hi1 : i.val = 1
                · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
                  have hsub0 : i.val - 1 = 0 := by omega
                  simp only [hi0, hsub0, ↓reduceDIte]
                  rw [hi]; exact hP01
                · have hne0 : ¬ i.val - 1 = 0 := by omega
                  have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i :=
                    Fin.ext (by dsimp only; omega)
                  simp only [hi0, hne0, ↓reduceDIte, heq]
            have hmem := hj Q
            have hQj : Q j = P ⟨0, by omega⟩ := by simp [Q, hj0]
            dsimp only [mergeSCC] at hmem
            rwa [hcomp, hQj] at hmem
          have hex3 : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
            have hlt1 : (1 : ℕ) < (Finset.univ : Finset A).card := by rw [Finset.card_univ]; omega
            obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hlt1
            have hlt2 : ({a, b} : Finset A).card < (Finset.univ : Finset A).card := by
              rw [Finset.card_univ, Finset.card_pair hab]; omega
            obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            exact ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2⟩
          obtain ⟨a, b, c, hab, hac, hbc⟩ := hex3
          let φ₀ : Fin (m + 1) → Fin 2 := fun i => if i.val = 0 then 0 else 1
          let φ₁ : Fin (m + 1) → Fin 2 := fun i => if i.val = 1 then 0 else 1
          let H₀ := mergeSCC F φ₀
          let H₁ := mergeSCC F φ₁
          have hfail_v : ∀ v : Fin (m + 1), ∃ x : A, ∃ P, topChoice (P v) = x ∧ x ∉ F P := by
            intro v
            have hv := hno v
            unfold IsNominator at hv; push Not at hv
            obtain ⟨P, hP⟩ := hv
            exact ⟨topChoice (P v), P, rfl, hP⟩
          have hfail_H0 : ∀ x : A, ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = x ∧ x ∉ H₀ P := by
            obtain ⟨a₀, P₀, htop₀, hnot₀⟩ := hfail_v ⟨0, by omega⟩
            refine two_voter_failure_all hcard (mergeSCC_nonImposed hni hpes φ₀)
              (mergeSCC_opt hopt φ₀) (mergeSCC_pes hpes φ₀) (a := a₀) ?_
            refine ⟨prof2 (orderTop a₀) (orderBot a₀), by exact topChoice_orderTop a₀, ?_⟩
            apply not_mem_of_all_others_bot hopt hpes ⟨P₀, htop₀, hnot₀⟩
            intro k hk
            have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            change botChoice (prof2 (orderTop a₀) (orderBot a₀) (φ₀ k)) = a₀
            simp only [φ₀, hk0, ↓reduceIte, prof2, h10, botChoice_orderBot]
          have hfail_H1 : ∀ x : A, ∃ P : Fin 2 → LinearOrder A, topChoice (P 0) = x ∧ x ∉ H₁ P := by
            obtain ⟨a₁, P₁, htop₁, hnot₁⟩ := hfail_v ⟨1, by omega⟩
            refine two_voter_failure_all hcard (mergeSCC_nonImposed hni hpes φ₁)
              (mergeSCC_opt hopt φ₁) (mergeSCC_pes hpes φ₁) (a := a₁) ?_
            refine ⟨prof2 (orderTop a₁) (orderBot a₁), by exact topChoice_orderTop a₁, ?_⟩
            apply not_mem_of_all_others_bot hopt hpes ⟨P₁, htop₁, hnot₁⟩
            intro k hk
            have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            change botChoice (prof2 (orderTop a₁) (orderBot a₁) (φ₁ k)) = a₁
            simp only [φ₁, hk1, ↓reduceIte, prof2, h10, botChoice_orderBot]
          let R_bca := orderTop3 hbc hab.symm hac.symm
          let R_cab := orderTop3 hac.symm hbc.symm hab
          let R_abc := orderTop3 hab hac hbc
          have hH0_not_b : b ∉ H₀ (prof2 R_bca R_abc) := by
            have hpair := two_voter_failure_pair (mergeSCC_nonImposed hni hpes φ₀)
              (mergeSCC_opt hopt φ₀) (mergeSCC_pes hpes φ₀) hab.symm (hfail_H0 b)
            have hpush : H₀ (prof2 (orderTop2 hab.symm) R_abc) = {a} :=
              singleton_push_up (mergeSCC_pes hpes φ₀) (i := 1) hpair
                (topChoice_orderTop3 hab hac hbc)
                (fun j hj => by fin_cases j; rfl; exact absurd rfl hj)
            exact not_mem_of_top_not_mem (mergeSCC_opt hopt φ₀)
              (P := prof2 (orderTop2 hab.symm) R_abc) (P' := prof2 R_bca R_abc) (i := 0) (a := b)
              (topChoice_orderTop2 hab.symm)
              (by change b ∉ H₀ (prof2 (orderTop2 hab.symm) R_abc); rw [hpush]; simp [hab.symm])
              (fun j hj => by fin_cases j; exact absurd rfl hj; rfl)
          have hH1_not_c : c ∉ H₁ (prof2 R_cab R_bca) := by
            have hpair := two_voter_failure_pair (mergeSCC_nonImposed hni hpes φ₁)
              (mergeSCC_opt hopt φ₁) (mergeSCC_pes hpes φ₁) hbc.symm (hfail_H1 c)
            have hpush : H₁ (prof2 (orderTop2 hbc.symm) R_bca) = {b} :=
              singleton_push_up (mergeSCC_pes hpes φ₁) (i := 1) hpair
                (topChoice_orderTop3 hbc hab.symm hac.symm)
                (fun j hj => by fin_cases j; rfl; exact absurd rfl hj)
            exact not_mem_of_top_not_mem (mergeSCC_opt hopt φ₁)
              (P := prof2 (orderTop2 hbc.symm) R_bca) (P' := prof2 R_cab R_bca) (i := 0) (a := c)
              (topChoice_orderTop2 hbc.symm)
              (by change c ∉ H₁ (prof2 (orderTop2 hbc.symm) R_bca); rw [hpush]; simp [hbc.symm])
              (fun j hj => by fin_cases j; exact absurd rfl hj; rfl)
          let P : Fin (m + 1) → LinearOrder A := fun i =>
            if i.val = 0 then R_bca else if i.val = 1 then R_cab else R_abc
          have hP_sub : F P ⊆ {a, b, c} := by
            apply top_set_subset_fin hni hpes ⟨a, by simp⟩
            intro i x hx y hy
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
            by_cases hi0 : i.val = 0
            · have hPi : P i = R_bca := by simp only [P, hi0, ↓reduceIte]
              rw [hPi]
              have hgt := orderTop3_gt_of_not_mem hbc hab.symm hac.symm hy.2.1 hy.2.2 hy.1
              rcases hx with rfl | rfl | rfl; exact hgt.1; exact hgt.2.2; exact hgt.2.1
            · by_cases hi1 : i.val = 1
              · have hPi : P i = R_cab := by simp only [P, hi1, Nat.one_ne_zero, ↓reduceIte]
                rw [hPi]
                have hgt := orderTop3_gt_of_not_mem hac.symm hbc.symm hab hy.2.2 hy.1 hy.2.1
                rcases hx with rfl | rfl | rfl; exact hgt.2.1; exact hgt.1; exact hgt.2.2
              · have hPi : P i = R_abc := by simp only [P, hi0, hi1, ↓reduceIte]
                rw [hPi]
                have hgt := orderTop3_gt_of_not_mem hab hac hbc hy.1 hy.2.1 hy.2.2
                rcases hx with rfl | rfl | rfl; exact hgt.2.2; exact hgt.2.1; exact hgt.1
          -- Step A: voter 0 deviates to R_cab ⇒ b ∈ F P ∨ c ∈ F P
          have hP_bc : b ∈ F P ∨ c ∈ F P := by
            let P0' := Function.update P ⟨0, by omega⟩ R_cab
            have hdev : c ∈ F P0' := by
              have h := h01 P0' (by simp [P0', P])
              have htop0 : topChoice (P0' ⟨0, by omega⟩) = c := by
                simp [P0', R_cab, topChoice_orderTop3]
              rwa [htop0] at h
            obtain ⟨x, hxP, hle⟩ := opt_sp_apply hopt (P := P) (P' := P0') (i := ⟨0, by omega⟩)
              (R := R_bca) (by simp [P]) (fun k hk => Function.update_of_ne hk _ _) c hdev
            have hx3 := hP_sub hxP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
            rcases hx3 with rfl | rfl | rfl
            · exfalso
              let _ := R_bca
              exact not_lt_of_ge hle (orderTop3_chain hbc hab.symm hac.symm).1
            · exact Or.inl hxP
            · exact Or.inr hxP
          -- Step B: voter 1 deviates to R_abc ⇒ H₀ (R_bca, R_abc) ⊆ {a, c} ⇒ b ∉ F P
          have hP_not_b : b ∉ F P := by
            have hsub_H0 : H₀ (prof2 R_bca R_abc) ⊆ {a, b, c} := by
              apply top_set_subset_fin hni hpes ⟨a, by simp⟩
              intro i x hx y hy
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
              by_cases hi0 : i.val = 0
              · have hPi : ((prof2 R_bca R_abc) ∘ φ₀) i = R_bca := by
                  simp only [Function.comp_apply, φ₀, prof2, hi0, ↓reduceIte]
                rw [hPi]
                have hgt := orderTop3_gt_of_not_mem hbc hab.symm hac.symm hy.2.1 hy.2.2 hy.1
                rcases hx with rfl | rfl | rfl; exact hgt.1; exact hgt.2.2; exact hgt.2.1
              · have hPi : ((prof2 R_bca R_abc) ∘ φ₀) i = R_abc := by
                  have h10 : (1 : Fin 2) ≠ 0 := by decide
                  simp only [Function.comp_apply, φ₀, prof2, hi0, h10, ↓reduceIte]
                rw [hPi]
                have hgt := orderTop3_gt_of_not_mem hab hac hbc hy.1 hy.2.1 hy.2.2
                rcases hx with rfl | rfl | rfl; exact hgt.2.2; exact hgt.2.1; exact hgt.1
            intro hbP
            obtain ⟨z, hz, hle⟩ := pes_sp_apply hpes (P := P) (P' := (prof2 R_bca R_abc) ∘ φ₀)
              (i := ⟨1, by omega⟩) (R := R_cab) (by simp [P])
              (fun k hk => by
                have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
                by_cases hk0 : k.val = 0 <;> simp [P, φ₀, prof2, hk0, hk1]) b hbP
            have hz3 := hsub_H0 hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
            let _ := R_cab
            rcases hz3 with rfl | rfl | rfl
            · exact not_lt_of_ge hle (orderTop3_chain hac.symm hbc.symm hab).1
            · exact hH0_not_b hz
            · exact not_lt_of_ge hle (lt_trans (orderTop3_chain hac.symm hbc.symm hab).1
                (orderTop3_chain hac.symm hbc.symm hab).2)
          have hP_c : c ∈ F P := hP_bc.resolve_left hP_not_b
          -- Step C: shift voters k = 2, ..., m one by one from R_abc to R_bca; c stays in F!
          have hshift : ∀ k : ℕ, k ≤ m + 1 →
              c ∈ F (fun i : Fin (m + 1) =>
                if i.val = 0 then R_bca
                else if i.val = 1 then R_cab
                else if i.val < k then R_bca else R_abc) := by
            intro k hk
            induction k with
            | zero =>
              have h0 : (fun i : Fin (m + 1) =>
                  if i.val = 0 then R_bca
                  else if i.val = 1 then R_cab
                  else if i.val < 0 then R_bca else R_abc) = P := by
                funext i
                dsimp only [P]
                simp only [Nat.not_lt_zero, ↓reduceIte]
              rw [h0]; exact hP_c
            | succ k ih_k =>
              let idx : Fin (m + 1) := ⟨k, hk⟩
              by_cases hk0 : k = 0
              · have heq : (fun i : Fin (m + 1) =>
                    if i.val = 0 then R_bca
                    else if i.val = 1 then R_cab
                    else if i.val < k + 1 then R_bca else R_abc) =
                    (fun i : Fin (m + 1) =>
                    if i.val = 0 then R_bca
                    else if i.val = 1 then R_cab
                    else if i.val < k then R_bca else R_abc) := by
                  funext i; subst hk0
                  by_cases hi0 : i.val = 0
                  · simp [hi0]
                  · have hnot : ¬ i.val < 1 := by omega
                    simp [hi0, hnot]
                rw [heq]; exact ih_k (Nat.le_of_succ_le hk)
              · by_cases hk1 : k = 1
                · have heq : (fun i : Fin (m + 1) =>
                      if i.val = 0 then R_bca
                      else if i.val = 1 then R_cab
                      else if i.val < k + 1 then R_bca else R_abc) =
                      (fun i : Fin (m + 1) =>
                      if i.val = 0 then R_bca
                      else if i.val = 1 then R_cab
                      else if i.val < k then R_bca else R_abc) := by
                    funext i; subst hk1
                    by_cases hi0 : i.val = 0
                    · simp [hi0]
                    · by_cases hi1 : i.val = 1
                      · simp [hi1]
                      · have hnot1 : ¬ i.val < 1 := by omega
                        have hnot2 : ¬ i.val < 2 := by omega
                        simp [hi0, hi1, hnot1, hnot2]
                  rw [heq]; exact ih_k (Nat.le_of_succ_le hk)
                · let Sk : Fin (m + 1) → LinearOrder A := fun i =>
                    if i.val = 0 then R_bca
                    else if i.val = 1 then R_cab
                    else if i.val < k then R_bca else R_abc
                  let Sk1 : Fin (m + 1) → LinearOrder A := fun i =>
                    if i.val = 0 then R_bca
                    else if i.val = 1 then R_cab
                    else if i.val < k + 1 then R_bca else R_abc
                  have hc_k : c ∈ F Sk := ih_k (Nat.le_of_succ_le hk)
                  have hsub_k1 : F Sk1 ⊆ {a, b, c} := by
                    apply top_set_subset_fin hni hpes ⟨a, by simp⟩
                    intro i x hx y hy
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
                    by_cases hi0 : i.val = 0
                    · have hSi : Sk1 i = R_bca := by simp only [Sk1, hi0, ↓reduceIte]
                      rw [hSi]
                      have hgt := orderTop3_gt_of_not_mem hbc hab.symm hac.symm hy.2.1 hy.2.2 hy.1
                      rcases hx with rfl | rfl | rfl; exact hgt.1; exact hgt.2.2; exact hgt.2.1
                    · by_cases hi1 : i.val = 1
                      · have hSi : Sk1 i = R_cab := by simp only [Sk1, hi1, Nat.one_ne_zero, ↓reduceIte]
                        rw [hSi]
                        have hgt := orderTop3_gt_of_not_mem hac.symm hbc.symm hab hy.2.2 hy.1 hy.2.1
                        rcases hx with rfl | rfl | rfl; exact hgt.2.1; exact hgt.1; exact hgt.2.2
                      · by_cases hik : i.val < k + 1
                        · have hSi : Sk1 i = R_bca := by simp only [Sk1, hi0, hi1, hik, ↓reduceIte]
                          rw [hSi]
                          have hgt := orderTop3_gt_of_not_mem hbc hab.symm hac.symm hy.2.1 hy.2.2 hy.1
                          rcases hx with rfl | rfl | rfl; exact hgt.1; exact hgt.2.2; exact hgt.2.1
                        · have hSi : Sk1 i = R_abc := by simp only [Sk1, hi0, hi1, hik, ↓reduceIte]
                          rw [hSi]
                          have hgt := orderTop3_gt_of_not_mem hab hac hbc hy.1 hy.2.1 hy.2.2
                          rcases hx with rfl | rfl | rfl; exact hgt.2.2; exact hgt.2.1; exact hgt.1
                  obtain ⟨z, hz, hle⟩ := pes_sp_apply hpes (P := Sk) (P' := Sk1) (i := idx)
                    (R := R_abc) (by simp [Sk, idx, hk0, hk1])
                    (fun i hi => by
                      have hne' : i.val ≠ k := fun h => hi (Fin.ext h)
                      have hiff : i.val < k + 1 ↔ i.val < k := by omega
                      simp [Sk, Sk1, hiff]) c hc_k
                  have hz3 := hsub_k1 hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
                  let _ := R_abc
                  rcases hz3 with rfl | rfl | rfl
                  · exact absurd (lt_trans (orderTop3_chain hab hac hbc).1
                      (orderTop3_chain hab hac hbc).2) (not_lt_of_ge hle)
                  · exact absurd (orderTop3_chain hab hac hbc).1 (not_lt_of_ge hle)
                  · exact hz
          -- Step D: at k = m + 1, the profile equals H₁ (R_cab, R_bca), contradicting hH1_not_c!
          have hc_end := hshift (m + 1) (le_refl _)
          have hprof_eq : (fun i : Fin (m + 1) =>
              if i.val = 0 then R_bca
              else if i.val = 1 then R_cab
              else if i.val < m + 1 then R_bca else R_abc) = (prof2 R_cab R_bca) ∘ φ₁ := by
            funext i
            by_cases hi0 : i.val = 0
            · simp [hi0, φ₁, prof2]
            · by_cases hi1 : i.val = 1
              · simp [hi1, φ₁, prof2]
              · simp [hi0, hi1, i.isLt, φ₁, prof2]
          rw [hprof_eq] at hc_end
          exact hH1_not_c hc_end
        · -- Case 2: j.val ≠ 0 ⇒ voter v = ⟨j.val + 1, _⟩ is a nominator for F!
          let v : Fin (m + 1) := ⟨j.val + 1, by omega⟩
          have hv_not := hno v
          unfold IsNominator at hv_not; push Not at hv_not
          obtain ⟨P, hP⟩ := hv_not
          let a := topChoice (P v)
          let Q : Fin m → LinearOrder A := fun t => if t = j then orderTop a else orderBot a
          have hmem : a ∈ F (Q ∘ φ) := by
            have h := hj Q
            have hQj : Q j = orderTop a := by simp [Q]
            dsimp only [mergeSCC] at h
            rwa [hQj, topChoice_orderTop] at h
          have hnot : a ∉ F (Q ∘ φ) := by
            apply not_mem_of_all_others_bot hopt hpes ⟨P, rfl, hP⟩
            intro k hk
            have hφk : φ k ≠ j := by
              intro hEq
              dsimp only [φ] at hEq
              split_ifs at hEq with hk0
              · exact hj0 (congrArg Fin.val hEq.symm)
              · apply hk
                apply Fin.ext
                have hval : k.val - 1 = j.val := congrArg Fin.val hEq
                change k.val = j.val + 1
                omega
            change botChoice (Q (φ k)) = a
            simp only [Q, hφk, ↓reduceIte, botChoice_orderBot]
          exact hnot hmem

/-! ### Main theorems for arbitrary finite voter sets -/

/-- **The Duggan–Schwartz Theorem** (Duggan & Schwartz, 2000; Xerj Math `Q3984011`):
On any finite nonempty set of voters `V` and finite set of at least 3 alternatives `A`,
every nonempty, non-imposed, optimist- and pessimist-strategy-proof social choice correspondence
`F : (V → LinearOrder A) → Finset A` admits a **nominator** `i : V` whose top choice always
belongs to `F P`. -/
theorem duggan_schwartz [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A)
    (F : (V → LinearOrder A) → Finset A) (hne : ∀ P, (F P).Nonempty)
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne)
    (hpes : PessimistStrategyProof F hne) :
    ∃ i : V, IsNominator F i := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F' : (Fin (Fintype.card V) → LinearOrder A) → Finset A := fun P => F (P ∘ e)
  have hne' : ∀ P, (F' P).Nonempty := fun P => hne (P ∘ e)
  have hni' : NonImposed F' := fun a => by
    obtain ⟨P, hP⟩ := hni a
    refine ⟨P ∘ e.symm, ?_⟩
    dsimp only [F']
    have hcomp : (P ∘ e.symm) ∘ e = P := by funext v; simp
    rw [hcomp]; exact hP
  have hopt' : OptimistStrategyProof F' hne' := opt_sp_iff.mpr fun P i R' y hy =>
    opt_sp_apply hopt (P := P ∘ e) (P' := (Function.update P i R') ∘ e) (i := e.symm i) (R := P i)
      (by simp)
      (fun v hv => by
        have hne_e : e v ≠ i := fun h => hv (e.symm_apply_eq.mpr h.symm).symm
        simp [hne_e]) y hy
  have hpes' : PessimistStrategyProof F' hne' := pes_sp_iff.mpr fun P i R' x hx =>
    pes_sp_apply hpes (P := P ∘ e) (P' := (Function.update P i R') ∘ e) (i := e.symm i) (R := P i)
      (by simp)
      (fun v hv => by
        have hne_e : e v ≠ i := fun h => hv (e.symm_apply_eq.mpr h.symm).symm
        simp [hne_e]) x hx
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨i, hi⟩ := duggan_schwartz_fin hcard hn F' hne' hni' hopt' hpes'
  refine ⟨e.symm i, fun P => ?_⟩
  have h := hi (P ∘ e.symm)
  dsimp only [F'] at h
  have hcomp : (P ∘ e.symm) ∘ e = P := by funext v; simp
  rwa [hcomp] at h

/-- **Contrapositive (Manipulability) form of the Duggan–Schwartz Theorem**:
Any nonempty, non-imposed social choice correspondence on `≥ 3` alternatives with no nominator
is manipulable by either an optimist or a pessimist. -/
theorem duggan_schwartz_manipulable [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A)
    (F : (V → LinearOrder A) → Finset A) (hne : ∀ P, (F P).Nonempty)
    (hni : NonImposed F) (hno : ∀ i : V, ¬ IsNominator F i) :
    ¬ OptimistStrategyProof F hne ∨ ¬ PessimistStrategyProof F hne := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := duggan_schwartz hcard F hne hni h.1 h.2
  exact hno i hi

/-- **Resolute specialization (Gibbard–Satterthwaite corollary)**:
If `F` is resolute (`∀ P, (F P).card = 1`), non-imposed, and optimist- and pessimist-strategy-proof
on `≥ 3` alternatives, then the nominator is a **dictator**: `∀ P, F P = {topChoice (P i)}`. -/
theorem duggan_schwartz_resolute_dictator [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A)
    (F : (V → LinearOrder A) → Finset A) (hne : ∀ P, (F P).Nonempty)
    (hres : ∀ P, (F P).card = 1)
    (hni : NonImposed F) (hopt : OptimistStrategyProof F hne)
    (hpes : PessimistStrategyProof F hne) :
    ∃ i : V, ∀ P : V → LinearOrder A, F P = {topChoice (P i)} := by
  obtain ⟨i, hi⟩ := duggan_schwartz hcard F hne hni hopt hpes
  refine ⟨i, fun P => ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hres P)
  have hmem := hi P
  rw [ha, Finset.mem_singleton] at hmem
  rw [ha, hmem]

end

end DugganSchwartz
