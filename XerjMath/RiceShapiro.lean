/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.Halting

/-!
# Rice-Shapiro Theorem

This file formalizes the Rice-Shapiro theorem (Q7323144) over Mathlib's
`Nat.Partrec.Code`.

## Main Results

* `RiceShapiro.finitePartFn`: the finite partial function `ℕ →. ℕ` determined by a finite
  graph `θ : Finset (ℕ × ℕ)`.
* `RiceShapiro.rice_shapiro_monotone`: if `{c | P c.eval}` is computably enumerable
  (`REPred`), then `P` is monotone with respect to extension of partial recursive functions.
* `RiceShapiro.rice_shapiro_compact`: if `{c | P c.eval}` is computably enumerable, then
  `P f ↔ ∃ θ : Finset (ℕ × ℕ), (∀ p ∈ θ, f p.1 = Part.some p.2) ∧ P (finitePartFn θ)`.
* `RiceShapiro.rice_shapiro_converse`: conversely, any computably enumerable family of finite
  graphs defines a computably enumerable property of partial recursive functions.
-/

public section

namespace RiceShapiro

open Denumerable Computable
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Extension order on partial functions `ℕ →. ℕ`: `g` extends `f` if every defined value
of `f` is also a defined value of `g`. -/
public def Extends (f g : ℕ →. ℕ) : Prop :=
  ∀ x y, y ∈ f x → y ∈ g x

/-- The finite partial function `ℕ →. ℕ` associated to a finite relation `θ : Finset (ℕ × ℕ)`.
When `θ` is single-valued (for instance, `∀ p ∈ θ, f p.1 = Part.some p.2`), `finitePartFn θ x`
equals `Part.some y` if `(x, y) ∈ θ` and `Part.none` otherwise. -/
public noncomputable def finitePartFn (θ : Finset (ℕ × ℕ)) (x : ℕ) : Part ℕ :=
  ⟨∃ y, (x, y) ∈ θ, fun h => Classical.choose h⟩

section Helpers

private lemma finitePartFn_mem_of_unique {θ : Finset (ℕ × ℕ)}
    (huniq : ∀ x y₁ y₂, (x, y₁) ∈ θ → (x, y₂) ∈ θ → y₁ = y₂) {x y : ℕ} :
    y ∈ finitePartFn θ x ↔ (x, y) ∈ θ := by
  constructor
  · rintro ⟨hdom, rfl⟩
    exact Classical.choose_spec hdom
  · intro hmem
    refine ⟨⟨y, hmem⟩, ?_⟩
    exact huniq x _ y (Classical.choose_spec (⟨y, hmem⟩ : ∃ z, (x, z) ∈ θ)) hmem

private lemma finitePartFn_eq_list {L : List (ℕ × ℕ)}
    (huniq : ∀ x y₁ y₂, (x, y₁) ∈ L → (x, y₂) ∈ L → y₁ = y₂) (x : ℕ) :
    finitePartFn L.toFinset x =
      match L.find? (fun p => p.1 == x) with
      | some p => Part.some p.2
      | none => Part.none := by
  ext y
  rw [finitePartFn_mem_of_unique (fun a b c hb hc =>
    huniq a b c (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc))]
  rw [List.mem_toFinset]
  cases hfind : L.find? (fun p => p.1 == x) with
  | none =>
    simp only [Part.notMem_none, iff_false]
    intro hmem
    have := List.find?_eq_none.mp hfind (x, y) hmem
    simp at this
  | some p =>
    simp only [Part.mem_some_iff]
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_eq : p.1 = x := by
      have := List.find?_some hfind
      simpa using this
    constructor
    · intro hxy
      exact huniq x y p.2 hxy (hp_eq ▸ hp_mem)
    · intro hyp
      subst hyp
      exact hp_eq ▸ hp_mem

private lemma list_lookup_partrec : ∀ (L : List (ℕ × ℕ)),
    Nat.Partrec (fun x =>
      match L.find? (fun p => p.1 == x) with
      | some p => Part.some p.2
      | none => Part.none)
  | [] => Nat.Partrec.none
  | (a, b) :: L => by
    have ih := list_lookup_partrec L
    have hpred : ComputablePred (fun x : ℕ => x = a) :=
      (Primrec.eq.comp Primrec.id (Primrec.const a)).computablePred
    have hite : Partrec (fun x : ℕ =>
        if x = a then Part.some b else
          match L.find? (fun p => p.1 == x) with
          | some p => Part.some p.2
          | none => Part.none) := by
      have h1 : Partrec (fun _ : ℕ => Part.some b) := (Computable.const b).partrec
      have h2 : Partrec (fun x : ℕ =>
          match L.find? (fun p => p.1 == x) with
          | some p => Part.some p.2
          | none => Part.none) := Partrec.nat_iff.2 ih
      refine (Partrec.cond hpred.decide h1 h2).of_eq fun x => ?_
      by_cases h : x = a <;> simp [h]
    refine (Partrec.nat_iff.1 hite).of_eq fun x => ?_
    by_cases h : a = x
    · subst h; simp
    · simp [beq_false_of_ne h, Ne.symm h]

private lemma finitePartFn_partrec_of_unique {θ : Finset (ℕ × ℕ)}
    (huniq : ∀ x y₁ y₂, (x, y₁) ∈ θ → (x, y₂) ∈ θ → y₁ = y₂) :
    Nat.Partrec (finitePartFn θ) := by
  have hL : θ = θ.toList.toFinset := by ext p; simp
  rw [hL]
  refine (list_lookup_partrec θ.toList).of_eq fun x => ?_
  rw [← finitePartFn_eq_list (fun a b c hb hc =>
    huniq a b c (Finset.mem_toList.mp hb) (Finset.mem_toList.mp hc)) x]

private lemma s_m_n {H : Code → ℕ →. ℕ} (hH : Partrec₂ H) :
    ∃ s : Code → Code, Computable s ∧ ∀ c x, (s c).eval x = H c x := by
  have hnat : Nat.Partrec (fun n => H (ofNat Code (Nat.unpair n).1) (Nat.unpair n).2) := by
    have hc1 : Computable (fun n : ℕ => ofNat Code (Nat.unpair n).1) :=
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).to_comp
    have hc2 : Computable (fun n : ℕ => (Nat.unpair n).2) :=
      (Primrec.snd.comp Primrec.unpair).to_comp
    exact Partrec.nat_iff.1 (hH.comp hc1 hc2)
  obtain ⟨cH, hcH⟩ := Code.exists_code.1 hnat
  refine ⟨fun c => Code.curry cH (Encodable.encode c), ?_, ?_⟩
  · exact (primrec₂_curry.comp (Primrec.const cH) (Primrec.encode)).to_comp
  · intro c x
    rw [Code.eval_curry, hcH]
    simp [Nat.unpair_pair, ofNat_encode]

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun a => p (f a)) :=
  hp.comp hf

private lemma rePred_not_halting_reduction {P : (ℕ →. ℕ) → Prop}
    (hRE : REPred (fun c : Code => P c.eval))
    {H : Code → ℕ →. ℕ} (hH : Partrec₂ H)
    (hiff : ∀ c : Code, P (H c) ↔ ¬ (c.eval 0).Dom) : False := by
  obtain ⟨s, hs_comp, hs_eq⟩ := s_m_n hH
  have h1 : REPred (fun c : Code => P (s c).eval) :=
    rePred_comp (p := fun d : Code => P d.eval) hRE hs_comp
  have h2 : REPred (fun c : Code => ¬ (c.eval 0).Dom) :=
    h1.of_eq fun c => by rw [show (s c).eval = H c from funext (hs_eq c), hiff c]
  exact ComputablePred.halting_problem_not_re 0 h2

private lemma evaln_isSome_primrec :
    PrimrecPred (fun p : (ℕ × Code) × ℕ => (Code.evaln p.1.1 p.1.2 p.2).isSome) := by
  have h1 : Primrec (fun p : (ℕ × Code) × ℕ => Code.evaln p.1.1 p.1.2 p.2) :=
    Code.primrec_evaln
  exact Primrec.option_isSome.comp h1 |>.primrecPred

end Helpers

/-- **Rice-Shapiro Monotonicity** (Q7323144): if `{c | P c.eval}` is computably enumerable,
`f` and `g` are partial computable (`Nat.Partrec`), `g` extends `f`, and `P f` holds,
then `P g` holds. -/
public theorem rice_shapiro_monotone {P : (ℕ →. ℕ) → Prop}
    (hRE : REPred (fun c : Code => P c.eval))
    {f g : ℕ →. ℕ} (hf : Nat.Partrec f) (hg : Nat.Partrec g)
    (hExt : Extends f g) (hPf : P f) : P g := by
  by_contra hPg
  obtain ⟨cf, rfl⟩ := Code.exists_code.1 hf
  -- H c x searches for k such that evaln k cf x is some y, OR evaln k c 0 is some _
  -- and then returns g x if evaln k c 0 triggered first, or y if evaln k cf x triggered first.
  let findStep : Code × ℕ →. ℕ := fun p =>
    Nat.rfind fun k => Part.some
      ((Code.evaln k cf p.2).isSome || (Code.evaln k p.1 0).isSome)
  have hfind_part : Partrec findStep := by
    refine Partrec.rfind ?_
    have hp1 : Primrec (fun q : (Code × ℕ) × ℕ =>
        (Code.evaln q.2 cf q.1.2).isSome || (Code.evaln q.2 q.1.1 0).isSome) :=
      Primrec.or.comp
        (Primrec.option_isSome.comp (Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const cf)) (Primrec.snd.comp Primrec.fst))))
        (Primrec.option_isSome.comp (Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst)) (Primrec.const 0))))
    exact hp1.to_comp.partrec.comp (Computable.id) |>.of_eq fun q => rfl
  let H : Code → ℕ →. ℕ := fun c x =>
    (findStep (c, x)).bind fun k =>
      match Code.evaln k cf x with
      | some y => Part.some y
      | none => g x
  have hH_part : Partrec₂ H := by
    refine Partrec.bind hfind_part ?_
    have hcomp : ComputablePred (fun q : (Code × ℕ) × ℕ => (Code.evaln q.2 cf q.1.2).isSome) :=
      (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const cf)) (Primrec.snd.comp Primrec.fst)))).primrecPred.computablePred
    have hf1 : Partrec (fun q : (Code × ℕ) × ℕ => Part.some ((Code.evaln q.2 cf q.1.2).getD 0)) :=
      (Primrec.option_getD.comp
        (Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const cf)) (Primrec.snd.comp Primrec.fst)))
        (Primrec.const 0)).to_comp.partrec
    have hf2 : Partrec (fun q : (Code × ℕ) × ℕ => g q.1.2) :=
      (Partrec.nat_iff.2 hg).comp (Primrec.snd.comp Primrec.fst).to_comp
    refine (Partrec.cond hcomp.decide hf1 hf2).of_eq fun q => ?_
    cases hq : Code.evaln q.2 cf q.1.2 <;> simp [hq]
  refine rePred_not_halting_reduction hRE hH_part fun c => ?_
  by_cases hdom : (c.eval 0).Dom
  · have hHc : H c = g := by
      funext x
      ext y
      obtain ⟨w0, hw0⟩ := Part.dom_iff_mem.1 hdom
      obtain ⟨k0, hk0⟩ := Code.evaln_complete.1 hw0
      have hfind_dom : (findStep (c, x)).Dom := by
        refine Nat.rfind_dom.2 ⟨k0, ?_, fun _ => trivial⟩
        simp [Option.mem_def.mp hk0]
      constructor
      · intro hy
        rw [Part.mem_bind_iff] at hy
        obtain ⟨k, hk, hyk⟩ := hy
        cases hfx : Code.evaln k cf x with
        | none =>
          rw [hfx] at hyk
          exact hyk
        | some z =>
          rw [hfx, Part.mem_some_iff] at hyk
          subst hyk
          exact hExt x y (Code.evaln_sound hfx)
      · intro hy
        rw [Part.mem_bind_iff]
        obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 hfind_dom
        refine ⟨k, hk, ?_⟩
        cases hfx : Code.evaln k cf x with
        | none =>
          exact hy
        | some z =>
          rw [Part.mem_some_iff]
          have hgz : z ∈ g x := hExt x z (Code.evaln_sound hfx)
          exact Part.mem_unique hy hgz
    rw [hHc]
    simp [hPg, hdom]
  · have hHc : H c = cf.eval := by
      funext x
      ext y
      constructor
      · intro hy
        rw [Part.mem_bind_iff] at hy
        obtain ⟨k, hk, hyk⟩ := hy
        have hspec : ((Code.evaln k cf x).isSome || (Code.evaln k c 0).isSome) = true :=
          (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
        have hc0 : Code.evaln k c 0 = none := by
          by_contra hne
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
          exact hdom (Part.dom_iff_mem.2 ⟨w, Code.evaln_sound hw⟩)
        have hspec' : (Code.evaln k cf x).isSome = true := by
          simpa [hc0, Option.isSome_none] using hspec
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hspec'
        rw [hz, Part.mem_some_iff] at hyk
        subst hyk
        exact Code.evaln_sound hz
      · intro hy
        obtain ⟨k1, hk1⟩ := Code.evaln_complete.1 hy
        have hfind_dom : (findStep (c, x)).Dom := by
          refine Nat.rfind_dom.2 ⟨k1, ?_, fun _ => trivial⟩
          simp [Option.mem_def.mp hk1]
        obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 hfind_dom
        rw [Part.mem_bind_iff]
        refine ⟨k, hk, ?_⟩
        have hspec : ((Code.evaln k cf x).isSome || (Code.evaln k c 0).isSome) = true :=
          (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
        have hc0 : Code.evaln k c 0 = none := by
          by_contra hne
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
          exact hdom (Part.dom_iff_mem.2 ⟨w, Code.evaln_sound hw⟩)
        have hspec' : (Code.evaln k cf x).isSome = true := by
          simpa [hc0, Option.isSome_none] using hspec
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hspec'
        rw [hz, Part.mem_some_iff]
        exact Part.mem_unique hy (Code.evaln_sound hz)
    rw [hHc]
    simp [hPf, hdom]

/-- **Rice-Shapiro Compactness / Finite-Support Theorem** (Q7323144): if `{c | P c.eval}`
is computably enumerable (`REPred`), then for any partial computable `f : ℕ →. ℕ`,
`P f` holds if and only if there exists a finite graph `θ : Finset (ℕ × ℕ)` contained in
the graph of `f` such that `P (finitePartFn θ)` holds. -/
public theorem rice_shapiro_compact {P : (ℕ →. ℕ) → Prop}
    (hRE : REPred (fun c : Code => P c.eval))
    {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    P f ↔ ∃ θ : Finset (ℕ × ℕ), (∀ p ∈ θ, f p.1 = Part.some p.2) ∧ P (finitePartFn θ) := by
  constructor
  · intro hPf
    by_contra hno
    push Not at hno
    obtain ⟨cf, rfl⟩ := Code.exists_code.1 hf
    -- Search for k such that x < k, evaln k cf x is some _, and ∀ j ≤ k, evaln j c 0 = none
    let findStep : Code × ℕ →. ℕ := fun p =>
      Nat.rfind fun k => Part.some
        (decide (p.2 < k) && (Code.evaln k cf p.2).isSome &&
          (List.range (k + 1)).all fun j => (Code.evaln j p.1 0).isNone)
    have hfind_part : Partrec findStep := by
      refine Partrec.rfind ?_
      have hp_lt : Primrec (fun q : (Code × ℕ) × ℕ => decide (q.1.2 < q.2)) :=
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
      have hp_ev : Primrec (fun q : (Code × ℕ) × ℕ => (Code.evaln q.2 cf q.1.2).isSome) :=
        Primrec.option_isSome.comp (Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const cf)) (Primrec.snd.comp Primrec.fst)))
      have hp_none : Primrec (fun q : (Code × ℕ) × ℕ =>
          (List.range (q.2 + 1)).all fun j => (Code.evaln j q.1.1 0).isNone) := by
        have hstep := Primrec.nat_rec' Primrec.snd
          (Primrec.const true : Primrec (fun _ : Code × ℕ => true))
          ((Primrec.and.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.not.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
              (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
                (Primrec.const 0)))))).to₂)
        have hstep' : Primrec (fun r : Code × ℕ =>
            Nat.rec (motive := fun _ => Bool) true
              (fun j b => b && !(Code.evaln j r.1 0).isSome) r.2) :=
          hstep.of_eq fun r => rfl
        refine (hstep'.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).of_eq fun q => ?_
        induction q.2 with
        | zero => simp [List.range_succ]
        | succ n ih =>
          rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
          dsimp only at ih ⊢
          rw [ih]
          cases Code.evaln (n + 1) q.1.1 0 <;> simp
      exact (Primrec.and.comp (Primrec.and.comp hp_lt hp_ev) hp_none).to_comp.partrec
    let H : Code → ℕ →. ℕ := fun c x =>
      (findStep (c, x)).bind fun k =>
        Part.some ((Code.evaln k cf x).getD 0)
    have hH_part : Partrec₂ H := by
      refine Partrec.bind hfind_part ?_
      have hopt : Computable (fun q : (Code × ℕ) × ℕ => (Code.evaln q.2 cf q.1.2).getD 0) :=
        (Primrec.option_getD.comp
          (Code.primrec_evaln.comp
            (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const cf)) (Primrec.snd.comp Primrec.fst)))
          (Primrec.const 0)).to_comp
      exact hopt.partrec
    refine rePred_not_halting_reduction hRE hH_part fun c => ?_
    by_cases hdom : (c.eval 0).Dom
    · obtain ⟨w0, hw0⟩ := Part.dom_iff_mem.1 hdom
      obtain ⟨k0, hk0⟩ := Code.evaln_complete.1 hw0
      -- Let k_min be the smallest j with (evaln j c 0).isSome
      have hex : ∃ j, (Code.evaln j c 0).isSome := ⟨k0, by simp [Option.mem_def.mp hk0]⟩
      let k_min := Nat.find hex
      -- Define θ as {(x, y) | ∃ k < k_min, x < k ∧ y ∈ evaln k cf x}
      let θ : Finset (ℕ × ℕ) :=
        ((List.range k_min).flatMap fun k =>
          (List.range k).filterMap fun x =>
            (Code.evaln k cf x).map fun y => (x, y)).toFinset
      have hθ_mem : ∀ x y : ℕ, (x, y) ∈ θ ↔ ∃ k < k_min, x < k ∧ y ∈ Code.evaln k cf x := by
        intro x y
        simp only [θ, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_filterMap,
          Option.mem_def, Option.map_eq_some_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨k, hk, x', hx', z, hz, rfl, rfl⟩
          exact ⟨k, hk, hx', hz⟩
        · rintro ⟨k, hk, hx, hy⟩
          exact ⟨k, hk, x, hx, y, hy, rfl, rfl⟩
      have hθ_sub : ∀ p ∈ θ, cf.eval p.1 = Part.some p.2 := by
        intro p hp
        obtain ⟨k, _, _, hpk⟩ := (hθ_mem p.1 p.2).1 hp
        exact Part.eq_some_iff.mpr (Code.evaln_sound hpk)
      have hθ_uniq : ∀ x y₁ y₂, (x, y₁) ∈ θ → (x, y₂) ∈ θ → y₁ = y₂ := by
        intro x y₁ y₂ h₁ h₂
        have he1 := hθ_sub (x, y₁) h₁
        have he2 := hθ_sub (x, y₂) h₂
        rw [he1] at he2
        exact Part.some_inj.mp he2
      have hHc : H c = finitePartFn θ := by
        funext x
        ext y
        rw [finitePartFn_mem_of_unique hθ_uniq, hθ_mem]
        constructor
        · intro hy
          rw [Part.mem_bind_iff] at hy
          obtain ⟨k, hk, hyk⟩ := hy
          have hspec : (decide (x < k) && (Code.evaln k cf x).isSome &&
              (List.range (k + 1)).all fun j => (Code.evaln j c 0).isNone) = true :=
            (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
          simp only [Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at hspec
          rcases hspec with ⟨⟨hxk, hev⟩, hnone⟩
          have hk_lt : k < k_min := by
            by_contra hge
            have hle : k_min ≤ k := Nat.le_of_not_lt hge
            have := hnone k_min (Nat.lt_succ_of_le hle)
            have hsome := Nat.find_spec hex
            rw [this] at hsome
            simp at hsome
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hev
          rw [Part.mem_some_iff] at hyk
          have hzy : z = y := by rw [hyk, hz]; rfl
          exact ⟨k, hk_lt, hxk, hzy ▸ hz⟩
        · rintro ⟨k, hk_lt, hxk, hx_ev⟩
          have hfind_dom : (findStep (c, x)).Dom := by
            refine Nat.rfind_dom.2 ⟨k, ?_, fun _ => trivial⟩
            rw [Part.mem_some_iff]
            refine Eq.symm ?_
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
              Option.isNone_iff_eq_none]
            refine ⟨⟨hxk, by simp [Option.mem_def.mp hx_ev]⟩, fun j hj => ?_⟩
            have hj_lt : j < k_min := lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk_lt
            by_contra hne
            have := Nat.find_min hex hj_lt
            exact this (Option.isSome_iff_ne_none.mpr hne)
          obtain ⟨k', hk'⟩ := Part.dom_iff_mem.1 hfind_dom
          rw [Part.mem_bind_iff]
          refine ⟨k', hk', ?_⟩
          have hspec : (decide (x < k') && (Code.evaln k' cf x).isSome &&
              (List.range (k' + 1)).all fun j => (Code.evaln j c 0).isNone) = true :=
            (Part.mem_some_iff.mp (Nat.rfind_spec hk')).symm
          simp only [Bool.and_eq_true] at hspec
          obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hspec.1.2
          have hy_cf : y ∈ cf.eval x := Code.evaln_sound hx_ev
          have hz'_cf : z' ∈ cf.eval x := Code.evaln_sound hz'
          have hyz' : y = z' := Part.mem_unique hy_cf hz'_cf
          subst hyz'
          simp [hz']
      rw [hHc]
      have hP_neg : ¬ P (finitePartFn θ) := hno θ hθ_sub
      simp [hP_neg, hdom]
    · have hHc : H c = cf.eval := by
        funext x
        ext y
        constructor
        · intro hy
          rw [Part.mem_bind_iff] at hy
          obtain ⟨k, hk, hyk⟩ := hy
          have hspec : (decide (x < k) && (Code.evaln k cf x).isSome &&
              (List.range (k + 1)).all fun j => (Code.evaln j c 0).isNone) = true :=
            (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
          simp only [Bool.and_eq_true] at hspec
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hspec.1.2
          rw [Part.mem_some_iff] at hyk
          have hzy : z = y := by rw [hyk, hz]; rfl
          rw [← hzy]
          exact Code.evaln_sound hz
        · intro hy
          obtain ⟨k1, hk1⟩ := Code.evaln_complete.1 hy
          let k := max k1 (x + 1)
          have hk : y ∈ Code.evaln k cf x := Code.evaln_mono (le_max_left _ _) hk1
          have hxk : x < k := lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_right _ _)
          have hfind_dom : (findStep (c, x)).Dom := by
            refine Nat.rfind_dom.2 ⟨k, ?_, fun _ => trivial⟩
            rw [Part.mem_some_iff]
            refine Eq.symm ?_
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
              Option.isNone_iff_eq_none]
            refine ⟨⟨hxk, by simp [Option.mem_def.mp hk]⟩, fun j _ => ?_⟩
            by_contra hne
            obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
            exact hdom (Part.dom_iff_mem.2 ⟨w, Code.evaln_sound hw⟩)
          obtain ⟨k', hk'⟩ := Part.dom_iff_mem.1 hfind_dom
          rw [Part.mem_bind_iff]
          refine ⟨k', hk', ?_⟩
          have hspec : (decide (x < k') && (Code.evaln k' cf x).isSome &&
              (List.range (k' + 1)).all fun j => (Code.evaln j c 0).isNone) = true :=
            (Part.mem_some_iff.mp (Nat.rfind_spec hk')).symm
          simp only [Bool.and_eq_true] at hspec
          obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hspec.1.2
          have hyz' : y = z' := Part.mem_unique hy (Code.evaln_sound hz')
          subst hyz'
          simp [hz']
      rw [hHc]
      simp [hPf, hdom]
  · rintro ⟨θ, hθ_sub, hPθ⟩
    have hθ_uniq : ∀ x y₁ y₂, (x, y₁) ∈ θ → (x, y₂) ∈ θ → y₁ = y₂ := by
      intro x y₁ y₂ h₁ h₂
      have he1 := hθ_sub (x, y₁) h₁
      have he2 := hθ_sub (x, y₂) h₂
      rw [he1] at he2
      exact Part.some_inj.mp he2
    have hExt : Extends (finitePartFn θ) f := by
      intro x y hy
      rw [finitePartFn_mem_of_unique hθ_uniq] at hy
      rw [hθ_sub (x, y) hy]
      exact Part.mem_some y
    exact rice_shapiro_monotone hRE (finitePartFn_partrec_of_unique hθ_uniq) hf hExt hPθ

/-- **Rice-Shapiro Converse** (Q7323144): for any computably enumerable family `F`
of finite graphs (represented as `List (ℕ × ℕ)`), the property
`P f ↔ ∃ L ∈ F, ∀ p ∈ L, f p.1 = Part.some p.2` has a computably enumerable index set. -/
public theorem rice_shapiro_converse (F : Set (List (ℕ × ℕ)))
    (hF : REPred (fun L : List (ℕ × ℕ) => L ∈ F)) :
    REPred (fun c : Code => ∃ L ∈ F, ∀ p ∈ L, c.eval p.1 = Part.some p.2) := by
  obtain ⟨cF, hcF⟩ := Code.exists_code.1
    (Partrec.nat_iff.1 ((hF.comp (Primrec.ofNat (List (ℕ × ℕ))).to_comp).map (Computable.const 0).to₂))
  have hcheck : PrimrecPred (fun q : (Code × List (ℕ × ℕ)) × ℕ =>
      q.1.2.all fun p => decide (Code.evaln q.2 q.1.1 p.1 = Option.some p.2)) := by
    have hmem : Primrec (fun r : Code × ℕ × (ℕ × ℕ) =>
        decide (Code.evaln r.2.1 r.1 r.2.2.1 = Option.some r.2.2.2)) := by
      have hev : Primrec (fun r : Code × ℕ × (ℕ × ℕ) => Code.evaln r.2.1 r.1 r.2.2.1) :=
        Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      have hsome : Primrec (fun r : Code × ℕ × (ℕ × ℕ) => Option.some r.2.2.2) :=
        Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      exact (Primrec.eq.comp hev hsome).decide
    have hall : Primrec (fun q : (Code × List (ℕ × ℕ)) × ℕ =>
        q.1.2.all fun p => decide (Code.evaln q.2 q.1.1 p.1 = Option.some p.2)) := by
      have hfold : Primrec (fun r : (Code × ℕ) × List (ℕ × ℕ) =>
          r.2.foldr (fun p b => decide (Code.evaln r.1.2 r.1.1 p.1 = Option.some p.2) && b) true) := by
        have hstep := Primrec.list_foldr Primrec.snd
          (Primrec.const true : Primrec (fun _ : (Code × ℕ) × List (ℕ × ℕ) => true))
          ((Primrec.and.comp
            (hmem.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))))
            (Primrec.snd.comp Primrec.snd)).to₂)
        exact hstep.of_eq fun r => rfl
      refine (hfold.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst))).of_eq fun q => ?_
      induction q.1.2 with
      | nil => rfl
      | cons p L ih => simp [List.all_cons, ih]
    exact hall.primrecPred
  let search : Code →. ℕ := fun c =>
    Nat.rfind fun n => Part.some
      (let L := ofNat (List (ℕ × ℕ)) (Nat.unpair n).1
      let k1 := (Nat.unpair (Nat.unpair n).2).1
      let k2 := (Nat.unpair (Nat.unpair n).2).2
      (Code.evaln k1 cF (Encodable.encode L)).isSome &&
        L.all fun p => decide (Code.evaln k2 c p.1 = Option.some p.2))
  have hsearch_part : Partrec search := by
    refine Partrec.rfind ?_
    have hL : Primrec (fun q : Code × ℕ => ofNat (List (ℕ × ℕ)) (Nat.unpair q.2).1) :=
      (Primrec.ofNat (List (ℕ × ℕ))).comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hk1 : Primrec (fun q : Code × ℕ => (Nat.unpair (Nat.unpair q.2).2).1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hk2 : Primrec (fun q : Code × ℕ => (Nat.unpair (Nat.unpair q.2).2).2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have h1 : Primrec (fun q : Code × ℕ =>
        (Code.evaln (Nat.unpair (Nat.unpair q.2).2).1 cF
          (Encodable.encode (ofNat (List (ℕ × ℕ)) (Nat.unpair q.2).1))).isSome) :=
      Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair hk1 (Primrec.const cF)) (Primrec.encode.comp hL)))
    have h2 : Primrec (fun q : Code × ℕ =>
        (ofNat (List (ℕ × ℕ)) (Nat.unpair q.2).1).all
          fun p => decide (Code.evaln (Nat.unpair (Nat.unpair q.2).2).2 q.1 p.1 = Option.some p.2)) :=
      hcheck.decide.comp (Primrec.pair (Primrec.pair Primrec.fst hL) hk2)
    exact (Primrec.and.comp h1 h2).to_comp.partrec
  refine hsearch_part.dom_re.of_eq fun c => ?_
  dsimp only [search]
  rw [Nat.rfind_dom (p := fun n => (Part.some
    (let L := ofNat (List (ℕ × ℕ)) (Nat.unpair n).1
    let k1 := (Nat.unpair (Nat.unpair n).2).1
    let k2 := (Nat.unpair (Nat.unpair n).2).2
    (Code.evaln k1 cF (Encodable.encode L)).isSome &&
      L.all fun p => decide (Code.evaln k2 c p.1 = Option.some p.2)) : Part Bool))]
  constructor
  · rintro ⟨n, hn, _⟩
    have hn' : ((Code.evaln (Nat.unpair (Nat.unpair n).2).1 cF
          (Encodable.encode (ofNat (List (ℕ × ℕ)) (Nat.unpair n).1))).isSome &&
        (ofNat (List (ℕ × ℕ)) (Nat.unpair n).1).all
          fun p => decide (Code.evaln (Nat.unpair (Nat.unpair n).2).2 c p.1 = Option.some p.2)) = true :=
      (Part.mem_some_iff.mp hn).symm
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn'
    let L := ofNat (List (ℕ × ℕ)) (Nat.unpair n).1
    refine ⟨L, ?_, fun p hp => ?_⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn'.1
      have hdom : (cF.eval (Encodable.encode L)).Dom := Part.dom_iff_mem.2 ⟨w, Code.evaln_sound hw⟩
      rw [hcF] at hdom
      obtain ⟨_, hm⟩ := Part.dom_iff_mem.1 hdom
      rw [Part.mem_map_iff] at hm
      obtain ⟨_, ha, _⟩ := hm
      simpa [ofNat_encode] using ha.1.1
    · exact Part.eq_some_iff.mpr (Code.evaln_sound (hn'.2 p hp))
  · rintro ⟨L, hLF, hL_eval⟩
    have hL_dom : (cF.eval (Encodable.encode L)).Dom := by
      rw [hcF]
      exact Part.dom_iff_mem.2 ⟨0, Part.mem_map (fun _ => 0)
        (Part.mem_assert (by simpa [ofNat_encode] using hLF) (Part.mem_some ()))⟩
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hL_dom
    obtain ⟨k1, hk1⟩ := Code.evaln_complete.1 hw
    have hex_k2 : ∀ L' : List (ℕ × ℕ), (∀ p ∈ L', c.eval p.1 = Part.some p.2) →
        ∃ k2, ∀ p ∈ L', Code.evaln k2 c p.1 = Option.some p.2 := by
      intro L' hL'
      induction L' with
      | nil => exact ⟨0, by simp⟩
      | cons p L' ih =>
        obtain ⟨k_tail, hk_tail⟩ := ih fun q hq => hL' q (List.mem_cons_of_mem p hq)
        have hp_mem : p.2 ∈ c.eval p.1 := by rw [hL' p List.mem_cons_self]; exact Part.mem_some _
        obtain ⟨kp, hkp⟩ := Code.evaln_complete.1 hp_mem
        refine ⟨max kp k_tail, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Option.mem_def.mp (Code.evaln_mono (le_max_left _ _) hkp)
        · exact Option.mem_def.mp (Code.evaln_mono (le_max_right _ _) (hk_tail q hq'))
    obtain ⟨k2, hk2⟩ := hex_k2 L hL_eval
    refine ⟨Nat.pair (Encodable.encode L) (Nat.pair k1 k2), ?_, fun _ => trivial⟩
    simpa [Nat.unpair_pair, ofNat_encode, Option.mem_def.mp hk1] using fun a b h => hk2 (a, b) h

end RiceShapiro
