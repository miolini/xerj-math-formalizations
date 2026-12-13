module

public import Mathlib.Computability.PartrecCode

/-!
# Full Employment Theorem for Compiler Optimization

This file formalizes the **Full Employment Theorem** (`Q5508180`) for compiler optimization
over `Nat.Partrec.Code`:

1. `FullEmployment.rice_theorem`: no computable boolean function can decide a non-trivial
   semantic property of `Nat.Partrec.Code`.
2. `FullEmployment.sem_equiv_undecidable`: for every `c₀ : Nat.Partrec.Code`, semantic
   equivalence to `c₀` is undecidable.
3. `FullEmployment.no_canonical_compiler`: no computable, semantics-preserving compiler can
   canonicalize every program equivalent to `c₀` to `c₀`.
4. `FullEmployment.full_employment_cost`: for any computable cost function `cost` and target
   `c₀` whose cost sublevel set `{d | cost d ≤ cost c₀}` lies in the semantic equivalence
   class of `c₀` (in particular, if `c₀` is the unique minimum of `cost`), every computable
   semantics-preserving compiler fails to achieve cost `≤ cost c₀` on some program equivalent
   to `c₀`.
5. `FullEmployment.full_employment_theorem`: for every computable semantics-preserving
   compiler `opt`, there exists another computable semantics-preserving compiler `opt'` that
   is never worse than `opt` and strictly improves `opt` on some program.
-/

public section

namespace FullEmployment

open Nat.Partrec

private lemma zero_eval_ne_succ_eval : Code.zero.eval ≠ Code.succ.eval := by
  intro h
  have h0 : Code.zero.eval 0 = Code.succ.eval 0 := congr_fun h 0
  have hz : Code.zero.eval 0 = Part.some 0 := rfl
  have hs : Code.succ.eval 0 = Part.some 1 := rfl
  rw [hz, hs] at h0
  have h1 : (0 : ℕ) = 1 := Part.some_inj.mp h0
  omega

private instance : DecidableEq Code :=
  fun a b => decidable_of_iff (Encodable.encode a = Encodable.encode b) Encodable.encode_inj

private lemma computable_decide_eq {α : Type*} [Primcodable α] [DecidableEq α] (a : α) :
    Computable (fun x : α => decide (x = a)) :=
  (Primrec.eq.comp Primrec.id (Primrec.const a)).decide.to_comp

private lemma computable_ite_eq {α σ : Type*} [Primcodable α] [DecidableEq α] [Primcodable σ]
    (a : α) (t : σ) {f : α → σ} (hf : Computable f) :
    Computable (fun x : α => if x = a then t else f x) := by
  have hc := Computable.cond (computable_decide_eq a) (Computable.const t) hf
  refine hc.of_eq fun x => ?_
  by_cases hx : x = a <;> simp [hx]

private lemma computable_le_const {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f)
    (k : ℕ) : Computable (fun x : α => decide (f x ≤ k)) :=
  (Primrec.nat_le.comp Primrec.id (Primrec.const k)).decide.to_comp.comp hf

/-- **Rice's theorem** for `Nat.Partrec.Code`: no computable boolean function can decide a
non-trivial semantic property of programs. -/
theorem rice_theorem (P : Code → Prop)
    (hsem : ∀ c₁ c₂ : Code, c₁.eval = c₂.eval → (P c₁ ↔ P c₂))
    (htrue : ∃ a : Code, P a) (hfalse : ∃ b : Code, ¬ P b)
    (D : Code → Bool) (hD : Computable D) (hdec : ∀ c : Code, P c ↔ D c = true) :
    False := by
  rcases htrue with ⟨a, ha⟩
  rcases hfalse with ⟨b, hb⟩
  let f : Code → Code := fun c => bif D c then b else a
  have hf : Computable f := Computable.cond hD (Computable.const b) (Computable.const a)
  rcases Code.fixed_point hf with ⟨c, hc⟩
  by_cases hDc : D c = true
  · have hfc : f c = b := by simp [f, hDc]
    rw [hfc] at hc
    have hPc : P c := (hdec c).mpr hDc
    exact hb ((hsem b c hc).mpr hPc)
  · have hDc' : D c = false := Bool.eq_false_iff.mpr hDc
    have hfc : f c = a := by simp [f, hDc']
    rw [hfc] at hc
    have hPc : P c := (hsem a c hc).mp ha
    exact hDc ((hdec c).mp hPc)

/-- Semantic equivalence to any fixed program `c₀` is undecidable. -/
theorem sem_equiv_undecidable (c₀ : Code) (D : Code → Bool) (hD : Computable D)
    (hdec : ∀ c : Code, c.eval = c₀.eval ↔ D c = true) : False := by
  have hne : ∃ b : Code, b.eval ≠ c₀.eval := by
    by_cases hz : Code.zero.eval = c₀.eval
    · refine ⟨Code.succ, ?_⟩
      intro hs
      exact zero_eval_ne_succ_eval (hz.trans hs.symm)
    · exact ⟨Code.zero, hz⟩
  exact rice_theorem (fun c => c.eval = c₀.eval)
    (fun c₁ c₂ h => by rw [h]) ⟨c₀, rfl⟩ hne D hD hdec

/-- No computable, semantics-preserving compiler can canonicalize every program equivalent
to `c₀` down to `c₀`. -/
theorem no_canonical_compiler (opt : Code → Code) (hopt : Computable opt)
    (hsound : ∀ c : Code, (opt c).eval = c.eval) (c₀ : Code) :
    ∃ c : Code, c.eval = c₀.eval ∧ opt c ≠ c₀ := by
  by_contra h
  push Not at h
  let D : Code → Bool := fun c => decide (opt c = c₀)
  have hD : Computable D := (computable_decide_eq c₀).comp hopt
  refine sem_equiv_undecidable c₀ D hD fun c => ?_
  constructor
  · intro hc
    simp [D, h c hc]
  · intro hc
    have heq : opt c = c₀ := of_decide_eq_true hc
    rw [← hsound c, heq]

/-- **Full employment theorem (cost form)**: for any computable, semantics-preserving compiler
`opt`, any computable cost function `cost`, and any target `c₀` whose cost sublevel set
`{d | cost d ≤ cost c₀}` lies in the semantic equivalence class of `c₀`, there exists a
program `c` semantically equivalent to `c₀` such that `cost c₀ < cost (opt c)`. -/
theorem full_employment_cost (opt : Code → Code) (hopt : Computable opt)
    (hsound : ∀ c : Code, (opt c).eval = c.eval)
    (cost : Code → ℕ) (hcost : Computable cost)
    (c₀ : Code) (hsub : ∀ d : Code, cost d ≤ cost c₀ → d.eval = c₀.eval) :
    ∃ c : Code, c.eval = c₀.eval ∧ cost c₀ < cost (opt c) := by
  by_contra h
  push Not at h
  let D : Code → Bool := fun c => decide (cost (opt c) ≤ cost c₀)
  have hD : Computable D := (computable_le_const hcost (cost c₀)).comp hopt
  refine sem_equiv_undecidable c₀ D hD fun c => ?_
  constructor
  · intro hc
    simp [D, h c hc]
  · intro hc
    have hle : cost (opt c) ≤ cost c₀ := of_decide_eq_true hc
    rw [← hsound c]
    exact hsub (opt c) hle

/-- **Full employment theorem (compiler improvement)**: under the hypotheses of
`full_employment_cost`, for every computable, semantics-preserving compiler `opt`, there
exists another computable, semantics-preserving compiler `opt'` that is never worse than
`opt` and strictly improves `opt` on at least one program. -/
theorem full_employment_theorem (opt : Code → Code) (hopt : Computable opt)
    (hsound : ∀ c : Code, (opt c).eval = c.eval)
    (cost : Code → ℕ) (hcost : Computable cost)
    (c₀ : Code) (hsub : ∀ d : Code, cost d ≤ cost c₀ → d.eval = c₀.eval) :
    ∃ opt' : Code → Code,
      Computable opt' ∧
      (∀ d : Code, (opt' d).eval = d.eval) ∧
      (∀ d : Code, cost (opt' d) ≤ cost (opt d)) ∧
      (∃ c : Code, cost (opt' c) < cost (opt c)) := by
  rcases full_employment_cost opt hopt hsound cost hcost c₀ hsub with ⟨c, hc_eval, hc_cost⟩
  refine ⟨fun d => if d = c then c₀ else opt d, ?_, ?_, ?_, ⟨c, ?_⟩⟩
  · exact computable_ite_eq c c₀ hopt
  · intro d
    by_cases hd : d = c
    · subst hd
      simpa using hc_eval.symm
    · simp [hd, hsound d]
  · intro d
    by_cases hd : d = c
    · subst hd
      simpa using hc_cost.le
    · simp [hd]
  · simpa using hc_cost

/-- Corollary for a cost function with a unique minimum `c₀`: every computable,
semantics-preserving compiler can be strictly improved by another computable,
semantics-preserving compiler. -/
theorem full_employment_of_unique_min (opt : Code → Code) (hopt : Computable opt)
    (hsound : ∀ c : Code, (opt c).eval = c.eval)
    (cost : Code → ℕ) (hcost : Computable cost)
    (c₀ : Code) (hmin : ∀ d : Code, d ≠ c₀ → cost c₀ < cost d) :
    ∃ opt' : Code → Code,
      Computable opt' ∧
      (∀ d : Code, (opt' d).eval = d.eval) ∧
      (∀ d : Code, cost (opt' d) ≤ cost (opt d)) ∧
      (∃ c : Code, cost (opt' c) < cost (opt c)) := by
  refine full_employment_theorem opt hopt hsound cost hcost c₀ ?_
  intro d hd
  by_cases hdc : d = c₀
  · simp [hdc]
  · exact absurd hd (not_le_of_gt (hmin d hdc))

end FullEmployment

end
