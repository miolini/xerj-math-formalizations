module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buckingham π theorem

This file proves the Buckingham π theorem (`Q999783` in the Xerj Math observatory / Mathlib 1000+
list) of dimensional analysis:

* `BuckinghamPi.scale`: the dimensional scaling action
  `(scale A lam x) j = (∏ i : Fin k, (lam i) ^ (A i j)) * x j` of positive unit-change factors
  `lam : Fin k → ℝ` on positive physical quantities `x : Fin n → ℝ`.
* `BuckinghamPi.monomial`: the power-law monomial `∏ j : Fin n, (x j) ^ (v j)`.
* `BuckinghamPi.buckingham_pi`: for any dimensional exponent matrix `A : Matrix (Fin k) (Fin n) ℝ`
  and any dimensionally invariant function `f : {x : Fin n → ℝ // ∀ j, 0 < x j} → β`, there exist
  `p = n - A.rank` linearly independent vectors `v : Fin p → (Fin n → ℝ)` in
  `LinearMap.ker A.mulVecLin` and a function `Φ : (Fin p → ℝ) → β` such that:
  1. every dimensionless group `π_m x = monomial (v m) x` is dimensionally invariant, and
  2. `f x = Φ (fun m => monomial (v m) x.1)` for every positive `x`.
* `BuckinghamPi.buckingham_pi_zero_iff`: equation form (`f x = 0 ↔ Φ (π x) = 0`).
-/

open Finset
open scoped Matrix

public section

namespace BuckinghamPi

/-- Dimensional scaling action of unit-change factors `lam : Fin k → ℝ` on physical quantities
`x : Fin n → ℝ` with dimensional exponent matrix `A : Matrix (Fin k) (Fin n) ℝ`:
`(scale A lam x) j = (∏ i : Fin k, (lam i) ^ (A i j)) * x j`. -/
noncomputable def scale {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (lam : Fin k → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (∏ i : Fin k, (lam i) ^ (A i j)) * x j

/-- Power-law monomial `∏ j : Fin n, (x j) ^ (v j)` associated with exponent vector `v : Fin n → ℝ`. -/
noncomputable def monomial {n : ℕ} (v x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, (x j) ^ (v j)

/-- Positive unit-change factors preserve positivity of physical quantities. -/
theorem scale_pos {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    ∀ j, 0 < scale A lam x j := by
  intro j
  unfold scale
  refine mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hlam i) _) (hx j)

/-- A monomial is positive on positive physical quantities. -/
theorem monomial_pos {n : ℕ} (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    0 < monomial v x :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) _

end BuckinghamPi

end

namespace BuckinghamPi

section Helpers

private lemma log_scale {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (j : Fin n) :
    Real.log (scale A lam x j) =
      Aᵀ.mulVec (fun i => Real.log (lam i)) j + Real.log (x j) := by
  unfold scale
  have hprod_pos : 0 < ∏ i : Fin k, (lam i) ^ (A i j) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hlam i) _
  rw [Real.log_mul hprod_pos.ne' (hx j).ne',
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hlam i) _).ne']
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_rpow (hlam i), mul_comm]

private lemma log_monomial {n : ℕ} (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    Real.log (monomial v x) = dotProduct v (fun j => Real.log (x j)) := by
  unfold monomial
  rw [Real.log_prod fun j _ => (Real.rpow_pos_of_pos (hx j) _).ne']
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_rpow (hx j)]

private lemma monomial_scale_eq_of_mem_ker {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : A.mulVec v = 0)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    monomial v (scale A lam x) = monomial v x := by
  have hpos1 : 0 < monomial v (scale A lam x) := monomial_pos v (scale_pos A hlam hx)
  have hpos2 : 0 < monomial v x := monomial_pos v hx
  apply Real.log_injOn_pos hpos1 hpos2
  rw [log_monomial v (scale_pos A hlam hx), log_monomial v hx]
  have hlog : (fun j => Real.log (scale A lam x j)) =
      Aᵀ.mulVec (fun i => Real.log (lam i)) + (fun j => Real.log (x j)) := by
    ext j; exact log_scale A hlam hx j
  rw [hlog, dotProduct_add]
  have hzero : dotProduct v (Aᵀ.mulVec (fun i => Real.log (lam i))) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hv, zero_dotProduct]
  rw [hzero, zero_add]

/-- Core linear-algebraic lemma: for any matrix `A : Matrix (Fin k) (Fin n) ℝ` and any basis
`v : Fin (n - A.rank) → (Fin n → ℝ)` of `LinearMap.ker A.mulVecLin`, a vector `y : Fin n → ℝ`
is orthogonal to every `v m` if and only if `y` lies in `LinearMap.range Aᵀ.mulVecLin`. -/
private lemma forall_dotProduct_eq_zero_iff_mem_range_transpose {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ)
    {v : Fin (n - A.rank) → (Fin n → ℝ)}
    (hli : LinearIndependent ℝ v)
    (hker : ∀ m, A.mulVec (v m) = 0)
    (y : Fin n → ℝ) :
    (∀ m, dotProduct (v m) y = 0) ↔ y ∈ LinearMap.range Aᵀ.mulVecLin := by
  let p := n - A.rank
  let V : Matrix (Fin p) (Fin n) ℝ := Matrix.of v
  have hiff_ker : (∀ m, dotProduct (v m) y = 0) ↔ y ∈ LinearMap.ker V.mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, V]
    exact ⟨fun h => funext h, fun h m => congrFun h m⟩
  rw [hiff_ker]
  -- Show `LinearMap.range Aᵀ.mulVecLin = LinearMap.ker V.mulVecLin` via inclusion + equal finrank.
  have hle : LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.ker V.mulVecLin := by
    rintro z ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    ext m
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, V, Matrix.of_apply, Pi.zero_apply]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hker m, zero_dotProduct]
  have hrank_le : A.rank ≤ n := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.range_mulVecLin, Matrix.finrank_span_range_col] at h
    omega
  have hVt_inj : Function.Injective Vᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : ∑ m : Fin p, c m • v m = 0 := by
      ext j
      have hj := congrFun hc j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        V, Matrix.of_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      simpa [mul_comm] using hj
    have hc0 := (Fintype.linearIndependent_iff.mp hli) c hsum
    exact funext hc0
  have hV_rank : V.rank = p := by
    rw [← Matrix.rank_transpose V, ← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin,
      LinearMap.finrank_range_of_inj hVt_inj, Module.finrank_fin_fun]
  have hker_dim : Module.finrank ℝ (LinearMap.ker V.mulVecLin) = A.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.range_mulVecLin, Matrix.finrank_span_range_col, hV_rank] at h
    omega
  have hrange_dim : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Matrix.rank_transpose]
  have heq : LinearMap.range Aᵀ.mulVecLin = LinearMap.ker V.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange_dim.trans hker_dim.symm)
  rw [heq]

end Helpers

end BuckinghamPi

public section

namespace BuckinghamPi

/-- **Buckingham π theorem**: given a dimensional exponent matrix `A : Matrix (Fin k) (Fin n) ℝ`
and any dimensionally invariant function `f : {x : Fin n → ℝ // ∀ j, 0 < x j} → β`, there exist
`p = n - A.rank` linearly independent vectors `v : Fin p → (Fin n → ℝ)` in
`LinearMap.ker A.mulVecLin` and a function `Φ : (Fin p → ℝ) → β` such that:
1. every dimensionless monomial `monomial (v m)` is dimensionally invariant under `scale A`, and
2. `f x = Φ (fun m => monomial (v m) x.1)` for every positive `x`. -/
theorem buckingham_pi {k n : ℕ} {β : Type*} (A : Matrix (Fin k) (Fin n) ℝ)
    (f : {x : Fin n → ℝ // ∀ j, 0 < x j} → β)
    (hinv : ∀ (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) (x : {x : Fin n → ℝ // ∀ j, 0 < x j}),
      f ⟨scale A lam x.1, scale_pos A hlam x.2⟩ = f x) :
    ∃ (v : Fin (n - A.rank) → (Fin n → ℝ)) (Φ : (Fin (n - A.rank) → ℝ) → β),
      LinearIndependent ℝ v ∧
      (∀ m, A.mulVec (v m) = 0) ∧
      (∀ (m : Fin (n - A.rank)) (lam : Fin k → ℝ), (∀ i, 0 < lam i) →
        ∀ (x : Fin n → ℝ), (∀ j, 0 < x j) →
          monomial (v m) (scale A lam x) = monomial (v m) x) ∧
      (∀ x : {x : Fin n → ℝ // ∀ j, 0 < x j}, f x = Φ (fun m => monomial (v m) x.1)) := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n - A.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.range_mulVecLin, Matrix.finrank_span_range_col] at h
    omega
  let b : Module.Basis (Fin (n - A.rank)) ℝ (LinearMap.ker A.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker A.mulVecLin) hker_dim
  let v : Fin (n - A.rank) → (Fin n → ℝ) := fun m => (b m).1
  have hli : LinearIndependent ℝ v :=
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hker : ∀ m, A.mulVec (v m) = 0 := fun m => (b m).2
  let π : {x : Fin n → ℝ // ∀ j, 0 < x j} → (Fin (n - A.rank) → ℝ) :=
    fun x m => monomial (v m) x.1
  -- Key factorization: if `π x = π x'`, then `x'` is a dimensional rescaling of `x`, so `f x = f x'`.
  have hfactor : ∀ x x' : {x : Fin n → ℝ // ∀ j, 0 < x j}, π x = π x' → f x = f x' := by
    intro x x' hπ
    have hdot : ∀ m, dotProduct (v m) (fun j => Real.log (x'.1 j) - Real.log (x.1 j)) = 0 := by
      intro m
      have hm := congrFun hπ m
      have hlog := congrArg Real.log hm
      simp only [π] at hlog
      rw [log_monomial (v m) x.2, log_monomial (v m) x'.2] at hlog
      have hsub : (fun j => Real.log (x'.1 j) - Real.log (x.1 j)) =
          (fun j => Real.log (x'.1 j)) - (fun j => Real.log (x.1 j)) := rfl
      rw [hsub, dotProduct_sub, hlog, sub_self]
    have hmem : (fun j => Real.log (x'.1 j) - Real.log (x.1 j)) ∈ LinearMap.range Aᵀ.mulVecLin :=
      (forall_dotProduct_eq_zero_iff_mem_range_transpose A hli hker _).mp hdot
    obtain ⟨u, hu⟩ := hmem
    let lam : Fin k → ℝ := fun i => Real.exp (u i)
    have hlam : ∀ i, 0 < lam i := fun i => Real.exp_pos (u i)
    have hscale_eq : scale A lam x.1 = x'.1 := by
      ext j
      apply Real.log_injOn_pos (scale_pos A hlam x.2 j) (x'.2 j)
      rw [log_scale A hlam x.2 j]
      have hlog_lam : (fun i => Real.log (lam i)) = u := by
        ext i; exact Real.log_exp (u i)
      rw [hlog_lam]
      have huj := congrFun hu j
      simp only [Matrix.mulVecLin_apply] at huj
      linarith
    have hx'_eq : x' = ⟨scale A lam x.1, scale_pos A hlam x.2⟩ := Subtype.ext hscale_eq.symm
    rw [hx'_eq, hinv lam hlam x]
  classical
  let x₀ : {x : Fin n → ℝ // ∀ j, 0 < x j} := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  let Φ : (Fin (n - A.rank) → ℝ) → β := fun y =>
    if h : ∃ x, π x = y then f h.choose else f x₀
  refine ⟨v, Φ, hli, hker, ?_, ?_⟩
  · intro m lam hlam x hx
    exact monomial_scale_eq_of_mem_ker (hker m) hlam hx
  · intro x
    change f x = Φ (π x)
    have hex : ∃ x', π x' = π x := ⟨x, rfl⟩
    simp only [Φ, hex, ↓reduceDIte]
    exact hfactor x hex.choose hex.choose_spec.symm

/-- **Buckingham π theorem (equation form)**: for a dimensionally invariant physical law
`f x = 0` (`f : {x : Fin n → ℝ // ∀ j, 0 < x j} → ℝ`), there exist `p = n - A.rank` independent
dimensionless monomials `π_m` and a function `Φ : (Fin p → ℝ) → ℝ` such that
`f x = 0 ↔ Φ (fun m => monomial (v m) x.1) = 0` for all positive `x`. -/
theorem buckingham_pi_zero_iff {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (f : {x : Fin n → ℝ // ∀ j, 0 < x j} → ℝ)
    (hinv : ∀ (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) (x : {x : Fin n → ℝ // ∀ j, 0 < x j}),
      f ⟨scale A lam x.1, scale_pos A hlam x.2⟩ = f x) :
    ∃ (v : Fin (n - A.rank) → (Fin n → ℝ)) (Φ : (Fin (n - A.rank) → ℝ) → ℝ),
      LinearIndependent ℝ v ∧
      (∀ m, A.mulVec (v m) = 0) ∧
      (∀ (m : Fin (n - A.rank)) (lam : Fin k → ℝ), (∀ i, 0 < lam i) →
        ∀ (x : Fin n → ℝ), (∀ j, 0 < x j) →
          monomial (v m) (scale A lam x) = monomial (v m) x) ∧
      (∀ x : {x : Fin n → ℝ // ∀ j, 0 < x j},
        f x = 0 ↔ Φ (fun m => monomial (v m) x.1) = 0) := by
  obtain ⟨v, Φ, hli, hker, hmon, hfac⟩ := buckingham_pi A f hinv
  exact ⟨v, Φ, hli, hker, hmon, fun x => by rw [hfac x]⟩

end BuckinghamPi

end
