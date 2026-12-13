/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Cramer's Theorem on Algebraic Curves

This file formalizes Cramer's theorem on algebraic curves over an arbitrary field `K`:
the space `V_d = { P : MvPolynomial (Fin 2) K | P.totalDegree ≤ d }` of bivariate
polynomials of total degree at most `d` has dimension `(d + 1) * (d + 2) / 2 = d * (d + 3) / 2 + 1`.
Consequently:
1. Through any `n = d * (d + 3) / 2` points in `K²`, there passes a nonzero algebraic curve
   of degree at most `d`.
2. When the `n` points are in general position (the evaluation map `V_d → K^n` is surjective,
   equivalently has rank `n`), the curve is unique up to a nonzero scalar multiple.

## Main definitions

* `CramerAlgebraicCurves.polySpace`: `MvPolynomial.restrictTotalDegree (Fin 2) K d`.
* `CramerAlgebraicCurves.evalMap`: evaluation linear map `V_d →ₗ[K] (Fin n → K)` at `n` points.

## Main results

* `CramerAlgebraicCurves.finrank_polySpace`:
  `Module.finrank K (polySpace K d) = (d + 1) * (d + 2) / 2`.
* `CramerAlgebraicCurves.cramer_existence`: for `n = d * (d + 3) / 2` points `p : Fin n → Fin 2 → K`,
  there exists a nonzero `P : MvPolynomial (Fin 2) K` with `P.totalDegree ≤ d` vanishing on all `p i`.
* `CramerAlgebraicCurves.cramer_uniqueness`: when `evalMap p d` is surjective (rank `n`), any two
  nonzero `P, Q` of degree `≤ d` vanishing on all `p i` satisfy `Q = c • P` for some `c : K`, `c ≠ 0`.
-/

@[expose] public section

namespace CramerAlgebraicCurves

noncomputable section

open MvPolynomial

/-- The vector space `V_d` of bivariate polynomials over `K` of total degree at most `d`. -/
abbrev polySpace (K : Type*) [Field K] (d : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  MvPolynomial.restrictTotalDegree (Fin 2) K d

private lemma card_pair_sum_le (d : ℕ) :
    Fintype.card { q : Fin (d + 1) × Fin (d + 1) // q.1.1 + q.2.1 ≤ d } =
      (d + 1) * (d + 2) / 2 := by
  induction d with
  | zero =>
    have he : { q : Fin 1 × Fin 1 // q.1.1 + q.2.1 ≤ 0 } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨(0, 0), le_rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          ext <;> simp [Fin.eq_zero]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he, Fintype.card_unit]
  | succ d ih =>
    have he : { q : Fin (d + 2) × Fin (d + 2) // q.1.1 + q.2.1 ≤ d + 1 } ≃
        ({ q : Fin (d + 1) × Fin (d + 1) // q.1.1 + q.2.1 ≤ d } ⊕ Fin (d + 2)) :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
          if h : a.1 + b.1 ≤ d then
            Sum.inl ⟨(⟨a.1, by omega⟩, ⟨b.1, by omega⟩), h⟩
          else Sum.inr ⟨a.1, a.2⟩
        invFun := Sum.elim
          (fun ⟨q, hq⟩ => ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), Nat.le_succ_of_le hq⟩)
          (fun i => ⟨(i, ⟨d + 1 - i.1, by omega⟩), by dsimp; omega⟩)
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          dsimp
          split_ifs with h
          · rfl
          · have hab' : a.1 + b.1 ≤ d + 1 := hab
            ext <;> dsimp
            omega
        right_inv := fun s => by
          rcases s with ⟨⟨a, b⟩, hq⟩ | ⟨i, hi⟩
          · dsimp
            have hq' : a.1 + b.1 ≤ d := hq
            simp [hq']
          · dsimp
            split_ifs with h
            · omega
            · rfl }
    rw [Fintype.card_congr he, Fintype.card_sum, Fintype.card_fin, ih]
    have h_even : 2 ∣ (d + 1) * (d + 2) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨(2 * k + 1) * (k + 1), ?_⟩; ring
      · refine ⟨(k + 1) * (2 * k + 3), ?_⟩; ring
    have h_even' : 2 ∣ (d + 2) * (d + 3) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨(k + 1) * (2 * k + 3), ?_⟩; ring
      · refine ⟨(2 * k + 3) * (k + 2), ?_⟩; ring
    rcases h_even with ⟨m, hm⟩
    rcases h_even' with ⟨m', hm'⟩
    rw [hm, hm', Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
    have h_rel : m' = m + (d + 2) := by nlinarith
    omega

private lemma card_finsupp_sum_le (d : ℕ)
    [Fintype { s : Fin 2 →₀ ℕ // s.sum (fun _ e => e) ≤ d }] :
    Fintype.card { s : Fin 2 →₀ ℕ // s.sum (fun _ e => e) ≤ d } = (d + 1) * (d + 2) / 2 := by
  let e : { s : Fin 2 →₀ ℕ // s.sum (fun _ e => e) ≤ d } ≃
      { q : Fin (d + 1) × Fin (d + 1) // q.1.1 + q.2.1 ≤ d } :=
    { toFun := fun ⟨s, hs⟩ =>
        have hsum : s.sum (fun _ e => e) = s 0 + s 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hs' : s 0 + s 1 ≤ d := by linarith
        ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs'⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨Finsupp.single 0 a.1 + Finsupp.single 1 b.1, by
          have hsum : (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) b.1).sum
              (fun _ e => e) = a.1 + b.1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
            simp
          linarith⟩
      left_inv := fun ⟨s, hs⟩ => by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        ext <;> simp }
  rw [Fintype.card_congr e, card_pair_sum_le]

theorem degree_dim_identity (d : ℕ) :
    (d + 1) * (d + 2) / 2 = d * (d + 3) / 2 + 1 := by
  have h_even : 2 ∣ d * (d + 3) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k + 3), ?_⟩; ring
    · refine ⟨(2 * k + 1) * (k + 2), ?_⟩; ring
  have h_even' : 2 ∣ (d + 1) * (d + 2) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(2 * k + 1) * (k + 1), ?_⟩; ring
    · refine ⟨(k + 1) * (2 * k + 3), ?_⟩; ring
  rcases h_even with ⟨m, hm⟩
  rcases h_even' with ⟨m', hm'⟩
  rw [hm, hm', Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
  have h_rel : m' = m + 1 := by nlinarith
  omega

/-- The dimension of `V_d = { P : MvPolynomial (Fin 2) K | P.totalDegree ≤ d }` over `K`
is `(d + 1) * (d + 2) / 2` (equivalently `d * (d + 3) / 2 + 1`). -/
theorem finrank_polySpace (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (polySpace K d) = (d + 1) * (d + 2) / 2 := by
  let S : Set (Fin 2 →₀ ℕ) := { s : Fin 2 →₀ ℕ | s.sum (fun _ e => e) ≤ d }
  have hfin : Finite S := by
    let e : S ≃ { q : Fin (d + 1) × Fin (d + 1) // q.1.1 + q.2.1 ≤ d } :=
      { toFun := fun ⟨s, hs⟩ =>
          have hsum : s.sum (fun _ e => e) = s 0 + s 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          have hs' : s 0 + s 1 ≤ d := by dsimp [S] at hs; linarith
          ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs'⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ =>
          ⟨Finsupp.single 0 a.1 + Finsupp.single 1 b.1, by
            have hsum : (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) b.1).sum
                (fun _ e => e) = a.1 + b.1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
              simp
            dsimp [S]
            linarith⟩
        left_inv := fun ⟨s, hs⟩ => by ext i; fin_cases i <;> simp
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => by ext <;> simp }
    exact Finite.of_equiv _ e.symm
  let _instF : Fintype S := Fintype.ofFinite S
  let b := MvPolynomial.basisRestrictSupport K S
  change Module.finrank K (restrictSupport K S) = (d + 1) * (d + 2) / 2
  rw [Module.finrank_eq_card_basis b]
  exact card_finsupp_sum_le d

/-- The `K`-linear evaluation map `V_d →ₗ[K] (Fin n → K)` at `n` points `p : Fin n → Fin 2 → K`. -/
def evalMap {K : Type*} [Field K] {n : ℕ} (p : Fin n → Fin 2 → K) (d : ℕ) :
    polySpace K d →ₗ[K] (Fin n → K) where
  toFun P i := MvPolynomial.eval (p i) P.1
  map_add' P Q := by ext i; simp
  map_smul' c P := by ext i; simp

/-- **Cramer's theorem on algebraic curves (existence)**:
for any `n = d * (d + 3) / 2` points `p : Fin n → Fin 2 → K`, there exists a nonzero
bivariate polynomial `P : MvPolynomial (Fin 2) K` with `P.totalDegree ≤ d` vanishing at all `p i`. -/
theorem cramer_existence {K : Type*} [Field K] (d : ℕ)
    (p : Fin (d * (d + 3) / 2) → Fin 2 → K) :
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ i : Fin (d * (d + 3) / 2), MvPolynomial.eval (p i) P = 0 := by
  have h_dim : Module.finrank K (Fin (d * (d + 3) / 2) → K) <
      Module.finrank K (polySpace K d) := by
    rw [Module.finrank_fin_fun, finrank_polySpace, degree_dim_identity]
    omega
  have h_not_inj : ¬ Function.Injective (evalMap p d) := by
    intro hinj
    have h_le := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at h_not_inj
  push Not at h_not_inj
  rcases h_not_inj with ⟨⟨P, hP_mem⟩, hP_eval, hP_ne⟩
  refine ⟨P, ?_, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP_mem, fun i => ?_⟩
  · intro h0
    apply hP_ne
    ext
    simp [h0]
  · exact congrFun hP_eval i

/-- **Cramer's theorem on algebraic curves (uniqueness in general position)**:
if `n = d * (d + 3) / 2` points `p : Fin n → Fin 2 → K` are in general position
(i.e. `evalMap p d` is surjective), then any two nonzero polynomials `P, Q` of total degree `≤ d`
vanishing at all `p i` are nonzero scalar multiples of each other. -/
theorem cramer_uniqueness {K : Type*} [Field K] (d : ℕ)
    (p : Fin (d * (d + 3) / 2) → Fin 2 → K)
    (h_surj : Function.Surjective (evalMap p d))
    {P Q : MvPolynomial (Fin 2) K}
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ d) (hP_van : ∀ i, MvPolynomial.eval (p i) P = 0)
    (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ d) (hQ_van : ∀ i, MvPolynomial.eval (p i) Q = 0) :
    ∃ c : K, c ≠ 0 ∧ Q = c • P := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker (evalMap p d)
  have h_range : LinearMap.range (evalMap p d) = ⊤ :=
    LinearMap.range_eq_top.mpr h_surj
  rw [h_range, finrank_top, Module.finrank_fin_fun, finrank_polySpace, degree_dim_identity] at h_rn
  have h_ker_dim : Module.finrank K (LinearMap.ker (evalMap p d)) = 1 := by omega
  let P' : polySpace K d := ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP_deg⟩
  let Q' : polySpace K d := ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hQ_deg⟩
  have hP'_ne : P' ≠ 0 := by
    intro h0
    apply hP_ne
    exact congrArg Subtype.val h0
  have hP'_ker : P' ∈ LinearMap.ker (evalMap p d) := by
    rw [LinearMap.mem_ker]
    ext i
    exact hP_van i
  have hQ'_ker : Q' ∈ LinearMap.ker (evalMap p d) := by
    rw [LinearMap.mem_ker]
    ext i
    exact hQ_van i
  have h_span_le : Submodule.span K {P'} ≤ LinearMap.ker (evalMap p d) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hP'_ker)
  have h_span_eq : Submodule.span K {P'} = LinearMap.ker (evalMap p d) := by
    refine Submodule.eq_of_le_of_finrank_eq h_span_le ?_
    rw [finrank_span_singleton hP'_ne, h_ker_dim]
  have hQ'_span : Q' ∈ Submodule.span K {P'} := h_span_eq ▸ hQ'_ker
  rcases Submodule.mem_span_singleton.mp hQ'_span with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    apply hQ_ne
    exact (congrArg Subtype.val hc).symm
  refine ⟨c, hc_ne, ?_⟩
  exact (congrArg Subtype.val hc).symm

end

end CramerAlgebraicCurves
