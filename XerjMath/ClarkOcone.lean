/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Fintype.BigOperators

/-!
# Discrete Clark-Ocone Theorem (Malliavin Calculus on the Hypercube)

This file formalizes the discrete Clark-Ocone theorem on the Boolean hypercube
`Fin n → Bool` under the uniform probability measure, together with the martingale
difference orthogonality, variance identity, and the Poincaré / Efron-Stein inequality.

## Main definitions

* `ClarkOcone.rademacher`: the Rademacher random variable `true ↦ 1`, `false ↦ -1`.
* `ClarkOcone.expectation`, `ClarkOcone.variance`: uniform expectation and variance on `Fin n → Bool`.
* `ClarkOcone.condExp`: conditional expectation `𝔼[f | ℱ_k]` given coordinates `< k`.
* `ClarkOcone.malliavinDeriv`: discrete Malliavin derivative
  `D_k f(ω) = (f(ω^{k↦true}) - f(ω^{k↦false})) / 2`.

## Main results

* `ClarkOcone.condExp_step_sub`: `𝔼[f | ℱ_{k+1}] - 𝔼[f | ℱ_k] = 𝔼[D_k f | ℱ_k] * r_k`.
* `ClarkOcone.clark_ocone`: `f ω = 𝔼[f] + ∑ k : Fin n, 𝔼[D_k f | ℱ_k](ω) * rademacher (ω k)`.
* `ClarkOcone.clark_ocone_variance`: `Var(f) = ∑ k : Fin n, 𝔼[(𝔼[D_k f | ℱ_k])^2]`.
* `ClarkOcone.poincare_inequality`: `Var(f) ≤ ∑ k : Fin n, 𝔼[(D_k f)^2]`.
-/

@[expose] public section

namespace ClarkOcone

noncomputable section

/-- The Rademacher variable on `Bool`: `true ↦ 1`, `false ↦ -1`. -/
def rademacher (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem rademacher_true : rademacher true = 1 := rfl

@[simp]
theorem rademacher_false : rademacher false = -1 := rfl

@[simp]
theorem rademacher_sq (b : Bool) : rademacher b ^ 2 = 1 := by
  cases b <;> simp [rademacher]

theorem rademacher_not (b : Bool) : rademacher (!b) = -rademacher b := by
  cases b <;> simp [rademacher]

/-- One-bit Fourier expansion on `Bool`:
`g b = (g true + g false) / 2 + ((g true - g false) / 2) * rademacher b`. -/
theorem bool_fourier_expansion (g : Bool → ℝ) (b : Bool) :
    g b = (g true + g false) / 2 + ((g true - g false) / 2) * rademacher b := by
  cases b <;> simp [rademacher] <;> ring

/-- Uniform expectation on the discrete hypercube `Fin n → Bool`. -/
def expectation {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ ω : Fin n → Bool, f ω) / (2 ^ n : ℝ)

/-- Uniform variance on the discrete hypercube `Fin n → Bool`. -/
def variance {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  expectation (fun ω => (f ω - expectation f) ^ 2)

theorem expectation_const {n : ℕ} (c : ℝ) : expectation (fun _ : Fin n → Bool => c) = c := by
  simp only [expectation, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2]

theorem expectation_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    expectation (fun ω => f ω + g ω) = expectation f + expectation g := by
  simp only [expectation, Finset.sum_add_distrib, add_div]

theorem expectation_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    expectation (fun ω => f ω - g ω) = expectation f - expectation g := by
  simp only [expectation, Finset.sum_sub_distrib, sub_div]

theorem expectation_smul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    expectation (fun ω => c * f ω) = c * expectation f := by
  simp only [expectation, ← Finset.mul_sum, mul_div_assoc]

theorem expectation_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    expectation (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expectation (f i) := by
  simp only [expectation, Finset.sum_comm (s := Finset.univ) (t := s),
    div_eq_mul_inv, Finset.sum_mul]

theorem expectation_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ expectation f :=
  div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) (by positivity)

theorem expectation_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    expectation f ≤ expectation g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hfg ω) (by positivity)

/-- Conditional expectation `𝔼[f | ℱ_k]` given coordinates `j < k`, averaging uniformly
over coordinates `j ≥ k`. -/
def condExp {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) : ℝ :=
  (∑ τ : {j : Fin n // k ≤ (j : ℕ)} → Bool,
    f (fun j => if h : k ≤ (j : ℕ) then τ ⟨j, h⟩ else ω j)) /
    (2 ^ Fintype.card {j : Fin n // k ≤ (j : ℕ)} : ℝ)

/-- Discrete Malliavin derivative along coordinate `k : Fin n`:
`D_k f(ω) = (f(ω^{k↦true}) - f(ω^{k↦false})) / 2`. -/
def malliavinDeriv {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) : ℝ :=
  (f (Function.update ω k true) - f (Function.update ω k false)) / 2

theorem malliavinDeriv_update {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ)
    (ω : Fin n → Bool) (b : Bool) :
    malliavinDeriv k f (Function.update ω k b) = malliavinDeriv k f ω := by
  simp [malliavinDeriv, Function.update_idem]

theorem condExp_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    condExp 0 f ω = expectation f := by
  let e0 : {j : Fin n // 0 ≤ (j : ℕ)} ≃ Fin n :=
    ⟨fun j => j.1, fun j => ⟨j, Nat.zero_le _⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  let e : ({j : Fin n // 0 ≤ (j : ℕ)} → Bool) ≃ (Fin n → Bool) :=
    Equiv.arrowCongr e0 (Equiv.refl Bool)
  have hcard : Fintype.card {j : Fin n // 0 ≤ (j : ℕ)} = n :=
    (Fintype.card_congr e0).trans (Fintype.card_fin n)
  simp only [condExp, expectation]
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv e _ f fun τ => ?_
  congr 1

theorem condExp_self {n : ℕ} (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    condExp n f ω = f ω := by
  have hempty : IsEmpty {j : Fin n // n ≤ (j : ℕ)} :=
    ⟨fun ⟨j, hj⟩ => absurd hj (not_le_of_gt j.isLt)⟩
  simp only [condExp, Fintype.card_eq_zero, pow_zero, div_one]
  have hsum : (∑ τ : {j : Fin n // n ≤ (j : ℕ)} → Bool,
      f (fun j => if h : n ≤ (j : ℕ) then τ ⟨j, h⟩ else ω j)) = f ω := by
    have huniq : Unique ({j : Fin n // n ≤ (j : ℕ)} → Bool) := Unique.mk' _
    rw [Fintype.sum_unique]
    congr 1
    ext j
    simp [not_le_of_gt j.isLt]
  exact hsum

private def splitTailEquiv {n : ℕ} (k : Fin n) :
    ({j : Fin n // (k : ℕ) ≤ (j : ℕ)} → Bool) ≃
      (Bool × ({j : Fin n // (k : ℕ) + 1 ≤ (j : ℕ)} → Bool)) where
  toFun τ := (τ ⟨k, le_rfl⟩, fun j => τ ⟨j.1, Nat.le_trans (Nat.le_succ _) j.2⟩)
  invFun p j := if h : (j : ℕ) = (k : ℕ) then p.1
    else p.2 ⟨j.1, Nat.lt_of_le_of_ne j.2 (Ne.symm h)⟩
  left_inv τ := by
    ext ⟨j, hj⟩
    dsimp
    split_ifs with h
    · have hj_eq : j = k := Fin.ext h
      subst hj_eq
      rfl
    · rfl
  right_inv p := by
    ext1
    · simp
    · ext ⟨j, hj⟩
      dsimp
      have hne : (j : ℕ) ≠ (k : ℕ) := by omega
      simp [hne]

private lemma condExp_split {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    condExp (k : ℕ) f ω =
      (condExp ((k : ℕ) + 1) f (Function.update ω k true) +
       condExp ((k : ℕ) + 1) f (Function.update ω k false)) / 2 := by
  simp only [condExp]
  have hcard : Fintype.card {j : Fin n // (k : ℕ) ≤ (j : ℕ)} =
      Fintype.card {j : Fin n // (k : ℕ) + 1 ≤ (j : ℕ)} + 1 := by
    have h1 := Fintype.card_congr (splitTailEquiv k)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun] at h1
    have hc : (2 : ℕ) ^ Fintype.card {j : Fin n // (k : ℕ) ≤ (j : ℕ)} =
        2 ^ (Fintype.card {j : Fin n // (k : ℕ) + 1 ≤ (j : ℕ)} + 1) :=
      h1.trans (pow_succ' 2 _).symm
    exact Nat.pow_right_injective (by norm_num) hc
  have hsum :
      (∑ τ : {j : Fin n // (k : ℕ) ≤ (j : ℕ)} → Bool,
        f (fun j => if h : (k : ℕ) ≤ (j : ℕ) then τ ⟨j, h⟩ else ω j)) =
      (∑ τ' : {j : Fin n // (k : ℕ) + 1 ≤ (j : ℕ)} → Bool,
        f (fun j => if h : (k : ℕ) + 1 ≤ (j : ℕ) then τ' ⟨j, h⟩ else Function.update ω k true j)) +
      (∑ τ' : {j : Fin n // (k : ℕ) + 1 ≤ (j : ℕ)} → Bool,
        f (fun j => if h : (k : ℕ) + 1 ≤ (j : ℕ) then τ' ⟨j, h⟩ else Function.update ω k false j)) := by
    rw [Fintype.sum_equiv (splitTailEquiv k) _
      (fun p => f (fun j => if h : (k : ℕ) ≤ (j : ℕ) then
        (if hjk : (j : ℕ) = (k : ℕ) then p.1
          else p.2 ⟨j, Nat.lt_of_le_of_ne h (Ne.symm hjk)⟩) else ω j))
      (fun τ => by
        congr 1
        ext j
        dsimp [splitTailEquiv]
        split_ifs with h1 hjk
        · have : j = k := Fin.ext hjk
          subst this
          rfl
        · rfl
        · rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · refine Finset.sum_congr rfl fun τ' _ => ?_
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp [Function.update_self]
      · have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
        by_cases hle : (k : ℕ) ≤ (j : ℕ)
        · have hle1 : (k : ℕ) + 1 ≤ (j : ℕ) := Nat.lt_of_le_of_ne hle (Ne.symm hne)
          simp [hle, hne, hle1]
        · have hle1 : ¬ (k : ℕ) + 1 ≤ (j : ℕ) := fun h => hle (Nat.le_trans (Nat.le_succ _) h)
          simp [hle, hle1, Function.update_of_ne hjk]
    · refine Finset.sum_congr rfl fun τ' _ => ?_
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp [Function.update_self]
      · have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
        by_cases hle : (k : ℕ) ≤ (j : ℕ)
        · have hle1 : (k : ℕ) + 1 ≤ (j : ℕ) := Nat.lt_of_le_of_ne hle (Ne.symm hne)
          simp [hle, hne, hle1]
        · have hle1 : ¬ (k : ℕ) + 1 ≤ (j : ℕ) := fun h => hle (Nat.le_trans (Nat.le_succ _) h)
          simp [hle, hle1, Function.update_of_ne hjk]
  rw [hcard, hsum, pow_succ]
  ring

theorem condExp_eq_of_lt {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ)
    {ω ω' : Fin n → Bool} (h : ∀ j : Fin n, (j : ℕ) < k → ω' j = ω j) :
    condExp k f ω' = condExp k f ω := by
  simp only [condExp]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  ext j
  split_ifs with hj
  · rfl
  · exact h j (Nat.lt_of_not_ge hj)

/-- Martingale difference identity:
`𝔼[f | ℱ_{k+1}] - 𝔼[f | ℱ_k] = 𝔼[D_k f | ℱ_k] * rademacher (ω k)`. -/
theorem condExp_step_sub {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    condExp ((k : ℕ) + 1) f ω - condExp (k : ℕ) f ω =
      condExp (k : ℕ) (malliavinDeriv k f) ω * rademacher (ω k) := by
  have h_split := condExp_split k f ω
  have h_deriv : condExp (k : ℕ) (malliavinDeriv k f) ω =
      (condExp ((k : ℕ) + 1) f (Function.update ω k true) -
       condExp ((k : ℕ) + 1) f (Function.update ω k false)) / 2 := by
    have hs := condExp_split k (fun ω' => f (Function.update ω' k true)) ω
    have hs2 := condExp_split k (fun ω' => f (Function.update ω' k false)) ω
    have h_true_eq : ∀ b : Bool,
        condExp ((k : ℕ) + 1) (fun ω' => f (Function.update ω' k true)) (Function.update ω k b) =
        condExp ((k : ℕ) + 1) f (Function.update ω k true) := by
      intro b
      simp only [condExp]
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp [Function.update_self]
      · simp [Function.update_of_ne hjk]
    have h_false_eq : ∀ b : Bool,
        condExp ((k : ℕ) + 1) (fun ω' => f (Function.update ω' k false)) (Function.update ω k b) =
        condExp ((k : ℕ) + 1) f (Function.update ω k false) := by
      intro b
      simp only [condExp]
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp [Function.update_self]
      · simp [Function.update_of_ne hjk]
    have h_sub_ce : condExp (k : ℕ) (malliavinDeriv k f) ω =
        (condExp (k : ℕ) (fun ω' => f (Function.update ω' k true)) ω -
         condExp (k : ℕ) (fun ω' => f (Function.update ω' k false)) ω) / 2 := by
      simp only [condExp, malliavinDeriv, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
      ring
    rw [h_sub_ce, hs, hs2, h_true_eq true, h_true_eq false, h_false_eq true, h_false_eq false]
    ring
  rw [h_split, h_deriv]
  let g : Bool → ℝ := fun b => condExp ((k : ℕ) + 1) f (Function.update ω k b)
  have h_self : condExp ((k : ℕ) + 1) f ω = g (ω k) := by
    dsimp [g]
    rw [Function.update_eq_self]
  rw [h_self]
  have hbf := bool_fourier_expansion g (ω k)
  linarith

/-- **Discrete Clark-Ocone theorem**: every function `f : (Fin n → Bool) → ℝ` equals
`𝔼[f] + ∑ k : Fin n, 𝔼[D_k f | ℱ_k] * r_k`. -/
theorem clark_ocone {n : ℕ} (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    f ω = expectation f + ∑ k : Fin n, condExp (k : ℕ) (malliavinDeriv k f) ω * rademacher (ω k) := by
  have h_sum : ∑ k : Fin n, condExp (k : ℕ) (malliavinDeriv k f) ω * rademacher (ω k) =
      ∑ k ∈ Finset.range n, (condExp (k + 1) f ω - condExp k f ω) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => condExp (k + 1) f ω - condExp k f ω)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (condExp_step_sub k f ω).symm
  rw [h_sum, Finset.sum_range_sub (fun k => condExp k f ω) n, condExp_self, condExp_zero]
  ring

theorem expectation_flip_invariant {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    expectation (fun ω => f (Function.update ω k (!ω k))) = expectation f := by
  simp only [expectation]
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω => Function.update ω k (!ω k)
      invFun := fun ω => Function.update ω k (!ω k)
      left_inv := fun ω => by
        ext j
        by_cases h : j = k
        · subst h; simp [Function.update_self]
        · simp [Function.update_of_ne h]
      right_inv := fun ω => by
        ext j
        by_cases h : j = k
        · subst h; simp [Function.update_self]
        · simp [Function.update_of_ne h] }
  exact Fintype.sum_equiv e (fun ω => f (Function.update ω k (!ω k))) f (fun _ => rfl)

/-- Orthogonality of martingale differences in the discrete Clark-Ocone decomposition. -/
theorem clark_ocone_orthogonality {n : ℕ} (f : (Fin n → Bool) → ℝ) {k l : Fin n} (hkl : k ≠ l) :
    expectation (fun ω =>
      (condExp (k : ℕ) (malliavinDeriv k f) ω * rademacher (ω k)) *
      (condExp (l : ℕ) (malliavinDeriv l f) ω * rademacher (ω l))) = 0 := by
  wlog hlt : (k : ℕ) < (l : ℕ)
  · have hlt' : (l : ℕ) < (k : ℕ) := Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hkl.symm)
    have h := this f hkl.symm hlt'
    simpa [mul_comm] using h
  let g : (Fin n → Bool) → ℝ := fun ω =>
    (condExp (k : ℕ) (malliavinDeriv k f) ω * rademacher (ω k)) *
    (condExp (l : ℕ) (malliavinDeriv l f) ω * rademacher (ω l))
  have h_neg : ∀ ω, g (Function.update ω l (!ω l)) = -g ω := by
    intro ω
    dsimp [g]
    have hk_eq : condExp (k : ℕ) (malliavinDeriv k f) (Function.update ω l (!ω l)) =
        condExp (k : ℕ) (malliavinDeriv k f) ω := by
      refine condExp_eq_of_lt (k : ℕ) _ fun j hj => ?_
      have hjl : j ≠ l := fun h => by subst h; omega
      exact Function.update_of_ne hjl _ ω
    have hl_eq : condExp (l : ℕ) (malliavinDeriv l f) (Function.update ω l (!ω l)) =
        condExp (l : ℕ) (malliavinDeriv l f) ω := by
      refine condExp_eq_of_lt (l : ℕ) _ fun j hj => ?_
      have hjl : j ≠ l := fun h => by subst h; omega
      exact Function.update_of_ne hjl _ ω
    have hkl' : k ≠ l := hkl
    rw [hk_eq, hl_eq, Function.update_of_ne hkl', Function.update_self, rademacher_not]
    ring
  have h_inv := expectation_flip_invariant l g
  have h_neg_exp : expectation (fun ω => -g ω) = -expectation g := by
    simp only [expectation, Finset.sum_neg_distrib, neg_div]
  have h_eq : expectation g = -expectation g := by
    calc expectation g = expectation (fun ω => g (Function.update ω l (!ω l))) := h_inv.symm
      _ = expectation (fun ω => -g ω) := by simp_rw [h_neg]
      _ = -expectation g := h_neg_exp
  linarith

/-- **Variance identity** for the discrete Clark-Ocone decomposition:
`Var(f) = ∑ k : Fin n, 𝔼[(𝔼[D_k f | ℱ_k])^2]`. -/
theorem clark_ocone_variance {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f = ∑ k : Fin n, expectation (fun ω => condExp (k : ℕ) (malliavinDeriv k f) ω ^ 2) := by
  let Δ : Fin n → (Fin n → Bool) → ℝ :=
    fun k ω => condExp (k : ℕ) (malliavinDeriv k f) ω * rademacher (ω k)
  have h_diff : ∀ ω, f ω - expectation f = ∑ k : Fin n, Δ k ω := by
    intro ω
    have hc := clark_ocone f ω
    linarith
  simp only [variance]
  simp_rw [h_diff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [expectation_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [expectation_sum]
  rw [Finset.sum_eq_single k]
  · simp only [Δ, mul_pow, rademacher_sq, mul_one, ← sq]
  · intro l _ hlk
    exact clark_ocone_orthogonality f hlk.symm
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Conditional Jensen's inequality for `x ↦ x^2`:
`𝔼[(𝔼[g | ℱ_k])^2] ≤ 𝔼[g^2]`. -/
theorem expectation_condExp_sq_le {n : ℕ} (k : ℕ) (g : (Fin n → Bool) → ℝ) :
    expectation (fun ω => condExp k g ω ^ 2) ≤ expectation (fun ω => g ω ^ 2) := by
  let I := {j : Fin n // (j : ℕ) < k}
  let J := {j : Fin n // k ≤ (j : ℕ)}
  let e : (Fin n → Bool) ≃ ((I → Bool) × (J → Bool)) :=
    { toFun := fun ω => (fun i => ω i.1, fun j => ω j.1)
      invFun := fun p j => if h : k ≤ (j : ℕ) then p.2 ⟨j, h⟩ else p.1 ⟨j, Nat.lt_of_not_ge h⟩
      left_inv := fun ω => by ext j; dsimp; split_ifs <;> rfl
      right_inv := fun p => by
        ext1
        · ext ⟨i, hi⟩; simp [not_le_of_gt hi]
        · ext ⟨j, hj⟩; simp [hj] }
  have h_jensen_pt : ∀ σ : I → Bool,
      ((∑ τ : J → Bool, g (e.symm (σ, τ))) / (2 ^ Fintype.card J : ℝ)) ^ 2 ≤
        (∑ τ : J → Bool, g (e.symm (σ, τ)) ^ 2) / (2 ^ Fintype.card J : ℝ) := by
    intro σ
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (J → Bool)))
      (f := fun τ => g (e.symm (σ, τ)))
    have hcard : (Finset.univ : Finset (J → Bool)).card = 2 ^ Fintype.card J := by
      simp [Fintype.card_bool]
    rw [hcard] at hcs
    have h2pos : (0 : ℝ) < 2 ^ Fintype.card J := by positivity
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos h2pos) h2pos]
    push_cast at hcs
    nlinarith
  have hcard_n : Fintype.card I + Fintype.card J = n := by
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at h1
    rw [← pow_add] at h1
    exact (Nat.pow_right_injective (by norm_num) h1).symm
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ Fintype.card I * (2 : ℝ) ^ Fintype.card J := by
    rw [← pow_add, hcard_n]
  have h_lhs : expectation (fun ω => condExp k g ω ^ 2) =
      (∑ σ : I → Bool, ((∑ τ : J → Bool, g (e.symm (σ, τ))) / (2 ^ Fintype.card J : ℝ)) ^ 2) /
        (2 ^ Fintype.card I : ℝ) := by
    simp only [expectation]
    rw [Fintype.sum_equiv e (fun ω => condExp k g ω ^ 2)
      (fun p => condExp k g (e.symm p) ^ 2) (fun ω => by simp)]
    rw [Fintype.sum_prod_type]
    have h_const : ∀ (σ : I → Bool) (τ : J → Bool),
        condExp k g (e.symm (σ, τ)) =
          (∑ τ' : J → Bool, g (e.symm (σ, τ'))) / (2 ^ Fintype.card J : ℝ) := by
      intro σ τ
      simp only [condExp]
      congr 1
      refine Finset.sum_congr rfl fun τ' _ => ?_
      congr 1
      ext j
      dsimp [e]
      split_ifs with hj <;> simp
    simp_rw [h_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h2n, ← Finset.mul_sum]
    have hJ : (2 : ℝ) ^ Fintype.card J ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hJ]
  have h_rhs : expectation (fun ω => g ω ^ 2) =
      (∑ σ : I → Bool, (∑ τ : J → Bool, g (e.symm (σ, τ)) ^ 2) / (2 ^ Fintype.card J : ℝ)) /
        (2 ^ Fintype.card I : ℝ) := by
    simp only [expectation]
    rw [Fintype.sum_equiv e (fun ω => g ω ^ 2) (fun p => g (e.symm p) ^ 2)
      (fun ω => by simp)]
    rw [Fintype.sum_prod_type, h2n]
    simp only [div_eq_mul_inv, mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [h_lhs, h_rhs]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => h_jensen_pt σ) (by positivity)

/-- **Poincaré / Efron-Stein inequality** on the discrete hypercube:
`Var(f) ≤ ∑ k : Fin n, 𝔼[(D_k f)^2]`. -/
theorem poincare_inequality {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    variance f ≤ ∑ k : Fin n, expectation (fun ω => malliavinDeriv k f ω ^ 2) := by
  rw [clark_ocone_variance]
  exact Finset.sum_le_sum fun k _ => expectation_condExp_sq_le (k : ℕ) (malliavinDeriv k f)

end

end ClarkOcone
