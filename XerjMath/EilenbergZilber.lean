/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Eilenberg-Zilber Theorem

This file formalizes the Eilenberg-Zilber theorem via the method of acyclic models:
for any topological spaces `X` and `Y` and any commutative ring `R`, there is a natural
chain homotopy equivalence between the singular chain complex `C_*(X × Y; R)` and the
tensor product `C_*(X; R) ⊗_R C_*(Y; R)`.

We first develop `ℕ`-graded chain complexes, chain maps, chain homotopies, and the
tensor product of chain complexes over `R`. We then construct the singular chain complex
using `StdSimplex ℝ (Fin (n + 1))`, prove homotopy invariance via the prism operator,
deduce acyclicity of `Δ^p × Δ^q` and `C_*(Δ^p) ⊗ C_*(Δ^q)`, and apply the acyclic
models theorem to obtain natural chain maps `AW` and `EZ` that are mutually inverse up
to natural chain homotopy.
-/

@[expose] public section

namespace EilenbergZilber

open scoped TensorProduct

section ChainComplexes

/-- An `ℕ`-graded chain complex of `R`-modules. -/
structure ChainCx (R : Type*) [CommRing R] where
  X : ℕ → Type*
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module R (X n)]
  d : ∀ n, X (n + 1) →ₗ[R] X n
  d_comp : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] ChainCx.addCommGroup ChainCx.module

/-- A chain map between `ℕ`-graded chain complexes of `R`-modules. -/
structure ChainMap {R : Type*} [CommRing R] (C D : ChainCx R) where
  f : ∀ n, C.X n →ₗ[R] D.X n
  comm : ∀ n, (D.d n).comp (f (n + 1)) = (f n).comp (C.d n)

namespace ChainMap

variable {R : Type*} [CommRing R]

@[ext]
theorem ext {C D : ChainCx R} {φ ψ : ChainMap C D} (h : ∀ n, φ.f n = ψ.f n) : φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]; exact funext h

/-- The identity chain map. -/
def id (C : ChainCx R) : ChainMap C C where
  f _ := LinearMap.id
  comm _ := rfl

/-- Composition of chain maps. -/
def comp {C D E : ChainCx R} (ψ : ChainMap D E) (φ : ChainMap C D) : ChainMap C E where
  f n := (ψ.f n).comp (φ.f n)
  comm n := by
    rw [← LinearMap.comp_assoc, ψ.comm n, LinearMap.comp_assoc, φ.comm n, LinearMap.comp_assoc]

@[simp]
theorem id_f {C : ChainCx R} (n : ℕ) : (ChainMap.id C).f n = LinearMap.id := rfl

@[simp]
theorem comp_f {C D E : ChainCx R} (ψ : ChainMap D E) (φ : ChainMap C D) (n : ℕ) :
    (ψ.comp φ).f n = (ψ.f n).comp (φ.f n) := rfl

end ChainMap

/-- A chain homotopy between two chain maps `φ, ψ : ChainMap C D`. -/
structure ChainHomotopy {R : Type*} [CommRing R] {C D : ChainCx R} (φ ψ : ChainMap C D) where
  s : ∀ n, C.X n →ₗ[R] D.X (n + 1)
  homotopy_zero : φ.f 0 - ψ.f 0 = (D.d 0).comp (s 0)
  homotopy_succ : ∀ n, φ.f (n + 1) - ψ.f (n + 1) = (D.d (n + 1)).comp (s (n + 1)) + (s n).comp (C.d n)

namespace ChainHomotopy

variable {R : Type*} [CommRing R] {C D : ChainCx R}

/-- Reflexivity of chain homotopy. -/
def refl (φ : ChainMap C D) : ChainHomotopy φ φ where
  s _ := 0
  homotopy_zero := by simp
  homotopy_succ _ := by simp

/-- Symmetry of chain homotopy. -/
def symm {φ ψ : ChainMap C D} (h : ChainHomotopy φ ψ) : ChainHomotopy ψ φ where
  s n := -h.s n
  homotopy_zero := by
    rw [← neg_sub, h.homotopy_zero]
    ext x; simp
  homotopy_succ n := by
    rw [← neg_sub, h.homotopy_succ n]
    ext x; simp [add_comm]

/-- Transitivity of chain homotopy. -/
def trans {φ ψ χ : ChainMap C D} (h₁ : ChainHomotopy φ ψ) (h₂ : ChainHomotopy ψ χ) :
    ChainHomotopy φ χ where
  s n := h₁.s n + h₂.s n
  homotopy_zero := by
    have h := congr_arg₂ (· + ·) h₁.homotopy_zero h₂.homotopy_zero
    ext x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add] at hx ⊢
    abel_nf at hx ⊢
    exact hx
  homotopy_succ n := by
    have h := congr_arg₂ (· + ·) (h₁.homotopy_succ n) (h₂.homotopy_succ n)
    ext x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add] at hx ⊢
    abel_nf at hx ⊢
    exact hx

/-- Whiskering a chain homotopy on the left by a chain map. -/
def compLeft {E : ChainCx R} (χ : ChainMap D E) {φ ψ : ChainMap C D} (h : ChainHomotopy φ ψ) :
    ChainHomotopy (χ.comp φ) (χ.comp ψ) where
  s n := (χ.f (n + 1)).comp (h.s n)
  homotopy_zero := by
    ext x
    have hx := LinearMap.congr_fun h.homotopy_zero x
    have hcomm := LinearMap.congr_fun (χ.comm 0) (h.s 0 x)
    simp only [ChainMap.comp_f, LinearMap.sub_apply, LinearMap.comp_apply] at hx hcomm ⊢
    rw [← map_sub, hx, hcomm]
  homotopy_succ n := by
    ext x
    have hx := LinearMap.congr_fun (h.homotopy_succ n) x
    have hcomm := LinearMap.congr_fun (χ.comm (n + 1)) (h.s (n + 1) x)
    simp only [ChainMap.comp_f, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hx hcomm ⊢
    rw [← map_sub, hx, map_add, hcomm]

/-- Whiskering a chain homotopy on the right by a chain map. -/
def compRight {B : ChainCx R} {φ ψ : ChainMap C D} (h : ChainHomotopy φ ψ) (χ : ChainMap B C) :
    ChainHomotopy (φ.comp χ) (ψ.comp χ) where
  s n := (h.s n).comp (χ.f n)
  homotopy_zero := by
    ext x
    have hx := LinearMap.congr_fun h.homotopy_zero (χ.f 0 x)
    simp only [ChainMap.comp_f, LinearMap.sub_apply, LinearMap.comp_apply] at hx ⊢
    exact hx
  homotopy_succ n := by
    ext x
    have hx := LinearMap.congr_fun (h.homotopy_succ n) (χ.f (n + 1) x)
    have hcomm := LinearMap.congr_fun (χ.comm n) x
    simp only [ChainMap.comp_f, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hx hcomm ⊢
    rw [hx, ← hcomm]

end ChainHomotopy

/-- A chain homotopy equivalence between `C` and `D`. -/
structure ChainHomotopyEquiv {R : Type*} [CommRing R] (C D : ChainCx R) where
  toFun : ChainMap C D
  invFun : ChainMap D C
  left_inv : ChainHomotopy (invFun.comp toFun) (ChainMap.id C)
  right_inv : ChainHomotopy (toFun.comp invFun) (ChainMap.id D)

end ChainComplexes

section TensorChainComplex

variable {R : Type*} [CommRing R]

/-- Transport a linear equivalence along an index equality. -/
def castMod {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {a b : ℕ} (h : a = b) : X a ≃ₗ[R] X b := by
  subst h; exact LinearEquiv.refl R _

@[simp]
theorem castMod_rfl {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {a : ℕ} (x : X a) : castMod (R := R) (X := X) rfl x = x := rfl

/-- Helper for transport along index equality in tensor products of graded modules. -/
def castTensor {C D : ChainCx R} {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (C.X p₁ ⊗[R] D.X q₁) ≃ₗ[R] (C.X p₂ ⊗[R] D.X q₂) :=
  by subst hp; subst hq; exact LinearEquiv.refl R _

@[simp]
theorem castTensor_rfl {C D : ChainCx R} {p q : ℕ} (x : C.X p ⊗[R] D.X q) :
    castTensor (C := C) (D := D) rfl rfl x = x := rfl

@[simp]
theorem castTensor_tmul {C D : ChainCx R} {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : C.X p₁) (y : D.X q₁) :
    castTensor (C := C) (D := D) hp hq (x ⊗ₜ[R] y) =
      (cast (congrArg C.X hp) x) ⊗ₜ[R] (cast (congrArg D.X hq) y) := by
  subst hp; subst hq; rfl

/-- The `(n)`-th degree of the tensor product of two `ℕ`-graded chain complexes. -/
abbrev TensorObj (C D : ChainCx R) (n : ℕ) : Type _ :=
  ∀ p : Fin (n + 1), C.X p.1 ⊗[R] D.X (n - p.1)

instance (C D : ChainCx R) (n : ℕ) : AddCommGroup (TensorObj C D n) :=
  inferInstanceAs (AddCommGroup (∀ p : Fin (n + 1), C.X p.1 ⊗[R] D.X (n - p.1)))

instance (C D : ChainCx R) (n : ℕ) : Module R (TensorObj C D n) :=
  inferInstanceAs (Module R (∀ p : Fin (n + 1), C.X p.1 ⊗[R] D.X (n - p.1)))

/-- Injection of `C_p ⊗ D_q` (with `p + q = n`) into `TensorObj C D n`. -/
def tensorIn {C D : ChainCx R} {p q n : ℕ} (hpq : p + q = n) :
    (C.X p ⊗[R] D.X q) →ₗ[R] TensorObj C D n where
  toFun z r := if h : r.1 = p then castTensor h.symm (by omega) z else 0
  map_add' x y := by
    ext r
    dsimp
    split_ifs <;> simp
  map_smul' c x := by
    ext r
    dsimp
    split_ifs <;> simp

@[simp]
theorem tensorIn_apply_self {C D : ChainCx R} {p q n : ℕ} (hpq : p + q = n)
    (z : C.X p ⊗[R] D.X q) :
    tensorIn hpq z ⟨p, by omega⟩ = castTensor rfl (show q = n - p by omega) z := by
  dsimp [tensorIn]
  simp

@[simp]
theorem tensorIn_apply_ne {C D : ChainCx R} {p q n : ℕ} (hpq : p + q = n)
    (z : C.X p ⊗[R] D.X q) {r : Fin (n + 1)} (hr : r.1 ≠ p) :
    tensorIn hpq z r = 0 := by
  simp [tensorIn, hr]

theorem tensorObj_eq_sum {C D : ChainCx R} {n : ℕ} (z : TensorObj C D n) :
    z = ∑ p : Fin (n + 1), tensorIn (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)) (z p) := by
  ext r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp [tensorIn]
  · intro p _ hp
    rw [tensorIn_apply_ne]
    exact fun h => hp (Fin.ext h).symm
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- Componentwise differential `d₁ + d₂` on the `p`-th summand of `TensorObj C D (n + 1)`. -/
def tensorDComp (C D : ChainCx R) (n : ℕ) (p : Fin (n + 2)) :
    (C.X p.1 ⊗[R] D.X (n + 1 - p.1)) →ₗ[R] TensorObj C D n :=
  let d₁ : (C.X p.1 ⊗[R] D.X (n + 1 - p.1)) →ₗ[R] TensorObj C D n :=
    if hp : 0 < p.1 then
      (tensorIn (p := p.1 - 1) (q := n + 1 - p.1) (by omega)).comp
        (TensorProduct.map ((C.d (p.1 - 1)).comp (castMod (by omega)).toLinearMap) LinearMap.id)
    else 0
  let d₂ : (C.X p.1 ⊗[R] D.X (n + 1 - p.1)) →ₗ[R] TensorObj C D n :=
    if hq : p.1 < n + 1 then
      ((-1 : R) ^ p.1) •
        (tensorIn (p := p.1) (q := n - p.1) (by omega)).comp
          (TensorProduct.map LinearMap.id ((D.d (n - p.1)).comp (castMod (by omega)).toLinearMap))
    else 0
  d₁ + d₂

/-- The differential on `TensorObj C D (n + 1) →ₗ[R] TensorObj C D n` with Koszul sign `(-1)^p`. -/
def tensorD (C D : ChainCx R) (n : ℕ) : TensorObj C D (n + 1) →ₗ[R] TensorObj C D n where
  toFun z := ∑ p : Fin (n + 2), tensorDComp C D n p (z p)
  map_add' x y := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

theorem tensorD_tensorIn {C D : ChainCx R} {p q n : ℕ} (hpq : p + q = n + 1)
    (x : C.X p) (y : D.X q) :
    tensorD C D n (tensorIn hpq (x ⊗ₜ[R] y)) =
      (if hp : 0 < p then
        tensorIn (C := C) (D := D) (p := p - 1) (q := q) (by omega)
          (C.d (p - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R] y)
      else 0) +
      (if hq : 0 < q then
        ((-1 : R) ^ p) • tensorIn (C := C) (D := D) (p := p) (q := q - 1) (by omega)
          (x ⊗ₜ[R] D.d (q - 1) (castMod (R := R) (by omega) y))
      else 0) := by
  dsimp [tensorD]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 2))]
  · rw [tensorIn_apply_self]
    simp only [tensorDComp, LinearMap.add_apply]
    congr 1
    · split_ifs with hp
      · simp only [LinearMap.comp_apply, castTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        have heq : n + 1 - p = q := by omega
        subst heq
        rfl
      · rfl
    · split_ifs with hq1 hq2 hq2
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, castTensor_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1
        have ha : n - p = q - 1 := by omega
        have hgen : ∀ (a b : ℕ) (hab : a = b) (ha1 : p + (a + 1) = n + 1)
            (hb1 : p + (b + 1) = n + 1) (y' : D.X q),
            tensorIn (C := C) (D := D) (p := p) (q := a) (n := n) (by omega)
              (cast rfl x ⊗ₜ[R] D.d a (castMod (R := R) (show n + 1 - p = a + 1 by omega)
                (cast (congrArg D.X (show q = n + 1 - p by omega)) y'))) =
            tensorIn (C := C) (D := D) (p := p) (q := b) (n := n) (by omega)
              (x ⊗ₜ[R] D.d b (castMod (R := R) (show q = b + 1 by omega) y')) := by
          intro a b hab ha1 hb1 y'
          subst hab
          have hq_eq : n + 1 - p = q := by omega
          subst hq_eq
          rfl
        exact hgen (n - p) (q - 1) ha (by omega) (by omega) y
      · omega
      · omega
      · rfl
  · intro r _ hr
    rw [tensorIn_apply_ne _ _ (fun h => hr (Fin.ext h))]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem castMod_map {C C' : ChainCx R} {a b : ℕ} (h : a = b)
    (f : ∀ n, C.X n →ₗ[R] C'.X n) (x : C.X a) :
    castMod (R := R) h (f a x) = f b (castMod (R := R) h x) := by
  subst h; rfl
private theorem d_d_eq_zero {C : ChainCx R} {a b c : ℕ} (ha : a = b + 1) (hc : b = c + 1)
    (x : C.X a) :
    C.d c (castMod (R := R) hc (C.d b (castMod (R := R) ha x))) = 0 := by
  subst ha hc
  exact LinearMap.congr_fun (C.d_comp c) x

theorem tensorD_comp (C D : ChainCx R) (n : ℕ) :
    (tensorD C D n).comp (tensorD C D (n + 1)) = 0 := by
  rw [LinearMap.ext_iff]
  intro z
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [tensorObj_eq_sum z, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  induction z p using TensorProduct.inductionOn with
  | tmul x y =>
    have hpq : p.1 + (n + 2 - p.1) = n + 2 := Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)
    rw [tensorD_tensorIn hpq x y, map_add]
    split_ifs with hp hq
    · rw [map_smul, tensorD_tensorIn (n := n) (by omega) _ y,
        tensorD_tensorIn (n := n) (by omega) x _]
      have hd1 : (if hp1 : 0 < p.1 - 1 then
          tensorIn (C := C) (D := D) (p := p.1 - 1 - 1) (q := n + 2 - p.1) (n := n) (by omega)
            (C.d (p.1 - 1 - 1) (castMod (R := R) (by omega)
              (C.d (p.1 - 1) (castMod (R := R) (by omega) x))) ⊗ₜ[R] y) else 0) = 0 := by
        split_ifs with hp1
        · rw [d_d_eq_zero (b := p.1 - 1) (c := p.1 - 1 - 1) (by omega) (by omega) x,
            TensorProduct.zero_tmul, map_zero]
        · rfl
      have hd2 : (if hq1 : 0 < n + 2 - p.1 - 1 then
          ((-1 : R) ^ p.1) • tensorIn (C := C) (D := D) (p := p.1) (q := n + 2 - p.1 - 1 - 1)
            (n := n) (by omega)
            (x ⊗ₜ[R] D.d (n + 2 - p.1 - 1 - 1) (castMod (R := R) (by omega)
              (D.d (n + 2 - p.1 - 1) (castMod (R := R) (by omega) y)))) else 0) = 0 := by
        split_ifs with hq1
        · rw [d_d_eq_zero (b := n + 2 - p.1 - 1) (c := n + 2 - p.1 - 1 - 1) (by omega) (by omega) y,
            TensorProduct.tmul_zero, map_zero, smul_zero]
        · rfl
      rw [hd1, zero_add, hd2, add_zero]
      split_ifs <;> try contradiction
      rw [← add_smul]
      have hsign3 : (-1 : R) ^ (p.1 - 1) + (-1 : R) ^ p.1 = 0 := by
        have hp_eq : p.1 = (p.1 - 1) + 1 := by omega
        conv_lhs => rhs; rw [hp_eq, pow_succ]
        ring
      simp [hsign3]
    · rw [map_zero, add_zero, tensorD_tensorIn (n := n) (by omega) _ y]
      have hd1 : (if hp1 : 0 < p.1 - 1 then
          tensorIn (C := C) (D := D) (p := p.1 - 1 - 1) (q := n + 2 - p.1) (n := n) (by omega)
            (C.d (p.1 - 1 - 1) (castMod (R := R) (by omega)
              (C.d (p.1 - 1) (castMod (R := R) (by omega) x))) ⊗ₜ[R] y) else 0) = 0 := by
        split_ifs with hp1
        · rw [d_d_eq_zero (b := p.1 - 1) (c := p.1 - 1 - 1) (by omega) (by omega) x,
            TensorProduct.zero_tmul, map_zero]
        · rfl
      have hd2 : (if hq' : 0 < n + 2 - p.1 then
          ((-1 : R) ^ (p.1 - 1)) • tensorIn (C := C) (D := D) (p := p.1 - 1)
            (q := n + 2 - p.1 - 1) (n := n) (by omega)
            (C.d (p.1 - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R]
              D.d (n + 2 - p.1 - 1) (castMod (R := R) (by omega) y)) else 0) = 0 := by
        rw [dite_eq_right]; exact hq
      rw [hd1, hd2, add_zero]
    · rw [map_zero, zero_add, map_smul, tensorD_tensorIn (n := n) (by omega) x _]
      have hd1 : (if hp' : 0 < p.1 then
          tensorIn (C := C) (D := D) (p := p.1 - 1) (q := n + 2 - p.1 - 1) (n := n) (by omega)
            (C.d (p.1 - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R]
              D.d (n + 2 - p.1 - 1) (castMod (R := R) (by omega) y)) else 0) = 0 := by
        rw [dite_eq_right]; exact hp
      have hd2 : (if hq1 : 0 < n + 2 - p.1 - 1 then
          ((-1 : R) ^ p.1) • tensorIn (C := C) (D := D) (p := p.1) (q := n + 2 - p.1 - 1 - 1)
            (n := n) (by omega)
            (x ⊗ₜ[R] D.d (n + 2 - p.1 - 1 - 1) (castMod (R := R) (by omega)
              (D.d (n + 2 - p.1 - 1) (castMod (R := R) (by omega) y)))) else 0) = 0 := by
        split_ifs with hq1
        · rw [d_d_eq_zero (b := n + 2 - p.1 - 1) (c := n + 2 - p.1 - 1 - 1) (by omega) (by omega) y,
            TensorProduct.tmul_zero, map_zero, smul_zero]
        · rfl
      rw [hd1, hd2, add_zero, smul_zero]
    · simp
  | add a b iha ihb =>
    simp only [map_add, iha, ihb, add_zero]

/-- The tensor product of two `ℕ`-graded chain complexes over `R`. -/
def tensorChain (C D : ChainCx R) : ChainCx R where
  X := TensorObj C D
  d := tensorD C D
  d_comp := tensorD_comp C D

/-- Tensor product of two chain maps. -/
def tensorMap {C C' D D' : ChainCx R} (φ : ChainMap C C') (ψ : ChainMap D D') :
    ChainMap (tensorChain C D) (tensorChain C' D') where
  f n :=
    { toFun := fun z p => TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (z p)
      map_add' := fun x y => by
        funext p
        change TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (x p + y p) =
          TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (x p) +
          TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (y p)
        exact map_add _ _ _
      map_smul' := fun c x => by
        funext p
        change TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (c • x p) =
          c • TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (x p)
        exact map_smul _ _ _ }
  comm n := by
    rw [LinearMap.ext_iff]
    intro z
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    let Φ : ∀ m, TensorObj C D m →ₗ[R] TensorObj C' D' m := fun m =>
      { toFun := fun z p => TensorProduct.map (φ.f p.1) (ψ.f (m - p.1)) (z p)
        map_add' := fun x y => by
          funext p
          change TensorProduct.map (φ.f p.1) (ψ.f (m - p.1)) (x p + y p) =
            TensorProduct.map (φ.f p.1) (ψ.f (m - p.1)) (x p) +
            TensorProduct.map (φ.f p.1) (ψ.f (m - p.1)) (y p)
          exact map_add _ _ _
        map_smul' := fun c x => by
          funext p
          change TensorProduct.map (φ.f p.1) (ψ.f (m - p.1)) (c • x p) =
            c • TensorProduct.map (φ.f p.1) (ψ.f (m - p.1)) (x p)
          exact map_smul _ _ _ }
    change tensorD C' D' n (Φ (n + 1) z) = Φ n (tensorD C D n z)
    rw [tensorObj_eq_sum z, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    induction z p using TensorProduct.inductionOn with
    | tmul x y =>
      have hpq : p.1 + (n + 1 - p.1) = n + 1 := Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)
      have hmap_in : ∀ {a b m : ℕ} (hab : a + b = m) (u : C.X a) (v : D.X b),
          Φ m (tensorIn hab (u ⊗ₜ[R] v)) =
          tensorIn (C := C') (D := D') hab (φ.f a u ⊗ₜ[R] ψ.f b v) := by
        intro a b m hab u v
        ext r
        dsimp [Φ, tensorIn]
        split_ifs with h
        · subst h
          simp [castTensor_tmul]
          have hq : b = m - r.1 := by omega
          subst hq
          rfl
        · simp
      change tensorD C' D' n (Φ (n + 1) (tensorIn hpq (x ⊗ₜ[R] y))) =
        Φ n (tensorD C D n (tensorIn hpq (x ⊗ₜ[R] y)))
      rw [hmap_in hpq x y, tensorD_tensorIn hpq (φ.f p.1 x) (ψ.f (n + 1 - p.1) y),
        tensorD_tensorIn hpq x y, map_add]
      congr 1
      · split_ifs with hp
        · rw [hmap_in]
          congr 1
          have hcast_phi : C'.d (p.1 - 1) (castMod (R := R) (show p.1 = p.1 - 1 + 1 by omega)
              (φ.f p.1 x)) =
            φ.f (p.1 - 1) (C.d (p.1 - 1) (castMod (R := R) (show p.1 = p.1 - 1 + 1 by omega) x)) := by
            have heq : p.1 = (p.1 - 1) + 1 := by omega
            have h := LinearMap.congr_fun (φ.comm (p.1 - 1)) (castMod (R := R) heq x)
            simp only [LinearMap.comp_apply] at h
            rw [← h, ← castMod_map]
          rw [hcast_phi]
        · simp
      · split_ifs with hq
        · rw [map_smul, hmap_in]
          congr 2
          have hcast_psi : D'.d (n + 1 - p.1 - 1)
              (castMod (R := R) (show n + 1 - p.1 = n + 1 - p.1 - 1 + 1 by omega)
                (ψ.f (n + 1 - p.1) y)) =
            ψ.f (n + 1 - p.1 - 1) (D.d (n + 1 - p.1 - 1)
              (castMod (R := R) (show n + 1 - p.1 = n + 1 - p.1 - 1 + 1 by omega) y)) := by
            have heq : n + 1 - p.1 = (n + 1 - p.1 - 1) + 1 := by omega
            have h := LinearMap.congr_fun (ψ.comm (n + 1 - p.1 - 1)) (castMod (R := R) heq y)
            simp only [LinearMap.comp_apply] at h
            rw [← h, ← castMod_map]
          rw [hcast_psi]
        · simp
    | add a b iha ihb => simp only [map_add, iha, ihb]

/-- Underlying graded type for `constChain`. -/
def ConstObj (R : Type*) : ℕ → Type _
  | 0 => R
  | _ + 1 => PUnit

instance (R : Type*) [CommRing R] (n : ℕ) : AddCommGroup (ConstObj R n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup R)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

instance (R : Type*) [CommRing R] (n : ℕ) : Module R (ConstObj R n) :=
  match n with
  | 0 => inferInstanceAs (Module R R)
  | _ + 1 => inferInstanceAs (Module R PUnit)

/-- The constant chain complex concentrated in degree `0`. -/
def constChain (R : Type*) [CommRing R] : ChainCx R where
  X := ConstObj R
  d _ := 0
  d_comp _ := LinearMap.zero_comp _

theorem tensorChain_const_subsingleton (n : ℕ) :
    Subsingleton ((tensorChain (constChain R) (constChain R)).X (n + 1)) := by
  refine ⟨fun x y => ?_⟩
  funext p
  rcases Nat.eq_zero_or_pos p.1 with hp0 | hp_pos
  · have hq : n + 1 - p.1 = (n - p.1) + 1 := by omega
    have hsub : Subsingleton ((constChain R).X (n + 1 - p.1)) := by
      rw [hq]; exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _
  · have hp : p.1 = (p.1 - 1) + 1 := by omega
    have hsub : Subsingleton ((constChain R).X p.1) := by
      rw [hp]; exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _

end TensorChainComplex

section SingularChains

open Convexity

/-- The standard topological `n`-simplex `StdSimplex ℝ (Fin (n + 1))`. -/
abbrev Δ (n : ℕ) : Type := StdSimplex ℝ (Fin (n + 1))

/-- The `i`-th face map `Δ n → Δ (n + 1)` induced by `Fin.succAbove i`. -/
noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Δ n, Δ (n + 1)) :=
  ⟨StdSimplex.map (Fin.succAbove i), StdSimplex.continuous_map ℝ (Fin.succAbove i)⟩

theorem succAbove_comp_succAbove {n : ℕ} {i j : Fin (n + 2)}
    (hij : i.1 ≤ j.1) :
    (Fin.succAbove i.castSucc).comp (Fin.succAbove j) =
      (Fin.succAbove j.succ).comp (Fin.succAbove i) := by
  ext k
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs with h1 h2 h3 h4 <;> simp only [Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ] at * <;> omega

theorem faceMap_comp_faceMap {n : ℕ} {i j : Fin (n + 2)}
    (hij : i.1 ≤ j.1) :
    (faceMap i.castSucc).comp (faceMap j) = (faceMap j.succ).comp (faceMap i) := by
  ext1 s
  change StdSimplex.map (Fin.succAbove i.castSucc) (StdSimplex.map (Fin.succAbove j) s) =
    StdSimplex.map (Fin.succAbove j.succ) (StdSimplex.map (Fin.succAbove i) s)
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp, succAbove_comp_succAbove hij]

/-- The singular `n`-chain module `C_n(X; R) = (C(Δ n, X) →₀ R)`. -/
abbrev SingularChainObj (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  C(Δ n, X) →₀ R

/-- The singular boundary map `∂_n : C_{n+1}(X; R) →ₗ[R] C_n(X; R)`. -/
noncomputable def singularD (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingularChainObj R X (n + 1) →ₗ[R] SingularChainObj R X n :=
  Finsupp.lsum R fun σ : C(Δ (n + 1), X) =>
    LinearMap.toSpanSingleton R (SingularChainObj R X n)
      (∑ i : Fin (n + 2), (-1 : R) ^ i.1 • Finsupp.single (σ.comp (faceMap i)) (1 : R))

@[simp]
theorem singularD_single {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] (n : ℕ)
    (σ : C(Δ (n + 1), X)) :
    singularD R X n (Finsupp.single σ (1 : R)) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.1 • Finsupp.single (σ.comp (faceMap i)) (1 : R) := by
  simp [singularD]

theorem singularD_comp (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (singularD R X n).comp (singularD R X (n + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro σ
  ext1
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [singularD_single, map_sum]
  simp_rw [map_smul, singularD_single, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have hsplit : Finset.univ (α := Fin (n + 3) × Fin (n + 2)) =
      (Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1)) ∪
      (Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1))
      (Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.1 < p.1.1),
      ((-1 : R) ^ p.1.1 * (-1 : R) ^ p.2.1) •
        Finsupp.single ((σ.comp (faceMap p.1)).comp (faceMap p.2)) (1 : R) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1),
        if h : p.1.1 < n + 2 then
          ((-1 : R) ^ p.2.succ.1 * (-1 : R) ^ p.1.1) •
            Finsupp.single ((σ.comp (faceMap p.2.succ)).comp (faceMap ⟨p.1.1, h⟩)) (1 : R)
        else 0 := by
    refine Finset.sum_bij'
      (fun (p : Fin (n + 3) × Fin (n + 2)) hp =>
        (p.2.castSucc, p.1.pred (fun h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [h] at hp)))
      (fun (p : Fin (n + 3) × Fin (n + 2)) hp =>
        (p.2.succ, ⟨p.1.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact lt_of_le_of_lt hp p.2.isLt⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hp ⊢
      omega
    · intro p hp; ext <;> simp
    · intro p hp; ext <;> simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [dite_eq_left]
      · simp
      · simp [p.2.isLt]
  rw [hsum_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro ⟨i, j⟩ hp
  have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hp).2
  have hi_lt : i.1 < n + 2 := lt_of_le_of_lt hij j.isLt
  rw [dite_eq_left]
  swap
  · exact hi_lt
  let i' : Fin (n + 2) := ⟨i.1, hi_lt⟩
  have hi_eq : i = i'.castSucc := Fin.ext rfl
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
  conv_lhs => lhs; rw [hi_eq, faceMap_comp_faceMap (i := i') (j := j) hij]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [← add_smul]
  have hsign : (-1 : R) ^ i'.1 * (-1 : R) ^ j.1 + (-1 : R) ^ (j.1 + 1) * (-1 : R) ^ i'.1 = 0 := by
    rw [pow_succ]
    ring
  rw [hsign, zero_smul]

/-- The singular chain complex `C_*(X; R)`. -/
noncomputable def singularChain (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] :
    ChainCx R where
  X := SingularChainObj R X
  d := singularD R X
  d_comp := singularD_comp R X

/-- Underlying linear map for `singularMap`. -/
noncomputable def singularMapFun (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    SingularChainObj R X n →ₗ[R] SingularChainObj R Y n :=
  Finsupp.lsum R fun σ : C(Δ n, X) =>
    LinearMap.toSpanSingleton R (SingularChainObj R Y n) (Finsupp.single (f.comp σ) (1 : R))

@[simp]
theorem singularMapFun_single {R : Type*} [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (σ : C(Δ n, X)) :
    singularMapFun R f n (Finsupp.single σ (1 : R)) = Finsupp.single (f.comp σ) (1 : R) := by
  simp [singularMapFun]

/-- Pushforward of singular chains along a continuous map `f : C(X, Y)`. -/
noncomputable def singularMap (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    ChainMap (singularChain R X) (singularChain R Y) where
  f := singularMapFun R f
  comm n := by
    apply Finsupp.lhom_ext'
    intro σ
    ext1
    change singularD R Y n (singularMapFun R f (n + 1) (Finsupp.single σ (1 : R))) =
      singularMapFun R f n (singularD R X n (Finsupp.single σ (1 : R)))
    rw [singularMapFun_single, singularD_single, singularD_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, singularMapFun_single, ContinuousMap.comp_assoc]

@[simp]
theorem singularMap_single {R : Type*} [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) (σ : C(Δ n, X)) :
    (singularMap R f).f n (Finsupp.single σ (1 : R)) = Finsupp.single (f.comp σ) (1 : R) :=
  singularMapFun_single (R := R) f n σ

section HomotopyInvariance

private theorem sum_weights_eq_one {n : ℕ} (s : StdSimplex ℝ (Fin n)) :
    ∑ j : Fin n, s.weights j = 1 := by
  have h := s.total
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

private theorem val_predAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (Fin.predAbove i j).1 = if j.1 ≤ i.1 then j.1 else j.1 - 1 := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs with h1 <;> simp <;> omega

private theorem val_succAbove {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    (Fin.succAbove i x).1 = if x.1 < i.1 then x.1 else x.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

private theorem sum_mapDomain_ite {m p : ℕ} (f : Fin m → Fin p) (s : StdSimplex ℝ (Fin m))
    (P : Fin p → Prop) [DecidablePred P] :
    ∑ j : Fin p, (if P j then (StdSimplex.map f s).weights j else 0) =
      ∑ x : Fin m, (if P (f x) then s.weights x else 0) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  trans ∑ j : Fin p, ∑ x : Fin m, (if P j then (if f x = j then s.weights x else 0) else 0)
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro j _ hj
      split_ifs with h1 h2
      · exact absurd h2.symm hj
      · rfl
      · rfl
    · intro h
      exact absurd (Finset.mem_univ (f x)) h

/-- The `i`-th prism map `Δ (n + 1) → I × Δ n` sending vertex `v_j` to `(0, v_j)` for `j ≤ i`
and `(1, v_{j-1})` for `j > i`. -/
noncomputable def prismMap {n : ℕ} (i : Fin (n + 1)) : C(Δ (n + 1), unitInterval × Δ n) :=
  let t : C(Δ (n + 1), unitInterval) :=
    ⟨fun s => ⟨∑ j : Fin (n + 2), if i.1 < j.1 then s.weights j else 0, by
      constructor
      · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact s.nonneg j; exact le_rfl]
      · calc ∑ j : Fin (n + 2), (if i.1 < j.1 then s.weights j else 0)
            ≤ ∑ j : Fin (n + 2), s.weights j :=
              Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact s.nonneg j]
          _ = 1 := sum_weights_eq_one s⟩,
      Continuous.subtype_mk (by
        have hcont : ∀ j : Fin (n + 2),
            Continuous (fun s : Δ (n + 1) => if i.1 < j.1 then s.weights j else 0) := fun j => by
          split_ifs
          · exact StdSimplex.continuous_weights_apply ℝ j
          · exact continuous_const
        fun_prop) _⟩
  let p : C(Δ (n + 1), Δ n) :=
    ⟨StdSimplex.map (Fin.predAbove i), StdSimplex.continuous_map ℝ (Fin.predAbove i)⟩
  t.prodMk p

theorem prismMap_zero_face_zero (n : ℕ) :
    (prismMap (0 : Fin (n + 1))).comp (faceMap 0) =
      (ContinuousMap.const (Δ n) (1 : unitInterval)).prodMk (ContinuousMap.id (Δ n)) := by
  ext1 s
  apply Prod.ext
  · apply Subtype.ext
    dsimp [prismMap, faceMap]
    change ∑ j : Fin (n + 2), (if (0 : ℕ) < j.1 then
        (StdSimplex.map (Fin.succAbove (0 : Fin (n + 2))) s).weights j else 0) = 1
    rw [sum_mapDomain_ite]
    have hpos : ∀ x : Fin (n + 1), (0 : ℕ) < (Fin.succAbove (0 : Fin (n + 2)) x).1 := by
      intro x; simp [Fin.succAbove]
    simp only [hpos, ↓reduceIte, sum_weights_eq_one s]
  · change StdSimplex.map (Fin.predAbove 0) (StdSimplex.map (Fin.succAbove 0) s) = s
    rw [← StdSimplex.map_comp]
    have hid : (Fin.predAbove (0 : Fin (n + 1))).comp (Fin.succAbove 0) = id := by
      ext x
      simp [Fin.predAbove]
    rw [hid, StdSimplex.map_id]

theorem prismMap_last_face_last (n : ℕ) :
    (prismMap (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      (ContinuousMap.const (Δ n) (0 : unitInterval)).prodMk (ContinuousMap.id (Δ n)) := by
  ext1 s
  apply Prod.ext
  · apply Subtype.ext
    dsimp [prismMap, faceMap]
    change ∑ j : Fin (n + 2),
        (if n < j.1 then (StdSimplex.map (Fin.succAbove (Fin.last (n + 1))) s).weights j else 0) = 0
    rw [sum_mapDomain_ite]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hval : ((Fin.last (n + 1)).succAbove x).1 = x.1 := by
      rw [val_succAbove]
      simp only [Fin.val_last, x.isLt, ↓reduceIte]
    have hnot : ¬(n < ((Fin.last (n + 1)).succAbove x).1) := by
      rw [hval]
      exact Nat.not_lt_of_ge (Nat.le_of_lt_succ x.isLt)
    simp only [hnot, ↓reduceIte]
  · change StdSimplex.map (Fin.predAbove (Fin.last n))
        (StdSimplex.map (Fin.succAbove (Fin.last (n + 1))) s) = s
    rw [← StdSimplex.map_comp]
    have hid : (Fin.predAbove (Fin.last n)).comp (Fin.succAbove (Fin.last (n + 1))) = id := by
      ext x
      simp only [Function.comp_apply, val_predAbove, val_succAbove, Fin.val_last, x.isLt,
        ↓reduceIte, Nat.le_of_lt_succ x.isLt, id_eq]
    rw [hid, StdSimplex.map_id]

theorem prismMap_face_succ {n : ℕ} (i : Fin (n + 1)) :
    (prismMap i.castSucc).comp (faceMap i.castSucc.succ) =
      (prismMap i.succ).comp (faceMap i.castSucc.succ) := by
  ext1 s
  apply Prod.ext
  · apply Subtype.ext
    dsimp [prismMap, faceMap]
    change ∑ j : Fin (n + 3), (if i.1 < j.1 then
        (StdSimplex.map (Fin.succAbove i.castSucc.succ) s).weights j else 0) =
      ∑ j : Fin (n + 3), (if i.1 + 1 < j.1 then
        (StdSimplex.map (Fin.succAbove i.castSucc.succ) s).weights j else 0)
    rw [sum_mapDomain_ite, sum_mapDomain_ite]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne : (Fin.succAbove i.castSucc.succ x).1 ≠ i.1 + 1 := fun h =>
      Fin.succAbove_ne i.castSucc.succ x (Fin.ext h)
    have hiff : i.1 < (Fin.succAbove i.castSucc.succ x).1 ↔
        i.1 + 1 < (Fin.succAbove i.castSucc.succ x).1 := by
      omega
    simp only [hiff]
  · change StdSimplex.map (Fin.predAbove i.castSucc)
        (StdSimplex.map (Fin.succAbove i.castSucc.succ) s) =
      StdSimplex.map (Fin.predAbove i.succ)
        (StdSimplex.map (Fin.succAbove i.castSucc.succ) s)
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    congr 1
    ext x
    simp only [Function.comp_apply, val_predAbove, val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

theorem prismMap_face_le {n : ℕ} {i : Fin (n + 1)} {k : Fin (n + 2)} (hki : k.1 ≤ i.1) :
    (prismMap i.succ).comp (faceMap k.castSucc) =
      ((ContinuousMap.id unitInterval).prodMap (faceMap k)).comp (prismMap i) := by
  ext1 s
  apply Prod.ext
  · apply Subtype.ext
    dsimp [prismMap, faceMap]
    change ∑ j : Fin (n + 3), (if i.1 + 1 < j.1 then
        (StdSimplex.map (Fin.succAbove k.castSucc) s).weights j else 0) =
      ∑ j : Fin (n + 2), (if i.1 < j.1 then s.weights j else 0)
    rw [sum_mapDomain_ite]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : i.1 + 1 < (Fin.succAbove k.castSucc x).1 ↔ i.1 < x.1 := by
      simp only [val_succAbove, Fin.val_castSucc]
      split_ifs <;> omega
    simp only [hiff]
  · dsimp [prismMap, faceMap]
    change StdSimplex.map (Fin.predAbove i.succ) (StdSimplex.map (Fin.succAbove k.castSucc) s) =
      StdSimplex.map (Fin.succAbove k) (StdSimplex.map (Fin.predAbove i) s)
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    congr 1
    ext x
    simp only [Function.comp_apply, val_predAbove, val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

theorem prismMap_face_gt {n : ℕ} {i : Fin (n + 1)} {k : Fin (n + 2)} (hik : i.1 < k.1) :
    (prismMap i.castSucc).comp (faceMap k.succ) =
      ((ContinuousMap.id unitInterval).prodMap (faceMap k)).comp (prismMap i) := by
  ext1 s
  apply Prod.ext
  · apply Subtype.ext
    dsimp [prismMap, faceMap]
    change ∑ j : Fin (n + 3), (if i.1 < j.1 then
        (StdSimplex.map (Fin.succAbove k.succ) s).weights j else 0) =
      ∑ j : Fin (n + 2), (if i.1 < j.1 then s.weights j else 0)
    rw [sum_mapDomain_ite]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : i.1 < (Fin.succAbove k.succ x).1 ↔ i.1 < x.1 := by
      simp only [val_succAbove, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]
  · dsimp [prismMap, faceMap]
    change StdSimplex.map (Fin.predAbove i.castSucc) (StdSimplex.map (Fin.succAbove k.succ) s) =
      StdSimplex.map (Fin.succAbove k) (StdSimplex.map (Fin.predAbove i) s)
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    congr 1
    ext x
    simp only [Function.comp_apply, val_predAbove, val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- The prism operator sending a singular `n`-simplex `σ` to `∑ i, (-1)^i • H ∘ (id × σ) ∘ prismMap i`. -/
noncomputable def prismHomotopyFun (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(unitInterval × X, Y)) (n : ℕ) :
    SingularChainObj R X n →ₗ[R] SingularChainObj R Y (n + 1) :=
  Finsupp.lsum R fun σ : C(Δ n, X) =>
    LinearMap.toSpanSingleton R (SingularChainObj R Y (n + 1))
      (∑ i : Fin (n + 1), (-1 : R) ^ i.1 •
        Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (prismMap i))) (1 : R))

@[simp]
theorem prismHomotopyFun_single {R : Type*} [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(unitInterval × X, Y)) (n : ℕ) (σ : C(Δ n, X)) :
    prismHomotopyFun R H n (Finsupp.single σ (1 : R)) =
      ∑ i : Fin (n + 1), (-1 : R) ^ i.1 •
        Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (prismMap i))) (1 : R) := by
  simp [prismHomotopyFun]

private theorem prismHomotopy_zero_aux (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(unitInterval × X, Y)) (σ : C(Δ 0, X)) :
    singularMapFun R (H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X))) 0
        (Finsupp.single σ (1 : R)) -
      singularMapFun R (H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X))) 0
        (Finsupp.single σ (1 : R)) =
      singularD R Y 0 (prismHomotopyFun R H 0 (Finsupp.single σ (1 : R))) := by
  rw [singularMapFun_single, singularMapFun_single, prismHomotopyFun_single]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [singularD_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  have h0 : ((ContinuousMap.id unitInterval).prodMap σ).comp ((prismMap (0 : Fin 1)).comp (faceMap 0)) =
      ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X)).comp σ := by
    rw [prismMap_zero_face_zero]
    ext1 s; rfl
  have h1 : ((ContinuousMap.id unitInterval).prodMap σ).comp ((prismMap (0 : Fin 1)).comp (faceMap 1)) =
      ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X)).comp σ := by
    have hlast := prismMap_last_face_last 0
    change ((ContinuousMap.id unitInterval).prodMap σ).comp
        ((prismMap (Fin.last 0)).comp (faceMap (Fin.last 1))) = _
    rw [hlast]
    ext1 s; rfl
  have h0' : (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (prismMap (0 : Fin 1)))).comp
      (faceMap 0) =
      (H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X))).comp σ := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h0]
    rfl
  have h1' : (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (prismMap (0 : Fin 1)))).comp
      (faceMap 1) =
      (H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X))).comp σ := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h1]
    rfl
  rw [h0', h1', sub_eq_add_neg]

private theorem prismHomotopy_succ_aux (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(unitInterval × X, Y)) (n : ℕ) (σ : C(Δ (n + 1), X)) :
    singularMapFun R (H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X)))
        (n + 1) (Finsupp.single σ (1 : R)) -
      singularMapFun R (H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X)))
        (n + 1) (Finsupp.single σ (1 : R)) =
      singularD R Y (n + 1) (prismHomotopyFun R H (n + 1) (Finsupp.single σ (1 : R))) +
        prismHomotopyFun R H n (singularD R X n (Finsupp.single σ (1 : R))) := by
  rw [singularMapFun_single, singularMapFun_single, prismHomotopyFun_single, singularD_single,
    map_sum, map_sum]
  have h_dP : (∑ i : Fin (n + 2), singularD R Y (n + 1) ((-1 : R) ^ i.1 •
      Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (prismMap i))) (1 : R))) =
      ∑ p : Fin (n + 2) × Fin (n + 3), ((-1 : R) ^ p.1.1 * (-1 : R) ^ p.2.1) •
        Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
          ((prismMap p.1).comp (faceMap p.2)))) (1 : R) := by
    simp only [map_smul, singularD_single, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    rfl
  have h_Pd : (∑ k : Fin (n + 2), prismHomotopyFun R H n ((-1 : R) ^ k.1 •
      Finsupp.single (σ.comp (faceMap k)) (1 : R))) =
      ∑ q : Fin (n + 2) × Fin (n + 1), ((-1 : R) ^ q.1.1 * (-1 : R) ^ q.2.1) •
        Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
          (((ContinuousMap.id unitInterval).prodMap (faceMap q.1)).comp (prismMap q.2)))) (1 : R) := by
    simp only [map_smul, prismHomotopyFun_single, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
  rw [h_dP, h_Pd]
  -- Partition `Fin (n + 2) × Fin (n + 3)` into:
  -- `(0, 0)`, `(last, last)`, `k = i + 1` (`i < n + 1`), `k = i` (`0 < i`), `k < i`, `i + 1 < k`
  let f : Fin (n + 2) × Fin (n + 3) → SingularChainObj R Y (n + 1) := fun p =>
    ((-1 : R) ^ p.1.1 * (-1 : R) ^ p.2.1) •
      Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
        ((prismMap p.1).comp (faceMap p.2)))) (1 : R)
  let g : Fin (n + 2) × Fin (n + 1) → SingularChainObj R Y (n + 1) := fun q =>
    ((-1 : R) ^ q.1.1 * (-1 : R) ^ q.2.1) •
      Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
        (((ContinuousMap.id unitInterval).prodMap (faceMap q.1)).comp (prismMap q.2)))) (1 : R)
  change _ = (∑ p : Fin (n + 2) × Fin (n + 3), f p) + ∑ q : Fin (n + 2) × Fin (n + 1), g q
  -- Express `∑ p, f p` via `i`-sums for `k`
  have hsum_f : ∑ p : Fin (n + 2) × Fin (n + 3), f p =
      f (0, 0) + f (Fin.last (n + 1), Fin.last (n + 2)) +
      (∑ i : Fin (n + 1), (f (i.castSucc, i.castSucc.succ) + f (i.succ, i.castSucc.succ))) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
        f (q.2.succ, q.1.castSucc)) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
        f (q.2.castSucc, q.1.succ)) := by
    have hpt : ∀ p : Fin (n + 2) × Fin (n + 3),
        f p = (if p = (0, 0) then f (0, 0) else 0) +
          (if p = (Fin.last (n + 1), Fin.last (n + 2)) then f (Fin.last (n + 1), Fin.last (n + 2)) else 0) +
          (∑ i : Fin (n + 1), if p = (i.castSucc, i.castSucc.succ) then f (i.castSucc, i.castSucc.succ) else 0) +
          (∑ i : Fin (n + 1), if p = (i.succ, i.castSucc.succ) then f (i.succ, i.castSucc.succ) else 0) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
            if p = (q.2.succ, q.1.castSucc) then f (q.2.succ, q.1.castSucc) else 0) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
            if p = (q.2.castSucc, q.1.succ) then f (q.2.castSucc, q.1.succ) else 0) := by
      rintro ⟨i, k⟩
      have h1 : ∀ (a : Fin (n + 2) × Fin (n + 3)),
          (if (i, k) = a then f a else 0) = if (i, k) = a then f (i, k) else 0 := by
        intro a; split_ifs with h <;> [rw [h]; rfl]
      rcases lt_trichotomy k.1 i.1 with hlt | heq | hgt
      · have hq0 : (i, k) ≠ (0, 0) := by
          intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at h; omega
        have hqL : (i, k) ≠ (Fin.last (n + 1), Fin.last (n + 2)) := by
          intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h; omega
        have hc1 : ∀ j : Fin (n + 1), (i, k) ≠ (j.castSucc, j.castSucc.succ) := by
          intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
        have hc2 : ∀ j : Fin (n + 1), (i, k) ≠ (j.succ, j.castSucc.succ) := by
          intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
        have hqR : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
            (i, k) ≠ (q.2.castSucc, q.1.succ) := by
          intro q hq h
          rw [Finset.mem_filter] at hq
          simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
        let q₀ : Fin (n + 2) × Fin (n + 1) := (⟨k.1, by omega⟩, ⟨i.1 - 1, by omega⟩)
        have hq₀_in : q₀ ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1) := by
          simp [q₀]; omega
        have hq₀_eq : (i, k) = (q₀.2.succ, q₀.1.castSucc) := by
          ext <;> simp [q₀]; omega
        rw [ite_eq_right hq0, ite_eq_right hqL, Finset.sum_eq_zero (fun j _ => ite_eq_right (hc1 j)),
          Finset.sum_eq_zero (fun j _ => ite_eq_right (hc2 j)),
          Finset.sum_eq_zero (fun q hq => ite_eq_right (hqR q hq)),
          Finset.sum_eq_single q₀]
        · simp [hq₀_eq]
        · intro q _ hne
          rw [ite_eq_right]
          intro h
          apply hne
          ext <;> simp only [q₀, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢ <;> omega
        · intro h; exact absurd hq₀_in h
      · by_cases hi0 : i.1 = 0
        · have hi_eq : (i, k) = (0, 0) := by ext <;> simp [hi0, heq]
          have hqL : (i, k) ≠ (Fin.last (n + 1), Fin.last (n + 2)) := by
            intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h; omega
          have hc1 : ∀ j : Fin (n + 1), (i, k) ≠ (j.castSucc, j.castSucc.succ) := by
            intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hc2 : ∀ j : Fin (n + 1), (i, k) ≠ (j.succ, j.castSucc.succ) := by
            intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hqL' : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
              (i, k) ≠ (q.2.succ, q.1.castSucc) := by
            intro q _ h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hqR : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
              (i, k) ≠ (q.2.castSucc, q.1.succ) := by
            intro q _ h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          rw [ite_eq_left hi_eq, ite_eq_right hqL, Finset.sum_eq_zero (fun j _ => ite_eq_right (hc1 j)),
            Finset.sum_eq_zero (fun j _ => ite_eq_right (hc2 j)),
            Finset.sum_eq_zero (fun q hq => ite_eq_right (hqL' q hq)),
            Finset.sum_eq_zero (fun q hq => ite_eq_right (hqR q hq))]
          simp [hi_eq]
        · let j₀ : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
          have hj₀_eq : (i, k) = (j₀.succ, j₀.castSucc.succ) := by
            ext <;> simp [j₀] <;> omega
          have hq0 : (i, k) ≠ (0, 0) := by
            intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at h; omega
          have hqL : (i, k) ≠ (Fin.last (n + 1), Fin.last (n + 2)) := by
            intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h; omega
          have hc1 : ∀ j : Fin (n + 1), (i, k) ≠ (j.castSucc, j.castSucc.succ) := by
            intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hqL' : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
              (i, k) ≠ (q.2.succ, q.1.castSucc) := by
            intro q hq h
            rw [Finset.mem_filter] at hq
            simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hqR : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
              (i, k) ≠ (q.2.castSucc, q.1.succ) := by
            intro q hq h
            rw [Finset.mem_filter] at hq
            simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          rw [ite_eq_right hq0, ite_eq_right hqL, Finset.sum_eq_zero (fun j _ => ite_eq_right (hc1 j)),
            Finset.sum_eq_zero (fun q hq => ite_eq_right (hqL' q hq)),
            Finset.sum_eq_zero (fun q hq => ite_eq_right (hqR q hq)),
            Finset.sum_eq_single j₀]
          · simp [hj₀_eq]
          · intro j _ hne
            rw [ite_eq_right]
            intro h
            apply hne
            ext; simp only [j₀, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
          · intro h; exact absurd (Finset.mem_univ j₀) h
      · by_cases hk : k.1 = i.1 + 1
        · by_cases hi : i.1 < n + 1
          · let j₀ : Fin (n + 1) := ⟨i.1, hi⟩
            have hj₀_eq : (i, k) = (j₀.castSucc, j₀.castSucc.succ) := by
              ext <;> simp [j₀, hk]
            have hq0 : (i, k) ≠ (0, 0) := by
              intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at h; omega
            have hqL : (i, k) ≠ (Fin.last (n + 1), Fin.last (n + 2)) := by
              intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h; omega
            have hc2 : ∀ j : Fin (n + 1), (i, k) ≠ (j.succ, j.castSucc.succ) := by
              intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
            have hqL' : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
                (i, k) ≠ (q.2.succ, q.1.castSucc) := by
              intro q hq h
              rw [Finset.mem_filter] at hq
              simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
              omega
            have hqR : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
                (i, k) ≠ (q.2.castSucc, q.1.succ) := by
              intro q hq h
              rw [Finset.mem_filter] at hq
              simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
              omega
            rw [ite_eq_right hq0, ite_eq_right hqL, Finset.sum_eq_zero (fun j _ => ite_eq_right (hc2 j)),
              Finset.sum_eq_zero (fun q hq => ite_eq_right (hqL' q hq)),
              Finset.sum_eq_zero (fun q hq => ite_eq_right (hqR q hq)),
              Finset.sum_eq_single j₀]
            · simp [hj₀_eq]
            · intro j _ hne
              rw [ite_eq_right]
              intro h
              apply hne
              ext; simp only [j₀, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · have hi_eq : (i, k) = (Fin.last (n + 1), Fin.last (n + 2)) := by
              ext <;> simp only [Fin.val_last] <;> omega
            have hq0 : (i, k) ≠ (0, 0) := by
              intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at h; omega
            have hc1 : ∀ j : Fin (n + 1), (i, k) ≠ (j.castSucc, j.castSucc.succ) := by
              intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
            have hc2 : ∀ j : Fin (n + 1), (i, k) ≠ (j.succ, j.castSucc.succ) := by
              intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
            have hqL' : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
                (i, k) ≠ (q.2.succ, q.1.castSucc) := by
              intro q hq h
              rw [Finset.mem_filter] at hq
              simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
            have hqR : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
                (i, k) ≠ (q.2.castSucc, q.1.succ) := by
              intro q hq h
              rw [Finset.mem_filter] at hq
              simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
            rw [ite_eq_right hq0, ite_eq_left hi_eq,
              Finset.sum_eq_zero (fun j _ => ite_eq_right (hc1 j)),
              Finset.sum_eq_zero (fun j _ => ite_eq_right (hc2 j)),
              Finset.sum_eq_zero (fun q hq => ite_eq_right (hqL' q hq)),
              Finset.sum_eq_zero (fun q hq => ite_eq_right (hqR q hq))]
            simp [hi_eq]
        · let q₀ : Fin (n + 2) × Fin (n + 1) := (⟨k.1 - 1, by omega⟩, ⟨i.1, by omega⟩)
          have hq₀_in : q₀ ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1) := by
            simp [q₀]; omega
          have hq₀_eq : (i, k) = (q₀.2.castSucc, q₀.1.succ) := by
            ext <;> simp [q₀]; omega
          have hq0 : (i, k) ≠ (0, 0) := by
            intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at h; omega
          have hqL : (i, k) ≠ (Fin.last (n + 1), Fin.last (n + 2)) := by
            intro h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at h; omega
          have hc1 : ∀ j : Fin (n + 1), (i, k) ≠ (j.castSucc, j.castSucc.succ) := by
            intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hc2 : ∀ j : Fin (n + 1), (i, k) ≠ (j.succ, j.castSucc.succ) := by
            intro j h; simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          have hqL' : ∀ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
              (i, k) ≠ (q.2.succ, q.1.castSucc) := by
            intro q hq h
            rw [Finset.mem_filter] at hq
            simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h; omega
          rw [ite_eq_right hq0, ite_eq_right hqL, Finset.sum_eq_zero (fun j _ => ite_eq_right (hc1 j)),
            Finset.sum_eq_zero (fun j _ => ite_eq_right (hc2 j)),
            Finset.sum_eq_zero (fun q hq => ite_eq_right (hqL' q hq)),
            Finset.sum_eq_single q₀]
          · simp [hq₀_eq]
          · intro q _ hne
            rw [ite_eq_right]
            intro h
            apply hne
            ext <;> simp only [q₀, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢ <;> omega
          · intro h; exact absurd hq₀_in h
    conv_lhs => arg 2; ext p; rw [hpt p]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    abel
  have h1 : f (0, 0) = Finsupp.single
      ((H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X))).comp σ) (1 : R) := by
    simp only [f, Fin.val_zero, pow_zero, mul_one, one_smul]
    have hcomp : H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp ((prismMap (0 : Fin (n + 2))).comp (faceMap 0))) =
        (H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X))).comp σ := by
      rw [prismMap_zero_face_zero]
      ext1 s; rfl
    rw [hcomp]
  have h0 : f (Fin.last (n + 1), Fin.last (n + 2)) = - Finsupp.single
      ((H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X))).comp σ) (1 : R) := by
    simp only [f, Fin.val_last]
    have hsign : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 2) = -1 := by
      rw [pow_succ (n := n + 1), ← mul_assoc, ← mul_pow]
      simp
    have hlast : (prismMap (Fin.last (n + 1))).comp (faceMap (Fin.last (n + 2))) =
        (ContinuousMap.const (Δ (n + 1)) (0 : unitInterval)).prodMk (ContinuousMap.id (Δ (n + 1))) :=
      prismMap_last_face_last (n + 1)
    rw [hlast]
    have hcomp : H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
        ((ContinuousMap.const (Δ (n + 1)) (0 : unitInterval)).prodMk (ContinuousMap.id (Δ (n + 1))))) =
        (H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X))).comp σ := by
      ext1 s; rfl
    rw [hcomp, hsign, neg_one_smul]
  have hdiag : ∑ i : Fin (n + 1), (f (i.castSucc, i.castSucc.succ) + f (i.succ, i.castSucc.succ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [f]
    rw [prismMap_face_succ i, ← add_smul]
    have hsign : (-1 : R) ^ i.castSucc.1 * (-1 : R) ^ i.castSucc.succ.1 +
        (-1 : R) ^ i.succ.1 * (-1 : R) ^ i.castSucc.succ.1 = 0 := by
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
      ring
    rw [hsign, zero_smul]
  have hsplit_g : ∑ q : Fin (n + 2) × Fin (n + 1), g q =
      (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1), g q) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1), g q) := by
    have hU : Finset.univ (α := Fin (n + 2) × Fin (n + 1)) =
        (Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1)) ∪
        (Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1)) := by
      ext q; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    have hD : Disjoint
        (Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1))
        (Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1)) := by
      rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hU, Finset.sum_union hD]
  have hL : ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1),
      (f (q.2.succ, q.1.castSucc) + g q) = 0 := by
    refine Finset.sum_eq_zero fun ⟨k, i⟩ hq => ?_
    have hki : k.1 ≤ i.1 := (Finset.mem_filter.mp hq).2
    simp only [f, g]
    rw [prismMap_face_le hki, ← add_smul]
    have hsign : (-1 : R) ^ i.succ.1 * (-1 : R) ^ k.castSucc.1 +
        (-1 : R) ^ k.1 * (-1 : R) ^ i.1 = 0 := by
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    rw [hsign, zero_smul]
  have hR : ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1),
      (f (q.2.castSucc, q.1.succ) + g q) = 0 := by
    refine Finset.sum_eq_zero fun ⟨k, i⟩ hq => ?_
    have hik : i.1 < k.1 := (Finset.mem_filter.mp hq).2
    simp only [f, g]
    rw [prismMap_face_gt hik, ← add_smul]
    have hsign : (-1 : R) ^ i.castSucc.1 * (-1 : R) ^ k.succ.1 +
        (-1 : R) ^ k.1 * (-1 : R) ^ i.1 = 0 := by
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    rw [hsign, zero_smul]
  rw [hsum_f, hdiag, add_zero, h1, h0, hsplit_g]
  rw [show (Finsupp.single ((H.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X))).comp σ) (1 : R) +
      -Finsupp.single ((H.comp ((ContinuousMap.const X 0).prodMk (ContinuousMap.id X))).comp σ) (1 : R) +
      ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1), f (q.2.succ, q.1.castSucc) +
      ∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1), f (q.2.castSucc, q.1.succ)) +
      ((∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1), g q) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1), g q)) =
      (Finsupp.single ((H.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X))).comp σ) (1 : R) -
      Finsupp.single ((H.comp ((ContinuousMap.const X 0).prodMk (ContinuousMap.id X))).comp σ) (1 : R)) +
      ((∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1), (f (q.2.succ, q.1.castSucc) + g q)) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1), (f (q.2.castSucc, q.1.succ) + g q))) by
    simp only [Finset.sum_add_distrib]
    abel]
  rw [hL, hR, add_zero, add_zero]

/-- **Homotopy invariance** of singular chains via the prism operator. -/
noncomputable def prismHomotopy (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(unitInterval × X, Y)) :
    ChainHomotopy
      (singularMap R (H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X))))
      (singularMap R (H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X)))) where
  s := prismHomotopyFun R H
  homotopy_zero := by
    apply Finsupp.lhom_ext'
    intro σ
    ext1
    exact prismHomotopy_zero_aux R H σ
  homotopy_succ n := by
    apply Finsupp.lhom_ext'
    intro σ
    ext1
    exact prismHomotopy_succ_aux R H n σ

end HomotopyInvariance

end SingularChains

section AcyclicModels

variable {R : Type*} [CommRing R]

/-- Transitivity of chain homotopy equivalence. -/
def ChainHomotopyEquiv.trans {C D E : ChainCx R}
    (h₁ : ChainHomotopyEquiv C D) (h₂ : ChainHomotopyEquiv D E) :
    ChainHomotopyEquiv C E where
  toFun := h₂.toFun.comp h₁.toFun
  invFun := h₁.invFun.comp h₂.invFun
  left_inv := by
    refine ChainHomotopy.trans ?_ h₁.left_inv
    have h := ChainHomotopy.compLeft h₁.invFun (ChainHomotopy.compRight h₂.left_inv h₁.toFun)
    exact h
  right_inv := by
    refine ChainHomotopy.trans ?_ h₂.right_inv
    have h := ChainHomotopy.compLeft h₂.toFun (ChainHomotopy.compRight h₁.right_inv h₂.invFun)
    exact h

theorem tensorMap_id (C D : ChainCx R) :
    tensorMap (ChainMap.id C) (ChainMap.id D) = ChainMap.id (tensorChain C D) := by
  ext n z
  funext p
  change TensorProduct.map LinearMap.id LinearMap.id (z p) = z p
  simp

theorem tensorMap_comp {C C' C'' D D' D'' : ChainCx R}
    (φ' : ChainMap C' C'') (φ : ChainMap C C')
    (ψ' : ChainMap D' D'') (ψ : ChainMap D D') :
    tensorMap (φ'.comp φ) (ψ'.comp ψ) =
      (tensorMap φ' ψ').comp (tensorMap φ ψ) := by
  ext n z
  funext p
  change TensorProduct.map ((φ'.f p.1).comp (φ.f p.1))
      ((ψ'.f (n - p.1)).comp (ψ.f (n - p.1))) (z p) =
    TensorProduct.map (φ'.f p.1) (ψ'.f (n - p.1))
      (TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (z p))
  rw [TensorProduct.map_comp]
  rfl

def tensorHomotopyLeftComp {C C' : ChainCx R} {φ₁ φ₂ : ChainMap C C'}
    (h : ChainHomotopy φ₁ φ₂) (D : ChainCx R) (n : ℕ) (p : Fin (n + 1)) :
    C.X p.1 ⊗[R] D.X (n - p.1) →ₗ[R] TensorObj C' D (n + 1) :=
  (tensorIn (C := C') (D := D) (p := p.1 + 1) (q := n - p.1) (by omega)).comp
    (TensorProduct.map (h.s p.1) LinearMap.id)

/-- Linear map component for `tensorHomotopyLeft`. -/
def tensorHomotopyLeftMap {C C' : ChainCx R} {φ₁ φ₂ : ChainMap C C'}
    (h : ChainHomotopy φ₁ φ₂) (D : ChainCx R) (n : ℕ) :
    TensorObj C D n →ₗ[R] TensorObj C' D (n + 1) where
  toFun z := ∑ p : Fin (n + 1), tensorHomotopyLeftComp h D n p (z p)
  map_add' x y := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Linear map component of `tensorMap`. -/
def tensorMapFun {C C' D D' : ChainCx R} (φ : ChainMap C C') (ψ : ChainMap D D') (n : ℕ) :
    TensorObj C D n →ₗ[R] TensorObj C' D' n where
  toFun z p := TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (z p)
  map_add' x y := by
    funext p
    change TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (x p + y p) =
      TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (x p) +
      TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (y p)
    exact map_add _ _ _
  map_smul' c x := by
    funext p
    change TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (c • x p) =
      c • TensorProduct.map (φ.f p.1) (ψ.f (n - p.1)) (x p)
    exact map_smul _ _ _

theorem tensorHomotopyLeft_zero_aux {C C' : ChainCx R} {φ₁ φ₂ : ChainMap C C'}
    (h : ChainHomotopy φ₁ φ₂) (D : ChainCx R) (z : TensorObj C D 0) :
    tensorMapFun φ₁ (ChainMap.id D) 0 z - tensorMapFun φ₂ (ChainMap.id D) 0 z =
      tensorD C' D 0 (tensorHomotopyLeftMap h D 0 z) := by
  rw [tensorObj_eq_sum z, map_sum, map_sum, map_sum,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero]
  induction z 0 using TensorProduct.inductionOn with
  | tmul x y =>
    have hz0 := LinearMap.congr_fun h.homotopy_zero x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hz0
    have hL : ∀ hpq : 0 + 0 = 0,
        tensorMapFun φ₁ (ChainMap.id D) 0 (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) -
        tensorMapFun φ₂ (ChainMap.id D) 0 (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) =
        tensorIn (C := C') (D := D) rfl ((φ₁.f 0 x - φ₂.f 0 x) ⊗ₜ[R] y) := by
      intro hpq
      funext p
      fin_cases p
      simp [tensorMapFun, tensorIn, ChainMap.id, TensorProduct.sub_tmul]
    rw [hL _, hz0]
    change tensorIn (C := C') (D := D) rfl (C'.d 0 (h.s 0 x) ⊗ₜ[R] y) =
      tensorD C' D 0 (∑ p : Fin 1, tensorHomotopyLeftComp h D 0 p
        (tensorIn (C := C) (D := D) (Nat.add_sub_cancel' (Nat.le_of_lt_succ (0 : Fin 1).2))
          (x ⊗ₜ[R] y) p))
    rw [Fin.sum_univ_one, tensorIn_apply_self]
    dsimp [tensorHomotopyLeftComp]
    rw [tensorD_tensorIn (C := C') (D := D) (p := 1) (q := 0) (n := 0) rfl]
    simp only [zero_lt_one, ↓reduceDIte, lt_self_iff_false, add_zero, castMod_rfl]
  | add a b iha ihb =>
    simp only [map_add] at iha ihb ⊢
    rw [← sub_add_sub_comm, iha, ihb]

theorem tensorHomotopyLeft_succ_aux {C C' : ChainCx R} {φ₁ φ₂ : ChainMap C C'}
    (h : ChainHomotopy φ₁ φ₂) (D : ChainCx R) (n : ℕ) (z : TensorObj C D (n + 1)) :
    tensorMapFun φ₁ (ChainMap.id D) (n + 1) z - tensorMapFun φ₂ (ChainMap.id D) (n + 1) z =
      tensorD C' D (n + 1) (tensorHomotopyLeftMap h D (n + 1) z) +
        tensorHomotopyLeftMap h D n (tensorD C D n z) := by
  rw [tensorObj_eq_sum z, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction z p using TensorProduct.inductionOn with
  | tmul x y =>
    have hpq : p.1 + (n + 1 - p.1) = n + 1 := Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)
    have hterm1 : tensorMapFun φ₁ (ChainMap.id D) (n + 1)
          (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) -
        tensorMapFun φ₂ (ChainMap.id D) (n + 1)
          (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) =
        tensorIn (C := C') (D := D) hpq ((φ₁.f p.1 x - φ₂.f p.1 x) ⊗ₜ[R] y) := by
      funext i
      by_cases hi : i.1 = p.1
      · have hi_eq : i = p := Fin.ext hi
        subst hi_eq
        simp [tensorMapFun, tensorIn, ChainMap.id, TensorProduct.sub_tmul]
      · simp [tensorMapFun, tensorIn_apply_ne hpq _ hi]
    have hS1 : tensorHomotopyLeftMap h D (n + 1) (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) =
        tensorIn (C := C') (D := D) (p := p.1 + 1) (q := n + 1 - p.1) (by omega)
          (h.s p.1 x ⊗ₜ[R] y) := by
      change (∑ j : Fin (n + 2), tensorHomotopyLeftComp h D (n + 1) j
          (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y) j)) = _
      rw [Finset.sum_eq_single p]
      · rw [tensorIn_apply_self]
        dsimp [tensorHomotopyLeftComp]
      · intro j _ hne
        rw [tensorIn_apply_ne hpq _ (fun hj => hne (Fin.ext hj)), map_zero]
      · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
    have h_dS : tensorD C' D (n + 1)
          (tensorHomotopyLeftMap h D (n + 1) (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y))) =
        tensorIn (C := C') (D := D) (p := p.1) (q := n + 1 - p.1) hpq
          (C'.d p.1 (h.s p.1 x) ⊗ₜ[R] y) +
        (if hq : 0 < n + 1 - p.1 then
          ((-1 : R) ^ (p.1 + 1)) • tensorIn (C := C') (D := D) (p := p.1 + 1)
            (q := n + 1 - p.1 - 1) (by omega)
            (h.s p.1 x ⊗ₜ[R] D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))
        else 0) := by
      rw [hS1]
      rw [tensorD_tensorIn (C := C') (D := D) (p := p.1 + 1) (q := n + 1 - p.1) (n := n + 1) (by omega)]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, castMod_rfl]
      congr 1
    have h_Sd : tensorHomotopyLeftMap h D n
          (tensorD C D n (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y))) =
        (if hp : 0 < p.1 then
          tensorIn (C := C') (D := D) (p := p.1) (q := n + 1 - p.1) hpq
            (castMod (R := R) (by omega)
              (h.s (p.1 - 1) (C.d (p.1 - 1) (castMod (R := R) (by omega) x))) ⊗ₜ[R] y)
        else 0) +
        (if hq : 0 < n + 1 - p.1 then
          ((-1 : R) ^ p.1) • tensorIn (C := C') (D := D) (p := p.1 + 1)
            (q := n + 1 - p.1 - 1) (by omega)
            (h.s p.1 x ⊗ₜ[R] D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))
        else 0) := by
      change (∑ j : Fin (n + 1), tensorHomotopyLeftComp h D n j
          (tensorD C D n (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) j)) = _
      rw [tensorD_tensorIn (C := C) (D := D) hpq x y]
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      congr 1
      · split_ifs with hp
        · let p' : Fin (n + 1) := ⟨p.1 - 1, by omega⟩
          rw [Finset.sum_eq_single p']
          · rw [tensorIn_apply_self]
            dsimp [tensorHomotopyLeftComp, p']
            simp only [castTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            clear hterm1 hS1 h_dS
            have hsub : ∀ (m q1 : ℕ) (hm : (p.1 - 1) + 1 = m) (hq1 : q1 = n + 1 - p.1)
                (hmq : m + (n + 1 - p.1) = n + 1) (hy : D.X (n + 1 - p.1) = D.X q1),
                tensorIn (C := C') (D := D) (p := (p.1 - 1) + 1) (q := q1) (by omega)
                  (h.s (p.1 - 1) (C.d (p.1 - 1) (castMod (R := R) (by omega) x)) ⊗ₜ[R] cast hy y) =
                tensorIn (C := C') (D := D) (p := m) (q := n + 1 - p.1) hmq
                  (castMod (R := R) hm
                    (h.s (p.1 - 1) (C.d (p.1 - 1) (castMod (R := R) (by omega) x))) ⊗ₜ[R] y) := by
              intro m q1 hm hq1 hmq hy; subst hm; subst hq1; rfl
            exact hsub p.1 (n - (p.1 - 1)) (by omega) (by omega) hpq (by congr 1; omega)
          · intro j _ hne
            rw [tensorIn_apply_ne (n := n) (p := p.1 - 1) (q := n + 1 - p.1) (by omega) _
              (fun hj => hne (Fin.ext hj)), map_zero]
          · intro hmem; exact absurd (Finset.mem_univ p') hmem
        · simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
      · split_ifs with hq
        · let p0 : Fin (n + 1) := ⟨p.1, by omega⟩
          simp only [Pi.smul_apply, map_smul]
          rw [Finset.sum_eq_single_of_mem p0 (Finset.mem_univ p0)]
          · rw [tensorIn_apply_self]
            dsimp [tensorHomotopyLeftComp]
            simp only [castTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            have hq_eq : n - p0.1 = n + 1 - p.1 - 1 := by simp [p0]; omega
            clear hterm1 hS1 h_dS
            have hgen : ∀ (p1 : ℕ) (hp1 : p1 = p.1) (a : ℕ) (hab : a = n + 1 - p.1 - 1)
                (ha1 : p1 + 1 + a = n + 1)
                (hx : C.X p.1 = C.X p1) (hy : D.X (n + 1 - p.1 - 1) = D.X a),
                ((-1 : R) ^ p.1) • tensorIn (C := C') (D := D) (p := p1 + 1) (q := a) ha1
                  (h.s p1 (cast hx x) ⊗ₜ[R] cast hy (D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))) =
                ((-1 : R) ^ p.1) • tensorIn (C := C') (D := D) (p := p.1 + 1) (q := n + 1 - p.1 - 1) (by omega)
                  (h.s p.1 x ⊗ₜ[R] D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y)) := by
              intro p1 hp1 a hab ha1 hx hy; subst hp1; subst hab; rfl
            exact hgen p0.1 rfl (n - p0.1) hq_eq (by simp [p0]; omega)
              rfl (congrArg D.X hq_eq.symm)
          · intro j _ hne
            rw [tensorIn_apply_ne (n := n) (p := p.1) (q := n + 1 - p.1 - 1) (by omega) _
              (fun hj => hne (Fin.ext hj)), map_zero, smul_zero]
        · simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
    rw [hterm1, h_dS, h_Sd]
    have hcancel : (if hq : 0 < n + 1 - p.1 then
          ((-1 : R) ^ (p.1 + 1)) • tensorIn (C := C') (D := D) (p := p.1 + 1)
            (q := n + 1 - p.1 - 1) (n := n + 1) (by omega)
            (h.s p.1 x ⊗ₜ[R] D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))
        else 0) +
        (if hq : 0 < n + 1 - p.1 then
          ((-1 : R) ^ p.1) • tensorIn (C := C') (D := D) (p := p.1 + 1)
            (q := n + 1 - p.1 - 1) (n := n + 1) (by omega)
            (h.s p.1 x ⊗ₜ[R] D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))
        else 0) = 0 := by
      split_ifs with hq
      · rw [← add_smul, pow_succ]
        simp
      · rfl
    have hreassoc : ∀ a b c d : TensorObj C' D (n + 1),
        (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by abel
    rw [hreassoc, hcancel, add_zero]
    rcases Nat.eq_zero_or_pos p.1 with hp0 | hp_pos
    · clear hterm1 hS1 h_dS h_Sd hcancel hreassoc
      simp only [hp0, lt_self_iff_false, ↓reduceDIte, add_zero]
      have h_step : ∀ (pv qv : ℕ) (hpv : pv = 0) (hpq' : pv + qv = n + 1)
          (x' : C.X pv) (y' : D.X qv),
          tensorIn (C := C') (D := D) hpq' ((φ₁.f pv x' - φ₂.f pv x') ⊗ₜ[R] y') =
          tensorIn (C := C') (D := D) hpq' (C'.d pv (h.s pv x') ⊗ₜ[R] y') := by
        intro pv qv hpv hpq' x' y'
        subst hpv
        have hz0 := LinearMap.congr_fun h.homotopy_zero x'
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hz0
        rw [hz0]
      exact h_step p.1 (n + 1 - p.1) hp0 hpq x y
    · simp only [hp_pos, ↓reduceDIte]
      clear hterm1 hS1 h_dS h_Sd hcancel hreassoc
      have hm_eq : (p.1 - 1) + 1 = p.1 := by omega
      have h_step : ∀ (pv qv : ℕ) (hpv : pv = (p.1 - 1) + 1) (hpq' : pv + qv = n + 1)
          (x' : C.X pv) (y' : D.X qv),
          tensorIn (C := C') (D := D) hpq' ((φ₁.f pv x' - φ₂.f pv x') ⊗ₜ[R] y') =
          tensorIn (C := C') (D := D) hpq' (C'.d pv (h.s pv x') ⊗ₜ[R] y') +
          tensorIn (C := C') (D := D) hpq'
            (castMod (R := R) hpv.symm (h.s (p.1 - 1) (C.d (p.1 - 1) (castMod (R := R) hpv x'))) ⊗ₜ[R] y') := by
        intro pv qv hpv hpq' x' y'
        subst hpv
        have hsucc := LinearMap.congr_fun (h.homotopy_succ (p.1 - 1)) x'
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hsucc
        simp only [castMod_rfl]
        rw [hsucc, TensorProduct.add_tmul, map_add]
      exact h_step p.1 (n + 1 - p.1) hm_eq.symm hpq x y
  | add a b iha ihb =>
    simp only [map_add] at iha ihb ⊢
    rw [← sub_add_sub_comm, iha, ihb]
    abel

/-- Tensoring a chain homotopy on the left with the identity on `D`. -/
def tensorHomotopyLeft {C C' : ChainCx R} {φ₁ φ₂ : ChainMap C C'}
    (h : ChainHomotopy φ₁ φ₂) (D : ChainCx R) :
    ChainHomotopy (tensorMap φ₁ (ChainMap.id D)) (tensorMap φ₂ (ChainMap.id D)) where
  s := tensorHomotopyLeftMap h D
  homotopy_zero := LinearMap.ext (tensorHomotopyLeft_zero_aux h D)
  homotopy_succ n := LinearMap.ext (tensorHomotopyLeft_succ_aux h D n)

def tensorHomotopyRightComp (C : ChainCx R) {D D' : ChainCx R}
    {ψ₁ ψ₂ : ChainMap D D'} (h : ChainHomotopy ψ₁ ψ₂) (n : ℕ) (p : Fin (n + 1)) :
    C.X p.1 ⊗[R] D.X (n - p.1) →ₗ[R] TensorObj C D' (n + 1) :=
  ((-1 : R) ^ p.1) •
    (tensorIn (C := C) (D := D') (p := p.1) (q := n - p.1 + 1) (by omega)).comp
      (TensorProduct.map LinearMap.id (h.s (n - p.1)))

/-- Linear map component for `tensorHomotopyRight`. -/
def tensorHomotopyRightMap (C : ChainCx R) {D D' : ChainCx R}
    {ψ₁ ψ₂ : ChainMap D D'} (h : ChainHomotopy ψ₁ ψ₂) (n : ℕ) :
    TensorObj C D n →ₗ[R] TensorObj C D' (n + 1) where
  toFun z := ∑ p : Fin (n + 1), tensorHomotopyRightComp C h n p (z p)
  map_add' x y := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, ← Finset.smul_sum]

theorem tensorHomotopyRight_zero_aux (C : ChainCx R) {D D' : ChainCx R}
    {ψ₁ ψ₂ : ChainMap D D'} (h : ChainHomotopy ψ₁ ψ₂) (z : TensorObj C D 0) :
    tensorMapFun (ChainMap.id C) ψ₁ 0 z - tensorMapFun (ChainMap.id C) ψ₂ 0 z =
      tensorD C D' 0 (tensorHomotopyRightMap C h 0 z) := by
  rw [tensorObj_eq_sum z, map_sum, map_sum, map_sum,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero]
  induction z 0 using TensorProduct.inductionOn with
  | tmul x y =>
    have hz0 := LinearMap.congr_fun h.homotopy_zero y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hz0
    have hL : ∀ hpq : 0 + 0 = 0,
        tensorMapFun (ChainMap.id C) ψ₁ 0 (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) -
        tensorMapFun (ChainMap.id C) ψ₂ 0 (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) =
        tensorIn (C := C) (D := D') rfl (x ⊗ₜ[R] (ψ₁.f 0 y - ψ₂.f 0 y)) := by
      intro hpq
      funext p
      fin_cases p
      simp [tensorMapFun, tensorIn, ChainMap.id, TensorProduct.tmul_sub]
    rw [hL _, hz0]
    change tensorIn (C := C) (D := D') rfl (x ⊗ₜ[R] D'.d 0 (h.s 0 y)) =
      tensorD C D' 0 (∑ p : Fin 1, tensorHomotopyRightComp C h 0 p
        (tensorIn (C := C) (D := D) (Nat.add_sub_cancel' (Nat.le_of_lt_succ (0 : Fin 1).2))
          (x ⊗ₜ[R] y) p))
    rw [Fin.sum_univ_one, tensorIn_apply_self]
    dsimp [tensorHomotopyRightComp]
    simp only [pow_zero, one_smul]
    rw [tensorD_tensorIn (C := C) (D := D') (p := 0) (q := 1) (n := 0) rfl]
    simp only [lt_self_iff_false, ↓reduceDIte, zero_lt_one, zero_add, pow_zero, one_smul,
      castMod_rfl]
  | add a b iha ihb =>
    simp only [map_add] at iha ihb ⊢
    rw [← sub_add_sub_comm, iha, ihb]

private theorem tensorHomotopyRight_hp_aux {C D D' : ChainCx R}
    {ψ₁ ψ₂ : ChainMap D D'} (h : ChainHomotopy ψ₁ ψ₂) {n p' p a b : ℕ}
    (hp' : p' = p - 1) (hab : a = b) (ha : p' + (a + 1) = n + 1) (hb : p - 1 + (b + 1) = n + 1)
    (hx : C.X (p - 1) = C.X p') (hy : D.X b = D.X a)
    (x : C.X (p - 1)) (y : D.X b) :
    ((-1 : R) ^ p') • tensorIn (C := C) (D := D') (p := p') (q := a + 1)
      (n := n + 1) ha (cast hx x ⊗ₜ[R] h.s a (cast hy y)) =
    ((-1 : R) ^ (p - 1)) • tensorIn (C := C) (D := D') (p := p - 1) (q := b + 1)
      (n := n + 1) hb (x ⊗ₜ[R] h.s b y) := by
  subst hp'; subst hab; rfl

private theorem tensorHomotopyRight_hq_aux {C D D' : ChainCx R}
    {ψ₁ ψ₂ : ChainMap D D'} (h : ChainHomotopy ψ₁ ψ₂) {n p0 p a b : ℕ}
    (hp : p0 = p) (hab : a = b) (ha : p0 + (a + 1) = n + 1) (hb : p + (b + 1) = n + 1)
    (hx : C.X p = C.X p0) (hy : D.X b = D.X a) (hqs : b + 1 = n + 1 - p)
    (x : C.X p) (y : D.X b) :
    tensorIn (C := C) (D := D') (p := p0) (q := a + 1) (n := n + 1) ha
      (cast hx x ⊗ₜ[R] h.s a (cast hy y)) =
    tensorIn (C := C) (D := D') (p := p) (q := n + 1 - p) (by omega)
      (x ⊗ₜ[R] castMod (R := R) hqs (h.s b y)) := by
  subst hp; subst hab
  have hgen : ∀ (m : ℕ) (hm : a + 1 = m) (hm1 : p0 + m = n + 1),
      tensorIn (C := C) (D := D') (p := p0) (q := a + 1) (n := n + 1) ha
        (x ⊗ₜ[R] h.s a y) =
      tensorIn (C := C) (D := D') (p := p0) (q := m) (n := n + 1) hm1
        (x ⊗ₜ[R] castMod (R := R) hm (h.s a y)) := by
    intro m hm hm1; subst hm; rfl
  exact hgen (n + 1 - p0) hqs (by omega)

theorem tensorHomotopyRight_succ_aux (C : ChainCx R) {D D' : ChainCx R}
    {ψ₁ ψ₂ : ChainMap D D'} (h : ChainHomotopy ψ₁ ψ₂) (n : ℕ) (z : TensorObj C D (n + 1)) :
    tensorMapFun (ChainMap.id C) ψ₁ (n + 1) z - tensorMapFun (ChainMap.id C) ψ₂ (n + 1) z =
      tensorD C D' (n + 1) (tensorHomotopyRightMap C h (n + 1) z) +
        tensorHomotopyRightMap C h n (tensorD C D n z) := by
  rw [tensorObj_eq_sum z, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction z p using TensorProduct.inductionOn with
  | tmul x y =>
    have hpq : p.1 + (n + 1 - p.1) = n + 1 := Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)
    have hterm1 : tensorMapFun (ChainMap.id C) ψ₁ (n + 1)
          (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) -
        tensorMapFun (ChainMap.id C) ψ₂ (n + 1)
          (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) =
        tensorIn (C := C) (D := D') hpq (x ⊗ₜ[R] (ψ₁.f (n + 1 - p.1) y - ψ₂.f (n + 1 - p.1) y)) := by
      funext i
      by_cases hi : i.1 = p.1
      · have hi_eq : i = p := Fin.ext hi
        subst hi_eq
        simp [tensorMapFun, tensorIn, ChainMap.id, TensorProduct.tmul_sub]
      · simp [tensorMapFun, tensorIn_apply_ne hpq _ hi]
    have hS1 : tensorHomotopyRightMap C h (n + 1) (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) =
        ((-1 : R) ^ p.1) • tensorIn (C := C) (D := D') (p := p.1) (q := n + 1 - p.1 + 1)
          (by omega) (x ⊗ₜ[R] h.s (n + 1 - p.1) y) := by
      change (∑ j : Fin (n + 2), tensorHomotopyRightComp C h (n + 1) j
          (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y) j)) = _
      rw [Finset.sum_eq_single p]
      · rw [tensorIn_apply_self]
        dsimp [tensorHomotopyRightComp]
      · intro j _ hne
        rw [tensorIn_apply_ne hpq _ (fun hj => hne (Fin.ext hj)), map_zero]
      · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
    have h_dS : tensorD C D' (n + 1)
          (tensorHomotopyRightMap C h (n + 1) (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y))) =
        (if hp : 0 < p.1 then
          ((-1 : R) ^ p.1) • tensorIn (C := C) (D := D') (p := p.1 - 1)
            (q := n + 1 - p.1 + 1) (by omega)
            (C.d (p.1 - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R] h.s (n + 1 - p.1) y)
        else 0) +
        tensorIn (C := C) (D := D') hpq (x ⊗ₜ[R] D'.d (n + 1 - p.1) (h.s (n + 1 - p.1) y)) := by
      rw [hS1, map_smul]
      rw [tensorD_tensorIn (C := C) (D := D') (p := p.1) (q := n + 1 - p.1 + 1) (n := n + 1)
        (by omega)]
      rw [smul_add]
      congr 1
      · split_ifs with hp <;> simp
      · simp only [Nat.zero_lt_succ, ↓reduceDIte]
        rw [smul_smul, ← mul_pow]
        simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
        have hgen : ∀ (m : ℕ) (hm : m = n + 1 - p.1),
            tensorIn (C := C) (D := D') (p := p.1) (q := m) (by omega)
              (x ⊗ₜ[R] D'.d m (castMod (R := R) (by omega) (h.s (n + 1 - p.1) y))) =
            tensorIn (C := C) (D := D') hpq (x ⊗ₜ[R] D'.d (n + 1 - p.1) (h.s (n + 1 - p.1) y)) := by
          intro m hm; subst hm; rfl
        exact hgen (n + 1 - p.1 + 1 - 1) (Nat.add_sub_cancel _ 1)
    have h_Sd : tensorHomotopyRightMap C h n
          (tensorD C D n (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y))) =
        (if hp : 0 < p.1 then
          ((-1 : R) ^ (p.1 - 1)) • tensorIn (C := C) (D := D') (p := p.1 - 1)
            (q := n + 1 - p.1 + 1) (by omega)
            (C.d (p.1 - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R] h.s (n + 1 - p.1) y)
        else 0) +
        (if hq : 0 < n + 1 - p.1 then
          tensorIn (C := C) (D := D') hpq
            (x ⊗ₜ[R] castMod (R := R) (by omega)
              (h.s (n + 1 - p.1 - 1) (D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))))
        else 0) := by
      change (∑ j : Fin (n + 1), tensorHomotopyRightComp C h n j
          (tensorD C D n (tensorIn (C := C) (D := D) hpq (x ⊗ₜ[R] y)) j)) = _
      rw [tensorD_tensorIn (C := C) (D := D) hpq x y]
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      congr 1
      · split_ifs with hp
        · let p' : Fin (n + 1) := ⟨p.1 - 1, by omega⟩
          rw [Finset.sum_eq_single p']
          · rw [tensorIn_apply_self]
            dsimp [tensorHomotopyRightComp]
            simp only [castTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            have hq_eq : n - p'.1 = n + 1 - p.1 := by simp [p']; omega
            have ha' : p'.1 + (n - p'.1 + 1) = n + 1 := by omega
            have hb' : p.1 - 1 + (n + 1 - p.1 + 1) = n + 1 := by omega
            clear hterm1 hS1 h_dS
            exact tensorHomotopyRight_hp_aux h (p' := p'.1) (p := p.1) (a := n - p'.1)
              (b := n + 1 - p.1) rfl hq_eq ha' hb' _ _
              (C.d (p.1 - 1) (castMod (R := R) (by omega) x)) y
          · intro j _ hne
            rw [tensorIn_apply_ne (n := n) (p := p.1 - 1) (q := n + 1 - p.1) (by omega) _
              (fun hj => hne (Fin.ext hj)), map_zero]
          · intro hmem; exact absurd (Finset.mem_univ p') hmem
        · simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
      · split_ifs with hq
        · let p0 : Fin (n + 1) := ⟨p.1, by omega⟩
          simp only [Pi.smul_apply, map_smul]
          rw [Finset.sum_eq_single_of_mem p0 (Finset.mem_univ p0)]
          · rw [tensorIn_apply_self]
            dsimp [tensorHomotopyRightComp]
            simp only [castTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            rw [smul_smul, ← mul_pow]
            simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
            have hq_eq : n - p0.1 = n + 1 - p.1 - 1 := by simp [p0]; omega
            have ha' : p0.1 + (n - p0.1 + 1) = n + 1 := by omega
            have hb' : p.1 + (n + 1 - p.1 - 1 + 1) = n + 1 := by omega
            clear hterm1 hS1 h_dS
            exact tensorHomotopyRight_hq_aux h (p0 := p0.1) (p := p.1) (a := n - p0.1)
              (b := n + 1 - p.1 - 1) rfl hq_eq ha' hb' _ _ (by omega) x
              (D.d (n + 1 - p.1 - 1) (castMod (R := R) (by omega) y))
          · intro j _ hne
            rw [tensorIn_apply_ne (n := n) (p := p.1) (q := n + 1 - p.1 - 1) (by omega) _
              (fun hj => hne (Fin.ext hj)), map_zero, smul_zero]
        · simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
    rw [hterm1, h_dS, h_Sd]
    have hcancel : (if hp : 0 < p.1 then
          ((-1 : R) ^ p.1) • tensorIn (C := C) (D := D') (p := p.1 - 1)
            (q := n + 1 - p.1 + 1) (n := n + 1) (by omega)
            (C.d (p.1 - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R] h.s (n + 1 - p.1) y)
        else 0) +
        (if hp : 0 < p.1 then
          ((-1 : R) ^ (p.1 - 1)) • tensorIn (C := C) (D := D') (p := p.1 - 1)
            (q := n + 1 - p.1 + 1) (n := n + 1) (by omega)
            (C.d (p.1 - 1) (castMod (R := R) (by omega) x) ⊗ₜ[R] h.s (n + 1 - p.1) y)
        else 0) = 0 := by
      split_ifs with hp
      · rw [← add_smul]
        have hp_eq : p.1 = (p.1 - 1) + 1 := by omega
        conv_lhs => lhs; rw [hp_eq, pow_succ]
        simp
      · rfl
    have hreassoc : ∀ a b c d : TensorObj C D' (n + 1),
        (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by abel
    rw [hreassoc, hcancel, zero_add]
    rcases Nat.eq_zero_or_pos (n + 1 - p.1) with hq0 | hq_pos
    · clear hterm1 hS1 h_dS h_Sd hcancel hreassoc
      simp only [hq0, lt_self_iff_false, ↓reduceDIte, add_zero]
      have h_step : ∀ (pv qv : ℕ) (hqv : qv = 0) (hpq' : pv + qv = n + 1)
          (x' : C.X pv) (y' : D.X qv),
          tensorIn (C := C) (D := D') hpq' (x' ⊗ₜ[R] (ψ₁.f qv y' - ψ₂.f qv y')) =
          tensorIn (C := C) (D := D') hpq' (x' ⊗ₜ[R] D'.d qv (h.s qv y')) := by
        intro pv qv hqv hpq' x' y'
        subst hqv
        have hz0 := LinearMap.congr_fun h.homotopy_zero y'
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hz0
        rw [hz0]
      exact h_step p.1 (n + 1 - p.1) hq0 hpq x y
    · simp only [hq_pos, ↓reduceDIte]
      clear hterm1 hS1 h_dS h_Sd hcancel hreassoc
      have hm_eq : (n + 1 - p.1 - 1) + 1 = n + 1 - p.1 := by omega
      have h_step : ∀ (pv qv : ℕ) (hqv : qv = (n + 1 - p.1 - 1) + 1) (hpq' : pv + qv = n + 1)
          (x' : C.X pv) (y' : D.X qv),
          tensorIn (C := C) (D := D') hpq' (x' ⊗ₜ[R] (ψ₁.f qv y' - ψ₂.f qv y')) =
          tensorIn (C := C) (D := D') hpq' (x' ⊗ₜ[R] D'.d qv (h.s qv y')) +
          tensorIn (C := C) (D := D') hpq'
            (x' ⊗ₜ[R] castMod (R := R) hqv.symm
              (h.s (n + 1 - p.1 - 1) (D.d (n + 1 - p.1 - 1) (castMod (R := R) hqv y')))) := by
        intro pv qv hqv hpq' x' y'
        subst hqv
        have hsucc := LinearMap.congr_fun (h.homotopy_succ (n + 1 - p.1 - 1)) y'
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hsucc
        simp only [castMod_rfl]
        rw [hsucc, TensorProduct.tmul_add, map_add]
      exact h_step p.1 (n + 1 - p.1) hm_eq.symm hpq x y
  | add a b iha ihb =>
    simp only [map_add] at iha ihb ⊢
    rw [← sub_add_sub_comm, iha, ihb]
    abel

/-- Tensoring a chain homotopy on the right with the identity on `C`. -/
def tensorHomotopyRight (C : ChainCx R) {D D' : ChainCx R} {ψ₁ ψ₂ : ChainMap D D'}
    (h : ChainHomotopy ψ₁ ψ₂) :
    ChainHomotopy (tensorMap (ChainMap.id C) ψ₁) (tensorMap (ChainMap.id C) ψ₂) where
  s := tensorHomotopyRightMap C h
  homotopy_zero := LinearMap.ext (tensorHomotopyRight_zero_aux C h)
  homotopy_succ n := LinearMap.ext (tensorHomotopyRight_succ_aux C h n)

/-- Tensor product of two chain homotopy equivalences. -/
def tensorHomotopyEquiv {C C' D D' : ChainCx R}
    (hC : ChainHomotopyEquiv C C') (hD : ChainHomotopyEquiv D D') :
    ChainHomotopyEquiv (tensorChain C D) (tensorChain C' D') where
  toFun := tensorMap hC.toFun hD.toFun
  invFun := tensorMap hC.invFun hD.invFun
  left_inv := by
    rw [← tensorMap_comp, ← tensorMap_id C D]
    refine ChainHomotopy.trans ?_ (tensorHomotopyRight C hD.left_inv)
    have h1 := ChainHomotopy.compRight (tensorHomotopyLeft hC.left_inv D)
      (tensorMap (ChainMap.id C) (hD.invFun.comp hD.toFun))
    simp only [← tensorMap_comp] at h1
    exact h1
  right_inv := by
    rw [← tensorMap_comp, ← tensorMap_id C' D']
    refine ChainHomotopy.trans ?_ (tensorHomotopyRight C' hD.right_inv)
    have h1 := ChainHomotopy.compRight (tensorHomotopyLeft hC.right_inv D')
      (tensorMap (ChainMap.id C') (hD.toFun.comp hD.invFun))
    simp only [← tensorMap_comp] at h1
    exact h1

/-- `tensorChain (constChain R) (constChain R)` is chain homotopy equivalent to `constChain R`. -/
def constTensorEquiv (R : Type*) [CommRing R] :
    ChainHomotopyEquiv (tensorChain (constChain R) (constChain R)) (constChain R) where
  toFun :=
    { f := fun
        | 0 => {
            toFun := fun z => TensorProduct.lift (LinearMap.lsmul R R) (z 0)
            map_add' := fun x y => map_add _ (x 0) (y 0)
            map_smul' := fun c x => map_smul _ c (x 0) }
        | _ + 1 => 0
      comm := fun
        | 0 => by
          ext z
          simp only [LinearMap.comp_apply, LinearMap.zero_apply]
          symm
          change TensorProduct.lift (LinearMap.lsmul R R)
            ((tensorChain (constChain R) (constChain R)).d 0 z 0) = 0
          have hsub : Subsingleton ((tensorChain (constChain R) (constChain R)).X 1) :=
            tensorChain_const_subsingleton 0
          rw [Subsingleton.elim z 0, map_zero]
          rfl
        | _ + 1 => by
          ext z
          change PUnit.unit = PUnit.unit
          rfl }
  invFun :=
    { f := fun
        | 0 =>
          { toFun := fun r p => match p with
              | ⟨0, _⟩ => r ⊗ₜ[R] (1 : R)
            map_add' := fun x y => by
              funext p
              fin_cases p
              exact TensorProduct.add_tmul x y (1 : R)
            map_smul' := fun c x => by
              funext p
              fin_cases p
              exact TensorProduct.smul_tmul' c x (1 : R) }
        | _ + 1 => 0
      comm := fun
        | 0 => by
          ext x
          have hx : (constChain R).d 0 x = 0 := rfl
          dsimp only [LinearMap.comp_apply]
          rw [hx, map_zero]
          change (tensorChain (constChain R) (constChain R)).d 0 0 = 0
          exact map_zero _
        | n + 1 => by
          ext x
          have hsub : Subsingleton ((tensorChain (constChain R) (constChain R)).X (n + 1)) :=
            tensorChain_const_subsingleton n
          exact Subsingleton.elim _ _ }
  left_inv :=
    { s := fun _ => 0
      homotopy_zero := by
        ext1 z
        funext p
        fin_cases p
        dsimp only [ChainMap.comp_f, ChainMap.id_f, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.id_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply, Pi.sub_apply]
        let z0 : R ⊗[R] R := z 0
        change (TensorProduct.lift (LinearMap.lsmul R R) z0) ⊗ₜ[R] (1 : R) - z0 = 0
        induction z0 using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.lift.tmul, LinearMap.lsmul_apply, smul_eq_mul]
          have h1 : (a * b) ⊗ₜ[R] (1 : R) = a ⊗ₜ[R] b := by
            rw [mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
          rw [h1, sub_self]
        | add x y ihx ihy =>
          simp only [map_add]
          rw [TensorProduct.add_tmul]
          calc (TensorProduct.lift (LinearMap.lsmul R R)) x ⊗ₜ[R] 1 +
                (TensorProduct.lift (LinearMap.lsmul R R)) y ⊗ₜ[R] 1 - (x + y)
              = ((TensorProduct.lift (LinearMap.lsmul R R)) x ⊗ₜ[R] 1 - x) +
                ((TensorProduct.lift (LinearMap.lsmul R R)) y ⊗ₜ[R] 1 - y) := by abel
            _ = 0 + 0 := by rw [ihx, ihy]
            _ = 0 := zero_add 0
      homotopy_succ := fun n => by
        ext z
        have hsub : Subsingleton ((tensorChain (constChain R) (constChain R)).X (n + 1)) :=
          tensorChain_const_subsingleton n
        exact Subsingleton.elim _ _ }
  right_inv :=
    { s := fun _ => 0
      homotopy_zero := by
        ext1
        change TensorProduct.lift (LinearMap.lsmul R R) ((1 : R) ⊗ₜ[R] (1 : R)) - (1 : R) = 0
        simp [TensorProduct.lift.tmul]
      homotopy_succ := fun n => by
        apply LinearMap.ext
        intro x
        change PUnit.unit = PUnit.unit
        rfl }

/-- Augmentation map on degree-`n` singular chains: sums the coefficients. -/
noncomputable def augmentationDeg (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X]
    (n : ℕ) : SingularChainObj R X n →ₗ[R] R where
  toFun c := c.sum (fun _ r => r)
  map_add' x y := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  map_smul' c x := by
    dsimp only [SingularChainObj] at x
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun _ => rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum]

@[simp]
theorem augmentationDeg_single (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X]
    (n : ℕ) (σ : C(Δ n, X)) (r : R) :
    augmentationDeg R X n (Finsupp.single σ r) = r := by
  simp [augmentationDeg]

/-- Augmentation chain map `singularChain R X → constChain R`. -/
noncomputable def augmentationMap (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] :
    ChainMap (singularChain R X) (constChain R) where
  f
    | 0 => augmentationDeg R X 0
    | _ + 1 => 0
  comm
    | 0 => by
      apply Finsupp.lhom_ext'
      intro σ
      ext1
      symm
      change augmentationDeg R X 0 (singularD R X 0 (Finsupp.single σ (1 : R))) = 0
      rw [singularD_single, Fin.sum_univ_two]
      simp [augmentationDeg_single]
    | _ + 1 => by
      ext c
      change PUnit.unit = PUnit.unit
      rfl

/-- Linear map for `singularChain_punit_homotopyEquiv.left_inv`. -/
noncomputable def punitLeftHomotopyFun (R : Type*) [CommRing R] (n : ℕ) :
    SingularChainObj R Unit n →ₗ[R] SingularChainObj R Unit (n + 1) :=
  if n % 2 = 0 then 0
  else (Finsupp.lsingle (ContinuousMap.const (Δ (n + 1)) ())).comp (-augmentationDeg R Unit n)

private theorem punit_hd_even (R : Type*) [CommRing R] (m : ℕ) (hm : m % 2 = 0) :
    singularD R Unit m (Finsupp.single (ContinuousMap.const (Δ (m + 1)) ()) (1 : R)) = 0 := by
  rw [singularD_single]
  have hsub : ∀ i : Fin (m + 2),
      (ContinuousMap.const (Δ (m + 1)) ()).comp (faceMap i) =
        ContinuousMap.const (Δ m) () := fun _ => Subsingleton.elim _ _
  simp only [hsub, Finsupp.smul_single, smul_eq_mul, mul_one]
  change (∑ i : Fin (m + 2), Finsupp.singleAddHom (ContinuousMap.const (Δ m) ()) ((-1 : R) ^ i.1)) = 0
  rw [← map_sum]
  have hsum : (∑ i : Fin (m + 2), (-1 : R) ^ i.1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
    have hm2 : m + 2 = 2 * (k + 1) := by omega
    rw [hm2]
    clear hsub hk hm hm2
    induction k with
    | zero => simp [Finset.sum_range_succ]
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (-1 : R) ^ (2 * (k + 1)) = 1 := by rw [pow_mul]; simp
      have h2 : (-1 : R) ^ (2 * (k + 1) + 1) = -1 := by rw [pow_succ, pow_mul]; simp
      rw [h1, h2]; ring
  rw [hsum, map_zero]

private theorem punit_hd_odd (R : Type*) [CommRing R] (m : ℕ) (hm : m % 2 = 1) :
    singularD R Unit m (Finsupp.single (ContinuousMap.const (Δ (m + 1)) ()) (1 : R)) =
      Finsupp.single (ContinuousMap.const (Δ m) ()) (1 : R) := by
  rw [singularD_single]
  have hsub : ∀ i : Fin (m + 2),
      (ContinuousMap.const (Δ (m + 1)) ()).comp (faceMap i) =
        ContinuousMap.const (Δ m) () := fun _ => Subsingleton.elim _ _
  simp only [hsub, Finsupp.smul_single, smul_eq_mul, mul_one]
  change (∑ i : Fin (m + 2), Finsupp.singleAddHom (ContinuousMap.const (Δ m) ()) ((-1 : R) ^ i.1)) =
    Finsupp.single (ContinuousMap.const (Δ m) ()) 1
  rw [← map_sum]
  have hsum : (∑ i : Fin (m + 2), (-1 : R) ^ i.1) = 1 := by
    rw [Fin.sum_univ_eq_sum_range]
    have hm1 : (m + 1) % 2 = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm1
    have hm2 : m + 2 = 2 * k + 1 := by omega
    rw [hm2, Finset.sum_range_succ]
    have hzero : (∑ x ∈ Finset.range (2 * k), (-1 : R) ^ x) = 0 := by
      clear hsub hk hm hm1 hm2
      induction k with
      | zero => simp
      | succ k ih =>
        rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : (-1 : R) ^ (2 * k) = 1 := by rw [pow_mul]; simp
        have h2 : (-1 : R) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; simp
        rw [h1, h2]; ring
    rw [hzero, zero_add, pow_mul]
    simp
  rw [hsum]
  rfl

/-- `singularChain R Unit` is chain homotopy equivalent to `constChain R`. -/
noncomputable def singularChain_punit_homotopyEquiv (R : Type*) [CommRing R] :
    ChainHomotopyEquiv (singularChain R Unit) (constChain R) where
  toFun := augmentationMap R Unit
  invFun :=
    { f := fun
        | 0 => Finsupp.lsingle (ContinuousMap.const (Δ 0) ())
        | _ + 1 => 0
      comm := fun
        | 0 => by
          ext x
          change singularD R Unit 0 0 = Finsupp.single (ContinuousMap.const (Δ 0) ()) (0 : R)
          simp
        | _ + 1 => by
          ext x
          change singularD R Unit (_ + 1) 0 = 0
          simp }
  left_inv :=
    { s := punitLeftHomotopyFun R
      homotopy_zero := by
        apply Finsupp.lhom_ext'
        intro σ
        ext1
        have hσ : σ = ContinuousMap.const (Δ 0) () := Subsingleton.elim _ _
        subst hσ
        change Finsupp.single (ContinuousMap.const (Δ 0) ())
            (augmentationDeg R Unit 0 (Finsupp.single (ContinuousMap.const (Δ 0) ()) (1 : R))) -
            Finsupp.single (ContinuousMap.const (Δ 0) ()) (1 : R) =
          singularD R Unit 0 (punitLeftHomotopyFun R 0
            (Finsupp.single (ContinuousMap.const (Δ 0) ()) (1 : R)))
        simp [punitLeftHomotopyFun, augmentationDeg_single]
      homotopy_succ := fun n => by
        apply Finsupp.lhom_ext'
        intro σ
        ext1
        have hσ : σ = ContinuousMap.const (Δ (n + 1)) () := Subsingleton.elim _ _
        subst hσ
        change 0 - Finsupp.single (ContinuousMap.const (Δ (n + 1)) ()) (1 : R) =
          singularD R Unit (n + 1) (punitLeftHomotopyFun R (n + 1)
            (Finsupp.single (ContinuousMap.const (Δ (n + 1)) ()) (1 : R))) +
            punitLeftHomotopyFun R n (singularD R Unit n
              (Finsupp.single (ContinuousMap.const (Δ (n + 1)) ()) (1 : R)))
        rw [zero_sub]
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
        · have hn1' : (n + 1) % 2 = 1 := by omega
          simp only [punitLeftHomotopyFun, hn0, ↓reduceIte, hn1', one_ne_zero, LinearMap.zero_apply,
            add_zero, LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.lsingle_apply,
            augmentationDeg_single, map_neg, punit_hd_odd R (n + 1) hn1']
        · have hn1' : (n + 1) % 2 = 0 := by omega
          simp only [punitLeftHomotopyFun, hn1, one_ne_zero, ↓reduceIte, hn1', LinearMap.zero_apply,
            map_zero, zero_add, LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.lsingle_apply]
          rw [punit_hd_odd R n hn1, augmentationDeg_single, Finsupp.single_neg] }
  right_inv :=
    { s := fun _ => 0
      homotopy_zero := by
        ext1
        simp [augmentationMap]
        change augmentationDeg R Unit 0 (Finsupp.single (ContinuousMap.const (Δ 0) ()) (1 : R)) - (1 : R) = 0
        rw [augmentationDeg_single, sub_self]
      homotopy_succ := fun n => by
        ext x
        change PUnit.unit = PUnit.unit
        rfl }

theorem singularMap_id (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] :
    singularMap R (ContinuousMap.id X) = ChainMap.id (singularChain R X) := by
  apply ChainMap.ext
  intro n
  dsimp [singularChain, SingularChainObj]
  apply Finsupp.lhom_ext'
  intro σ
  ext1
  change (singularMap R (ContinuousMap.id X)).f n (Finsupp.single σ (1 : R)) =
    Finsupp.single σ (1 : R)
  rw [singularMap_single]
  rfl

theorem singularMap_comp (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    singularMap R (g.comp f) = (singularMap R g).comp (singularMap R f) := by
  apply ChainMap.ext
  intro n
  dsimp [singularChain, SingularChainObj]
  apply Finsupp.lhom_ext'
  intro σ
  ext1
  change (singularMap R (g.comp f)).f n (Finsupp.single σ (1 : R)) =
    (singularMap R g).f n ((singularMap R f).f n (Finsupp.single σ (1 : R)))
  rw [singularMap_single, singularMap_single, singularMap_single, ContinuousMap.comp_assoc]

/-- Any contractible space has singular chain complex chain homotopy equivalent to `constChain R`,
with `toFun = augmentationMap R X`. -/
noncomputable def singularChain_contractible_homotopyEquiv (R : Type*) [CommRing R]
    (X : Type*) [TopologicalSpace X] (x₀ : X) (H : C(unitInterval × X, X))
    (h1 : ∀ x, H (1, x) = x) (h0 : ∀ x, H (0, x) = x₀) :
    ChainHomotopyEquiv (singularChain R X) (constChain R) where
  toFun := augmentationMap R X
  invFun :=
    (singularMap R (ContinuousMap.const Unit x₀)).comp
      (singularChain_punit_homotopyEquiv R).invFun
  left_inv := by
    let p : C(X, Unit) := ContinuousMap.const X ()
    let i : C(Unit, X) := ContinuousMap.const Unit x₀
    have hprism : ChainHomotopy (singularMap R (i.comp p)) (ChainMap.id (singularChain R X)) := by
      have hpr := prismHomotopy R H
      have hH1 : H.comp ((ContinuousMap.const X (1 : unitInterval)).prodMk (ContinuousMap.id X)) =
          ContinuousMap.id X := by
        ext x; exact h1 x
      have hH0 : H.comp ((ContinuousMap.const X (0 : unitInterval)).prodMk (ContinuousMap.id X)) =
          i.comp p := by
        ext x; exact h0 x
      rw [hH1, hH0, singularMap_id] at hpr
      exact hpr.symm
    have hp_equiv : ChainMap.comp (singularChain_punit_homotopyEquiv R).toFun (singularMap R p) =
        augmentationMap R X := by
      apply ChainMap.ext
      intro n
      cases n with
      | zero =>
        dsimp [singularChain, SingularChainObj]
        apply Finsupp.lhom_ext'
        intro σ
        ext1
        change augmentationDeg R Unit 0 ((singularMap R p).f 0 (Finsupp.single σ (1 : R))) =
          augmentationDeg R X 0 (Finsupp.single σ (1 : R))
        rw [singularMap_single, augmentationDeg_single, augmentationDeg_single]
      | succ n =>
        apply LinearMap.ext
        intro c
        change PUnit.unit = PUnit.unit
        rfl
    have hmid : ChainHomotopy
        (((singularMap R i).comp (singularChain_punit_homotopyEquiv R).invFun).comp
          (augmentationMap R X))
        (singularMap R (i.comp p)) := by
      rw [← hp_equiv]
      have hleft := ChainHomotopy.compLeft (singularMap R i)
        (ChainHomotopy.compRight (singularChain_punit_homotopyEquiv R).left_inv (singularMap R p))
      have hid : ((ChainMap.id (singularChain R Unit)).comp (singularMap R p)) =
          singularMap R p := rfl
      rw [hid, ← singularMap_comp] at hleft
      exact hleft
    exact ChainHomotopy.trans hmid hprism
  right_inv :=
    { s := fun _ => 0
      homotopy_zero := by
        ext1
        change augmentationDeg R X 0 (singularMapFun R (ContinuousMap.const Unit x₀) 0
          (Finsupp.single (ContinuousMap.const (Δ 0) ()) (1 : R))) - (1 : R) = 0
        rw [singularMapFun_single, augmentationDeg_single, sub_self]
      homotopy_succ := fun n => by
        ext x
        change PUnit.unit = PUnit.unit
        rfl }

/-- Vertex `0` of `Δ p`. -/
noncomputable def simplexVertexZero (p : ℕ) : Δ p where
  weights := Finsupp.single 0 1
  nonneg := fun j => by
    by_cases hj : j = 0 <;> simp [hj]
  total := by simp

/-- Straight-line contraction of `Δ p` onto vertex `0`. -/
noncomputable def simplexContraction (p : ℕ) : C(unitInterval × Δ p, Δ p) where
  toFun ts :=
    { weights := ts.1.1 • ts.2.weights + (1 - ts.1.1) • (simplexVertexZero p).weights
      nonneg := fun j => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg
          (mul_nonneg ts.1.2.1 (ts.2.nonneg j))
          (mul_nonneg (sub_nonneg.mpr ts.1.2.2) ((simplexVertexZero p).nonneg j))
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [sum_weights_eq_one ts.2, sum_weights_eq_one (simplexVertexZero p)]
        ring }
  continuous_toFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (p + 1))).continuous_iff,
      continuous_pi_iff]
    intro j
    have hw : Continuous (fun ts : unitInterval × Δ p => ts.2.weights j) :=
      (Convexity.StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd
    have ht : Continuous (fun ts : unitInterval × Δ p => ts.1.1) :=
      continuous_subtypeVal.comp continuous_fst
    change Continuous (fun ts : unitInterval × Δ p =>
      ts.1.1 * ts.2.weights j + (1 - ts.1.1) * (simplexVertexZero p).weights j)
    fun_prop

/-- `singularChain R (Δ p)` is chain homotopy equivalent to `constChain R`. -/
noncomputable def simplex_homotopyEquiv (R : Type*) [CommRing R] (p : ℕ) :
    ChainHomotopyEquiv (singularChain R (Δ p)) (constChain R) :=
  singularChain_contractible_homotopyEquiv R (Δ p) (simplexVertexZero p) (simplexContraction p)
    (fun s => by
      apply Convexity.StdSimplex.ext
      ext j
      simp [simplexContraction])
    (fun s => by
      apply Convexity.StdSimplex.ext
      ext j
      simp [simplexContraction])

/-- `singularChain R (Δ p × Δ q)` is chain homotopy equivalent to `constChain R`. -/
noncomputable def prod_simplex_homotopyEquiv (R : Type*) [CommRing R] (p q : ℕ) :
    ChainHomotopyEquiv (singularChain R (Δ p × Δ q)) (constChain R) :=
  let H : C(unitInterval × (Δ p × Δ q), Δ p × Δ q) :=
    ⟨fun ts => (simplexContraction p (ts.1, ts.2.1), simplexContraction q (ts.1, ts.2.2)),
      by fun_prop⟩
  singularChain_contractible_homotopyEquiv R (Δ p × Δ q)
    (simplexVertexZero p, simplexVertexZero q) H
    (fun ⟨x, y⟩ => by
      ext1
      · apply Convexity.StdSimplex.ext; ext j; simp [H, simplexContraction]
      · apply Convexity.StdSimplex.ext; ext j; simp [H, simplexContraction])
    (fun ⟨x, y⟩ => by
      ext1
      · apply Convexity.StdSimplex.ext; ext j; simp [H, simplexContraction]
      · apply Convexity.StdSimplex.ext; ext j; simp [H, simplexContraction])

/-- `tensorChain (singularChain R (Δ p)) (singularChain R (Δ q))` is chain homotopy equivalent
to `constChain R`. -/
noncomputable def tensor_simplex_homotopyEquiv (R : Type*) [CommRing R] (p q : ℕ) :
    ChainHomotopyEquiv (tensorChain (singularChain R (Δ p)) (singularChain R (Δ q))) (constChain R) :=
  (tensorHomotopyEquiv (simplex_homotopyEquiv R p) (simplex_homotopyEquiv R q)).trans
    (constTensorEquiv R)

theorem exists_preimage_succ_of_equiv {C : ChainCx R} (he : ChainHomotopyEquiv C (constChain R))
    {n : ℕ} (z : C.X (n + 1)) (hz : C.d n z = 0) :
    ∃ w : C.X (n + 2), C.d (n + 1) w = z := by
  refine ⟨-he.left_inv.s (n + 1) z, ?_⟩
  have h := LinearMap.congr_fun (he.left_inv.homotopy_succ n) z
  simp only [ChainMap.comp_f, ChainMap.id_f, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero, add_zero] at h
  have hzero : he.invFun.f (n + 1) (he.toFun.f (n + 1) z) = 0 := by
    have hsub : Subsingleton ((constChain R).X (n + 1)) := inferInstanceAs (Subsingleton PUnit)
    rw [Subsingleton.elim (he.toFun.f (n + 1) z) 0, map_zero]
  rw [hzero, zero_sub] at h
  rw [map_neg, ← h, neg_neg]

theorem exists_preimage_zero_of_equiv {C : ChainCx R} (he : ChainHomotopyEquiv C (constChain R))
    (z : C.X 0) (hz : he.toFun.f 0 z = 0) :
    ∃ w : C.X 1, C.d 0 w = z := by
  refine ⟨-he.left_inv.s 0 z, ?_⟩
  have h := LinearMap.congr_fun he.left_inv.homotopy_zero z
  simp only [ChainMap.comp_f, ChainMap.id_f, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, hz, map_zero, zero_sub] at h
  rw [map_neg, ← h, neg_neg]

end AcyclicModels

section EilenbergZilberTheorem

variable {R : Type*} [CommRing R]

/-- General alternating face-map cancellation: for any `R`-module `M` and any map
`F : C(Δ n, X) → M`, the double sum `∑ i, ∑ j, (-1)^(i+j) • F (faceMap i ∘ faceMap j)` vanishes. -/
theorem sum_faceMap_comp_faceMap_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (F : C(Δ n, Δ (n + 2)) → M) :
    (∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      ((-1 : R) ^ (i.1 + j.1)) • F ((faceMap i).comp (faceMap j))) = 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  let S_le : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.1.1 ≤ p.2.1)
  let S_gt : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  have hpart : (∑ p : Fin (n + 3) × Fin (n + 2),
      ((-1 : R) ^ (p.1.1 + p.2.1)) • F ((faceMap p.1).comp (faceMap p.2))) =
      (∑ p ∈ S_le, ((-1 : R) ^ (p.1.1 + p.2.1)) • F ((faceMap p.1).comp (faceMap p.2))) +
      (∑ p ∈ S_gt, ((-1 : R) ^ (p.1.1 + p.2.1)) • F ((faceMap p.1).comp (faceMap p.2))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1)]
    congr 1
    refine Finset.sum_congr (by ext p; simp [S_gt]) (fun _ _ => rfl)
  rw [hpart]
  have hbij : (∑ p ∈ S_le, ((-1 : R) ^ (p.1.1 + p.2.1)) • F ((faceMap p.1).comp (faceMap p.2))) =
      -(∑ p ∈ S_gt, ((-1 : R) ^ (p.1.1 + p.2.1)) • F ((faceMap p.1).comp (faceMap p.2))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun p => (p.2.succ, ⟨min p.1.1 (n + 1), by omega⟩))
      (fun q => (⟨q.2.1, by have := q.2.isLt; omega⟩, ⟨q.1.1 - 1, by have := q.1.isLt; omega⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      omega
    · intro q hq
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro p hp
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp_lt : p.1.1 ≤ n + 1 := by have := p.2.isLt; omega
      ext <;> simp [min_eq_left hp_lt]
    · intro q hq
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hq_lt : q.2.1 ≤ n + 1 := by have := q.2.isLt; omega
      ext
      · simp; omega
      · simp [min_eq_left hq_lt]
    · intro p hp
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp_lt : p.1.1 ≤ n + 1 := by have := p.2.isLt; omega
      let i' : Fin (n + 2) := ⟨min p.1.1 (n + 1), by omega⟩
      have hi_eq : p.1 = i'.castSucc := Fin.ext (by simp [i', min_eq_left hp_lt])
      have hface : (faceMap p.1).comp (faceMap p.2) =
          (faceMap p.2.succ).comp (faceMap i') := by
        rw [hi_eq]
        exact faceMap_comp_faceMap (i := i') (j := p.2) (by simp [i', min_eq_left hp_lt, hp])
      have hpow : (-1 : R) ^ (p.1.1 + p.2.1) = -((-1 : R) ^ (p.2.succ.1 + i'.1)) := by
        simp only [Fin.val_succ, i', min_eq_left hp_lt, pow_add]
        ring
      rw [hface, hpow, neg_smul]
  rw [hbij, neg_add_cancel]

theorem tensorMapFun_comp {C C' C'' D D' D'' : ChainCx R}
    (φ : ChainMap C C') (φ' : ChainMap C' C'')
    (ψ : ChainMap D D') (ψ' : ChainMap D' D'') (n : ℕ) (z : TensorObj C D n) :
    tensorMapFun φ' ψ' n (tensorMapFun φ ψ n z) =
      tensorMapFun (φ'.comp φ) (ψ'.comp ψ) n z :=
  LinearMap.congr_fun (congrArg (fun m => m.f n) (tensorMap_comp φ' φ ψ' ψ).symm) z

theorem tensorMapFun_comm {C C' D D' : ChainCx R} (φ : ChainMap C C') (ψ : ChainMap D D')
    (n : ℕ) (z : TensorObj C D (n + 1)) :
    tensorD C' D' n (tensorMapFun φ ψ (n + 1) z) =
      tensorMapFun φ ψ n (tensorD C D n z) :=
  LinearMap.congr_fun ((tensorMap φ ψ).comm n) z

theorem singularMapFun_comp (R : Type*) [CommRing R] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (z : SingularChainObj R X n) :
    singularMapFun R g n (singularMapFun R f n z) = singularMapFun R (g.comp f) n z := by
  rw [← LinearMap.comp_apply]
  exact LinearMap.congr_fun (congrArg (fun m => m.f n) (singularMap_comp R g f).symm) z

theorem tensorMapFun_singular_tensorIn_zero (R : Type*) [CommRing R] {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (x : SingularChainObj R X 0) (y : SingularChainObj R Y 0) :
    tensorMapFun (singularMap R f) (singularMap R g) 0
      (tensorIn (C := singularChain R X) (D := singularChain R Y) (n := 0) rfl (x ⊗ₜ[R] y)) =
      tensorIn (C := singularChain R X') (D := singularChain R Y') (n := 0) rfl
        (singularMapFun R f 0 x ⊗ₜ[R] singularMapFun R g 0 y) := by
  ext p
  have hp : p = 0 := Fin.ext (by omega)
  subst hp
  rfl

@[simp]
theorem tensor_simplex_homotopyEquiv_toFun_zero (R : Type*) [CommRing R] (p q : ℕ)
    (x : SingularChainObj R (Δ p) 0) (y : SingularChainObj R (Δ q) 0) :
    (tensor_simplex_homotopyEquiv R p q).toFun.f 0
      (tensorIn (C := singularChain R (Δ p)) (D := singularChain R (Δ q)) (n := 0) rfl (x ⊗ₜ[R] y)) =
      augmentationDeg R (Δ p) 0 x * augmentationDeg R (Δ q) 0 y := by
  change (constTensorEquiv R).toFun.f 0
    (tensorMapFun (augmentationMap R (Δ p)) (augmentationMap R (Δ q)) 0
      (tensorIn (C := singularChain R (Δ p)) (D := singularChain R (Δ q)) (n := 0) rfl (x ⊗ₜ[R] y))) = _
  have h1 : tensorMapFun (augmentationMap R (Δ p)) (augmentationMap R (Δ q)) 0
      (tensorIn (C := singularChain R (Δ p)) (D := singularChain R (Δ q)) (n := 0) rfl (x ⊗ₜ[R] y)) =
      tensorIn (C := constChain R) (D := constChain R) (p := 0) (q := 0) (n := 0) rfl
        ((augmentationDeg R (Δ p) 0 x : (constChain R).X 0) ⊗ₜ[R]
          (augmentationDeg R (Δ q) 0 y : (constChain R).X 0)) := by
    ext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
  rw [h1]
  change TensorProduct.lift (LinearMap.lsmul R R)
    (augmentationDeg R (Δ p) 0 x ⊗ₜ[R] augmentationDeg R (Δ q) 0 y) = _
  rw [TensorProduct.lift.tmul, LinearMap.lsmul_apply, smul_eq_mul]

/-- The diagonal map `Δ n → Δ n × Δ n`. -/
noncomputable def diagSimplex (n : ℕ) : C(Δ n, Δ n × Δ n) :=
  (ContinuousMap.id (Δ n)).prodMk (ContinuousMap.id (Δ n))

theorem diagSimplex_comp_faceMap {n : ℕ} (i : Fin (n + 2)) :
    (diagSimplex (n + 1)).comp (faceMap i) =
      ((faceMap i).prodMap (faceMap i)).comp (diagSimplex n) := by
  ext1 s; rfl

/-- Target boundary for the universal Alexander-Whitney element `AW_univ (n + 1)`. -/
noncomputable def awTarget (R : Type*) [CommRing R] (n : ℕ)
    (u : TensorObj (singularChain R (Δ n)) (singularChain R (Δ n)) n) :
    TensorObj (singularChain R (Δ (n + 1))) (singularChain R (Δ (n + 1))) n :=
  ∑ i : Fin (n + 2), ((-1 : R) ^ i.1) •
    (tensorMapFun (singularMap R (faceMap i)) (singularMap R (faceMap i)) n u)

/-- Boundary invariant for the universal Alexander-Whitney chain. -/
def isAWBoundary (R : Type*) [CommRing R] :
    ∀ n : ℕ, TensorObj (singularChain R (Δ n)) (singularChain R (Δ n)) n → Prop
  | 0, u => u = tensorIn (C := singularChain R (Δ 0)) (D := singularChain R (Δ 0)) rfl
      (Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R) ⊗ₜ[R]
        Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R))
  | m + 1, u => ∃ prev : TensorObj (singularChain R (Δ m)) (singularChain R (Δ m)) m,
      tensorD (singularChain R (Δ (m + 1))) (singularChain R (Δ (m + 1))) m u =
        awTarget R m prev

theorem awUniv_exists (R : Type*) [CommRing R] (n : ℕ)
    (u : TensorObj (singularChain R (Δ n)) (singularChain R (Δ n)) n)
    (hu : isAWBoundary R n u) :
    ∃ w : TensorObj (singularChain R (Δ (n + 1))) (singularChain R (Δ (n + 1))) (n + 1),
      tensorD (singularChain R (Δ (n + 1))) (singularChain R (Δ (n + 1))) n w =
        awTarget R n u := by
  cases n with
  | zero =>
    refine exists_preimage_zero_of_equiv (tensor_simplex_homotopyEquiv R 1 1) (awTarget R 0 u) ?_
    have h0 : u = tensorIn (C := singularChain R (Δ 0)) (D := singularChain R (Δ 0)) rfl
        (Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R) ⊗ₜ[R]
          Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R)) := hu
    rw [h0, awTarget, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    let f0 : TensorObj (singularChain R (Δ 1)) (singularChain R (Δ 1)) 0 →ₗ[R] R :=
      (tensor_simplex_homotopyEquiv R 1 1).toFun.f 0
    have heval : ∀ i : Fin 2,
        f0 (tensorMapFun (singularMap R (faceMap i)) (singularMap R (faceMap i)) 0
            (tensorIn (C := singularChain R (Δ 0)) (D := singularChain R (Δ 0)) rfl
              (Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R) ⊗ₜ[R]
                Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R)))) = (1 : R) := by
      intro i
      have hmap : tensorMapFun (singularMap R (faceMap i)) (singularMap R (faceMap i)) 0
          (tensorIn (C := singularChain R (Δ 0)) (D := singularChain R (Δ 0)) rfl
            (Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R) ⊗ₜ[R]
              Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R))) =
          tensorIn (C := singularChain R (Δ 1)) (D := singularChain R (Δ 1)) (n := 0) rfl
            (Finsupp.single (faceMap i) (1 : R) ⊗ₜ[R] Finsupp.single (faceMap i) (1 : R)) := by
        rw [tensorMapFun_singular_tensorIn_zero, singularMapFun_single, ContinuousMap.comp_id]
      rw [hmap]
      exact (tensor_simplex_homotopyEquiv_toFun_zero R 1 1
        (Finsupp.single (faceMap i) (1 : R)) (Finsupp.single (faceMap i) (1 : R))).trans
        (by dsimp [constChain, ConstObj]; rw [augmentationDeg_single, mul_one])
    change f0 _ = 0
    rw [f0.map_add, f0.map_neg, heval 0, heval 1, add_neg_cancel]
  | succ m =>
    refine exists_preimage_succ_of_equiv (tensor_simplex_homotopyEquiv R (m + 2) (m + 2))
      (awTarget R (m + 1) u) ?_
    change tensorD (singularChain R (Δ (m + 2))) (singularChain R (Δ (m + 2))) m
      (awTarget R (m + 1) u) = 0
    obtain ⟨prev, hprev⟩ := hu
    simp only [awTarget, map_sum, map_smul]
    have hcomm : ∀ i : Fin (m + 3),
        tensorD (singularChain R (Δ (m + 2))) (singularChain R (Δ (m + 2))) m
          (tensorMapFun (singularMap R (faceMap i)) (singularMap R (faceMap i)) (m + 1) u) =
        tensorMapFun (singularMap R (faceMap i)) (singularMap R (faceMap i)) m
          (tensorD (singularChain R (Δ (m + 1))) (singularChain R (Δ (m + 1))) m u) :=
      fun i => tensorMapFun_comm (singularMap R (faceMap i)) (singularMap R (faceMap i)) m u
    simp_rw [hcomm, hprev, awTarget, map_sum, map_smul, Finset.smul_sum, smul_smul]
    have hcomp : ∀ (i : Fin (m + 3)) (j : Fin (m + 2)),
        ((-1 : R) ^ i.1 * (-1 : R) ^ j.1) •
          tensorMapFun (singularMap R (faceMap i)) (singularMap R (faceMap i)) m
            (tensorMapFun (singularMap R (faceMap j)) (singularMap R (faceMap j)) m prev) =
        ((-1 : R) ^ (i.1 + j.1)) •
          tensorMapFun (singularMap R ((faceMap i).comp (faceMap j)))
            (singularMap R ((faceMap i).comp (faceMap j))) m prev := by
      intro i j
      rw [← pow_add, tensorMapFun_comp, singularMap_comp]
    simp_rw [hcomp]
    exact sum_faceMap_comp_faceMap_eq_zero (R := R) (n := m)
      (fun σ => tensorMapFun (singularMap R σ) (singularMap R σ) m prev)

/-- Universal Alexander-Whitney chain `AW_univ n ∈ C_n(Δ n) ⊗ C_n(Δ n)` together with
its boundary invariant. -/
noncomputable def awUnivPair (R : Type*) [CommRing R] :
    ∀ n : ℕ, { u : TensorObj (singularChain R (Δ n)) (singularChain R (Δ n)) n //
      isAWBoundary R n u }
  | 0 =>
    ⟨tensorIn (C := singularChain R (Δ 0)) (D := singularChain R (Δ 0)) rfl
      (Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R) ⊗ₜ[R]
        Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R)), rfl⟩
  | n + 1 =>
    let prev := awUnivPair R n
    ⟨Classical.choose (awUniv_exists R n prev.1 prev.2),
      ⟨prev.1, Classical.choose_spec (awUniv_exists R n prev.1 prev.2)⟩⟩

/-- The universal Alexander-Whitney chain in degree `n`. -/
noncomputable def awUniv (R : Type*) [CommRing R] (n : ℕ) :
    TensorObj (singularChain R (Δ n)) (singularChain R (Δ n)) n :=
  (awUnivPair R n).1

theorem awUniv_zero (R : Type*) [CommRing R] :
    awUniv R 0 = tensorIn (C := singularChain R (Δ 0)) (D := singularChain R (Δ 0)) rfl
      (Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R) ⊗ₜ[R]
        Finsupp.single (ContinuousMap.id (Δ 0)) (1 : R)) :=
  (awUnivPair R 0).2

theorem tensorD_awUniv (R : Type*) [CommRing R] (n : ℕ) :
    tensorD (singularChain R (Δ (n + 1))) (singularChain R (Δ (n + 1))) n (awUniv R (n + 1)) =
      awTarget R n (awUniv R n) :=
  Classical.choose_spec (awUniv_exists R n (awUnivPair R n).1 (awUnivPair R n).2)

/-- The Alexander-Whitney chain map on degree `n` chains. -/
noncomputable def awFun (R : Type*) [CommRing R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) :
    SingularChainObj R (X × Y) n →ₗ[R] TensorObj (singularChain R X) (singularChain R Y) n :=
  Finsupp.lift (TensorObj (singularChain R X) (singularChain R Y) n) R C(Δ n, X × Y)
    (fun σ => tensorMapFun (singularMap R (ContinuousMap.fst.comp σ))
      (singularMap R (ContinuousMap.snd.comp σ)) n (awUniv R n))

@[simp]
theorem awFun_single (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (σ : C(Δ n, X × Y)) (r : R) :
    awFun R X Y n (Finsupp.single σ r) =
      r • tensorMapFun (singularMap R (ContinuousMap.fst.comp σ))
        (singularMap R (ContinuousMap.snd.comp σ)) n (awUniv R n) := by
  simp [awFun]

/-- The Alexander-Whitney chain map `AW : C_*(X × Y) → C_*(X) ⊗ C_*(Y)`. -/
noncomputable def AW (R : Type*) [CommRing R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    ChainMap (singularChain R (X × Y)) (tensorChain (singularChain R X) (singularChain R Y)) where
  f := awFun R X Y
  comm n := by
    apply Finsupp.lhom_ext
    intro σ r
    change tensorD (singularChain R X) (singularChain R Y) n (awFun R X Y (n + 1) (Finsupp.single σ r)) =
      awFun R X Y n (singularD R (X × Y) n (Finsupp.single σ r))
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    rw [LinearMap.map_smul, awFun_single, one_smul, LinearMap.map_smul]
    rw [LinearMap.map_smul, singularD_single, LinearMap.map_smul]
    congr 1
    rw [tensorMapFun_comm, tensorD_awUniv, awTarget, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul (awFun R X Y n), awFun_single, one_smul,
      LinearMap.map_smul (tensorMapFun (singularMap R (ContinuousMap.fst.comp σ))
        (singularMap R (ContinuousMap.snd.comp σ)) n),
      tensorMapFun_comp]
    simp only [← singularMap_comp]
    rfl

theorem aw_natural_fun (R : Type*) [CommRing R] {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (z : SingularChainObj R (X × Y) n) :
    tensorMapFun (singularMap R f) (singularMap R g) n (awFun R X Y n z) =
      awFun R X' Y' n (singularMapFun R (f.prodMap g) n z) := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add σ r z _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih]
    congr 1
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    rw [LinearMap.map_smul, awFun_single, one_smul, LinearMap.map_smul,
      LinearMap.map_smul, singularMapFun_single, LinearMap.map_smul,
      awFun_single, one_smul]
    congr 1
    rw [tensorMapFun_comp]
    simp only [← singularMap_comp]
    rfl

/-- Naturality of the Alexander-Whitney map with respect to continuous maps `f : C(X, X')`,
`g : C(Y, Y')`. -/
theorem aw_natural (R : Type*) [CommRing R] {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) :
    (tensorMap (singularMap R f) (singularMap R g)).comp (AW R X Y) =
      (AW R X' Y').comp (singularMap R (f.prodMap g)) := by
  apply ChainMap.ext
  intro n
  apply LinearMap.ext
  intro z
  exact aw_natural_fun R f g n z

/-- Left-face boundary sum for the universal Eilenberg-Zilber chain. -/
noncomputable def ezTargetSuccLeft (R : Type*) [CommRing R] (p' q : ℕ)
    (u : SingularChainObj R (Δ p' × Δ q) (p' + q)) :
    SingularChainObj R (Δ (p' + 1) × Δ q) (p' + q) :=
  ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
    singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q))) (p' + q) u

/-- Right-face boundary sum for the universal Eilenberg-Zilber chain. -/
noncomputable def ezTargetSuccRight (R : Type*) [CommRing R] (p q' : ℕ)
    (u : SingularChainObj R (Δ p × Δ q') (p + q')) :
    SingularChainObj R (Δ p × Δ (q' + 1)) (p + q') :=
  ((-1 : R) ^ p) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
    singularMapFun R ((ContinuousMap.id (Δ p)).prodMap (faceMap j)) (p + q') u

/-- Target boundary for the universal Eilenberg-Zilber chain at `(p, q)` with `p + q = n + 1`. -/
noncomputable def ezTarget (R : Type*) [CommRing R] (n : ℕ)
    (prev : ∀ p q : ℕ, p + q = n → SingularChainObj R (Δ p × Δ q) (p + q))
    (p q : ℕ) (hpq : p + q = n + 1) : SingularChainObj R (Δ p × Δ q) n :=
  match p, q with
  | 0, 0 => 0
  | p' + 1, 0 => castMod (R := R) (by omega) (ezTargetSuccLeft R p' 0 (prev p' 0 (by omega)))
  | 0, q' + 1 => castMod (R := R) (by omega) (ezTargetSuccRight R 0 q' (prev 0 q' (by omega)))
  | p' + 1, q' + 1 =>
    castMod (R := R) (by omega) (ezTargetSuccLeft R p' (q' + 1) (prev p' (q' + 1) (by omega))) +
    castMod (R := R) (by omega) (ezTargetSuccRight R (p' + 1) q' (prev (p' + 1) q' (by omega)))

/-- Boundary invariant for level `n` of the universal Eilenberg-Zilber chains. -/
def isEZLevel (R : Type*) [CommRing R] :
    ∀ n : ℕ, (∀ p q : ℕ, p + q = n → SingularChainObj R (Δ p × Δ q) (p + q)) → Prop
  | 0, f => f 0 0 rfl = Finsupp.single (diagSimplex 0) (1 : R)
  | m + 1, f => ∃ prev : ∀ p q : ℕ, p + q = m → SingularChainObj R (Δ p × Δ q) (p + q),
      ∀ p q (hpq : p + q = m + 1),
        singularD R (Δ p × Δ q) m (castMod (R := R) hpq (f p q hpq)) =
          ezTarget R m prev p q hpq

theorem singularD_ezTargetSuccLeft (R : Type*) [CommRing R] (p' q m : ℕ) (hm : p' + q = m + 1)
    (u : SingularChainObj R (Δ p' × Δ q) (p' + q)) :
    singularD R (Δ (p' + 1) × Δ q) m (castMod (R := R) hm (ezTargetSuccLeft R p' q u)) =
      ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
        singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q))) m
          (singularD R (Δ p' × Δ q) m (castMod (R := R) hm u)) := by
  have hgen : ∀ (k : ℕ) (hk : k = p' + q) (hm' : k = m + 1)
      (u' : SingularChainObj R (Δ p' × Δ q) k),
      singularD R (Δ (p' + 1) × Δ q) m
        (castMod (R := R) hm' (∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
          singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q))) k u')) =
        ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
          singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q))) m
            (singularD R (Δ p' × Δ q) m (castMod (R := R) hm' u')) := by
    intro k _ hm' u'
    subst hm'
    simp only [castMod_rfl, map_sum, LinearMap.map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact LinearMap.congr_fun
      ((singularMap R ((faceMap i).prodMap (ContinuousMap.id (Δ q)))).comm m) u'
  exact hgen (p' + q) rfl hm u

theorem singularD_ezTargetSuccRight (R : Type*) [CommRing R] (p q' m : ℕ) (hm : p + q' = m + 1)
    (u : SingularChainObj R (Δ p × Δ q') (p + q')) :
    singularD R (Δ p × Δ (q' + 1)) m (castMod (R := R) hm (ezTargetSuccRight R p q' u)) =
      ((-1 : R) ^ p) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
        singularMapFun R ((ContinuousMap.id (Δ p)).prodMap (faceMap j)) m
          (singularD R (Δ p × Δ q') m (castMod (R := R) hm u)) := by
  have hgen : ∀ (k : ℕ) (hk : k = p + q') (hm' : k = m + 1)
      (u' : SingularChainObj R (Δ p × Δ q') k),
      singularD R (Δ p × Δ (q' + 1)) m
        (castMod (R := R) hm' (((-1 : R) ^ p) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
          singularMapFun R ((ContinuousMap.id (Δ p)).prodMap (faceMap j)) k u')) =
        ((-1 : R) ^ p) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
          singularMapFun R ((ContinuousMap.id (Δ p)).prodMap (faceMap j)) m
            (singularD R (Δ p × Δ q') m (castMod (R := R) hm' u')) := by
    intro k _ hm' u'
    subst hm'
    simp only [castMod_rfl, LinearMap.map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact LinearMap.congr_fun
      ((singularMap R ((ContinuousMap.id (Δ p)).prodMap (faceMap j))).comm m) u'
  exact hgen (p + q') rfl hm u

theorem ezUniv_exists (R : Type*) [CommRing R] (n : ℕ)
    (prev : ∀ p q : ℕ, p + q = n → SingularChainObj R (Δ p × Δ q) (p + q))
    (hprev : isEZLevel R n prev) (p q : ℕ) (hpq : p + q = n + 1) :
    ∃ w : SingularChainObj R (Δ p × Δ q) (p + q),
      singularD R (Δ p × Δ q) n (castMod (R := R) hpq w) = ezTarget R n prev p q hpq := by
  have hcast : ∀ w' : SingularChainObj R (Δ p × Δ q) (n + 1),
      singularD R (Δ p × Δ q) n w' = ezTarget R n prev p q hpq →
      ∃ w : SingularChainObj R (Δ p × Δ q) (p + q),
        singularD R (Δ p × Δ q) n (castMod (R := R) hpq w) = ezTarget R n prev p q hpq := by
    intro w' hw'
    refine ⟨castMod (R := R) hpq.symm w', ?_⟩
    have hcm : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (x : SingularChainObj R (Δ p × Δ q) b),
        castMod (R := R) h1 (castMod (R := R) h2 x) = x := by
      intro a b h1 h2 x; subst h1; rfl
    rw [hcm]
    exact hw'
  cases n with
  | zero =>
    have haug0 : (prod_simplex_homotopyEquiv R p q).toFun.f 0 (ezTarget R 0 prev p q hpq) = 0 := by
      have h0 : prev 0 0 rfl = Finsupp.single (diagSimplex 0) (1 : R) := hprev
      have haug : ∀ {X : Type} [TopologicalSpace X] (f : C(Δ 0 × Δ 0, X)),
          augmentationDeg R X 0 (singularMapFun R f 0 (prev 0 0 rfl)) = (1 : R) := by
        intro X _ f
        rw [h0, singularMapFun_single, augmentationDeg_single]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          have hq0 : q' = 0 := by omega
          subst hq0
          simp only [ezTarget, ezTargetSuccRight, pow_zero, one_smul, castMod_rfl]
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
          change augmentationDeg R (Δ 0 × Δ 1) 0 _ = 0
          rw [map_add, map_neg, haug, haug, add_neg_cancel]
      | succ p' =>
        cases q with
        | zero =>
          have hp0 : p' = 0 := by omega
          subst hp0
          simp only [ezTarget, ezTargetSuccLeft, castMod_rfl]
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
          change augmentationDeg R (Δ 1 × Δ 0) 0 _ = 0
          rw [map_add, map_neg, haug, haug, add_neg_cancel]
        | succ q' => omega
    obtain ⟨w', hw'⟩ := exists_preimage_zero_of_equiv (prod_simplex_homotopyEquiv R p q)
      (ezTarget R 0 prev p q hpq) haug0
    exact hcast w' hw'
  | succ m =>
    have hcyc : singularD R (Δ p × Δ q) m (ezTarget R (m + 1) prev p q hpq) = 0 := by
      obtain ⟨prev2, hprev2⟩ := hprev
      have hleft_zero : ∀ (p'' q₀ : ℕ) (hpq₀ : (p'' + 1) + q₀ = m + 1),
          (∑ i : Fin (p'' + 3), ((-1 : R) ^ i.1) •
            singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q₀))) m
              (castMod (R := R) (by omega)
                (ezTargetSuccLeft R p'' q₀ (prev2 p'' q₀ (by omega))))) = 0 := by
        intro p'' q₀ hpq₀
        have h_eq : p'' + q₀ = m := by omega
        subst h_eq
        simp only [castMod_rfl, ezTargetSuccLeft, map_sum, LinearMap.map_smul,
          Finset.smul_sum, smul_smul]
        have hcomp : ∀ (i : Fin (p'' + 3)) (j : Fin (p'' + 2)),
            ((-1 : R) ^ i.1 * (-1 : R) ^ j.1) •
              singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q₀))) (p'' + q₀)
                (singularMapFun R ((faceMap j).prodMap (ContinuousMap.id (Δ q₀))) (p'' + q₀)
                  (prev2 p'' q₀ rfl)) =
            ((-1 : R) ^ (i.1 + j.1)) •
              singularMapFun R (((faceMap i).comp (faceMap j)).prodMap (ContinuousMap.id (Δ q₀)))
                (p'' + q₀) (prev2 p'' q₀ rfl) := by
          intro i j
          rw [← pow_add, singularMapFun_comp]
          rfl
        simp_rw [hcomp]
        exact sum_faceMap_comp_faceMap_eq_zero (R := R) (n := p'')
          (fun σ => singularMapFun R (σ.prodMap (ContinuousMap.id (Δ q₀))) (p'' + q₀)
            (prev2 p'' q₀ rfl))
      have hright_zero : ∀ (p₀ q'' : ℕ) (hpq₀ : p₀ + (q'' + 1) = m + 1),
          (∑ j : Fin (q'' + 3), ((-1 : R) ^ j.1) •
            singularMapFun R ((ContinuousMap.id (Δ p₀)).prodMap (faceMap j)) m
              (castMod (R := R) (by omega)
                (ezTargetSuccRight R p₀ q'' (prev2 p₀ q'' (by omega))))) = 0 := by
        intro p₀ q'' hpq₀
        have h_eq : p₀ + q'' = m := by omega
        subst h_eq
        simp only [castMod_rfl, ezTargetSuccRight, LinearMap.map_smul, map_sum,
          Finset.smul_sum, smul_smul]
        have hcomp : ∀ (j : Fin (q'' + 3)) (k : Fin (q'' + 2)),
            ((-1 : R) ^ j.1 * ((-1 : R) ^ p₀ * (-1 : R) ^ k.1)) •
              singularMapFun R ((ContinuousMap.id (Δ p₀)).prodMap (faceMap j)) (p₀ + q'')
                (singularMapFun R ((ContinuousMap.id (Δ p₀)).prodMap (faceMap k)) (p₀ + q'')
                  (prev2 p₀ q'' rfl)) =
            ((-1 : R) ^ p₀) • (((-1 : R) ^ (j.1 + k.1)) •
              singularMapFun R ((ContinuousMap.id (Δ p₀)).prodMap ((faceMap j).comp (faceMap k)))
                (p₀ + q'') (prev2 p₀ q'' rfl)) := by
          intro j k
          rw [← mul_assoc, mul_comm ((-1 : R) ^ j.1) ((-1 : R) ^ p₀), mul_assoc, ← pow_add,
            ← smul_smul, singularMapFun_comp]
          rfl
        simp_rw [hcomp, ← Finset.smul_sum]
        rw [sum_faceMap_comp_faceMap_eq_zero (R := R) (n := q'')
          (fun τ => singularMapFun R ((ContinuousMap.id (Δ p₀)).prodMap τ) (p₀ + q'')
            (prev2 p₀ q'' rfl)), smul_zero]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          cases q' with
          | zero => omega
          | succ q'' =>
            simp only [ezTarget]
            rw [singularD_ezTargetSuccRight R 0 (q'' + 1) m (by omega), hprev2 0 (q'' + 1) (by omega)]
            simp only [ezTarget]
            rw [hright_zero 0 q'' (by omega), smul_zero]
      | succ p' =>
        cases q with
        | zero =>
          cases p' with
          | zero => omega
          | succ p'' =>
            simp only [ezTarget]
            rw [singularD_ezTargetSuccLeft R (p'' + 1) 0 m (by omega), hprev2 (p'' + 1) 0 (by omega)]
            simp only [ezTarget]
            exact hleft_zero p'' 0 (by omega)
        | succ q' =>
          simp only [ezTarget, map_add]
          rw [singularD_ezTargetSuccLeft R p' (q' + 1) m (by omega),
            singularD_ezTargetSuccRight R (p' + 1) q' m (by omega),
            hprev2 p' (q' + 1) (by omega), hprev2 (p' + 1) q' (by omega)]
          have hcross :
              (∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
                singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ (q' + 1)))) m
                  (castMod (R := R) (by omega)
                    (ezTargetSuccRight R p' q' (prev2 p' q' (by omega))))) +
              ((-1 : R) ^ (p' + 1)) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
                singularMapFun R ((ContinuousMap.id (Δ (p' + 1))).prodMap (faceMap j)) m
                  (castMod (R := R) (by omega)
                    (ezTargetSuccLeft R p' q' (prev2 p' q' (by omega)))) = 0 := by
            have hm_eq : p' + q' = m := by omega
            subst hm_eq
            simp only [castMod_rfl, ezTargetSuccRight, ezTargetSuccLeft, LinearMap.map_smul,
              map_sum, Finset.smul_sum, smul_smul]
            have h1 : ∀ (i : Fin (p' + 2)) (j : Fin (q' + 2)),
                ((-1 : R) ^ i.1 * ((-1 : R) ^ p' * (-1 : R) ^ j.1)) •
                  singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ (q' + 1)))) (p' + q')
                    (singularMapFun R ((ContinuousMap.id (Δ p')).prodMap (faceMap j)) (p' + q')
                      (prev2 p' q' rfl)) =
                ((-1 : R) ^ p' * ((-1 : R) ^ i.1 * (-1 : R) ^ j.1)) •
                  singularMapFun R ((faceMap i).prodMap (faceMap j)) (p' + q') (prev2 p' q' rfl) := by
              intro i j
              rw [singularMapFun_comp]
              congr 1
              ring
            have h2 : ∀ (j : Fin (q' + 2)) (i : Fin (p' + 2)),
                ((-1 : R) ^ (p' + 1) * ((-1 : R) ^ j.1 * (-1 : R) ^ i.1)) •
                  singularMapFun R ((ContinuousMap.id (Δ (p' + 1))).prodMap (faceMap j)) (p' + q')
                    (singularMapFun R ((faceMap i).prodMap (ContinuousMap.id (Δ q'))) (p' + q')
                      (prev2 p' q' rfl)) =
                -((-1 : R) ^ p' * ((-1 : R) ^ i.1 * (-1 : R) ^ j.1)) •
                  singularMapFun R ((faceMap i).prodMap (faceMap j)) (p' + q') (prev2 p' q' rfl) := by
              intro j i
              rw [singularMapFun_comp]
              congr 1
              rw [pow_succ]; ring
            simp_rw [h1, h2]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun j i => -((-1 : R) ^ p' * ((-1 : R) ^ i.1 * (-1 : R) ^ j.1)) •
                singularMapFun R ((faceMap i).prodMap (faceMap j)) (p' + q') (prev2 p' q' rfl))]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [neg_smul, add_neg_cancel]
          cases p' with
          | zero =>
            cases q' with
            | zero =>
              simp only [ezTarget]
              exact hcross
            | succ q'' =>
              simp only [ezTarget, map_add, Finset.sum_add_distrib, smul_add]
              rw [hright_zero 1 q'' (by omega), smul_zero, add_zero]
              exact hcross
          | succ p'' =>
            cases q' with
            | zero =>
              simp only [ezTarget, map_add, smul_add, Finset.sum_add_distrib]
              rw [hleft_zero p'' (0 + 1) (by omega)]
              simp only [zero_add, hcross]
            | succ q'' =>
              simp only [ezTarget, map_add, Finset.sum_add_distrib, smul_add]
              rw [hleft_zero p'' (q'' + 2) (by omega), zero_add,
                hright_zero (p'' + 2) q'' (by omega), smul_zero, add_zero]
              exact hcross
    obtain ⟨w', hw'⟩ := exists_preimage_succ_of_equiv (prod_simplex_homotopyEquiv R p q)
      (ezTarget R (m + 1) prev p q hpq) hcyc
    exact hcast w' hw'

/-- Universal Eilenberg-Zilber chains at level `n = p + q`. -/
noncomputable def ezUnivLevel (R : Type*) [CommRing R] :
    ∀ n : ℕ, { f : ∀ p q : ℕ, p + q = n → SingularChainObj R (Δ p × Δ q) (p + q) //
      isEZLevel R n f }
  | 0 =>
    ⟨fun p q hpq => by
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      exact Finsupp.single (diagSimplex 0) (1 : R),
      by simp [isEZLevel]⟩
  | n + 1 =>
    let prev := ezUnivLevel R n
    ⟨fun p q hpq => Classical.choose (ezUniv_exists R n prev.1 prev.2 p q hpq),
      ⟨prev.1, fun p q hpq => Classical.choose_spec (ezUniv_exists R n prev.1 prev.2 p q hpq)⟩⟩

/-- The universal Eilenberg-Zilber chain `EZ_univ p q ∈ C_{p+q}(Δ p × Δ q)`. -/
noncomputable def ezUniv (R : Type*) [CommRing R] (p q : ℕ) :
    SingularChainObj R (Δ p × Δ q) (p + q) :=
  (ezUnivLevel R (p + q)).1 p q rfl

theorem ezUniv_zero (R : Type*) [CommRing R] :
    ezUniv R 0 0 = Finsupp.single (diagSimplex 0) (1 : R) :=
  (ezUnivLevel R 0).2

theorem singularD_ezUniv_eq (R : Type*) [CommRing R] (p q n : ℕ) (hn : p + q = n + 1) :
    singularD R (Δ p × Δ q) n (castMod (R := R) hn (ezUniv R p q)) =
      ezTarget R n (ezUnivLevel R n).1 p q hn := by
  have hgen : ∀ (k : ℕ) (hk : p + q = k) (hn' : k = n + 1),
      singularD R (Δ p × Δ q) n
        (castMod (R := R) (hk.trans hn') ((ezUnivLevel R k).1 p q hk)) =
      ezTarget R n (ezUnivLevel R n).1 p q (hk.trans hn') := by
    intro k hk hn'
    subst hn'
    exact Classical.choose_spec (ezUniv_exists R n (ezUnivLevel R n).1 (ezUnivLevel R n).2
      p q hk)
  exact hgen (p + q) rfl hn

theorem singularD_ezUniv_succ_zero (R : Type*) [CommRing R] (p' : ℕ) :
    singularD R (Δ (p' + 1) × Δ 0) (p' + 0) (ezUniv R (p' + 1) 0) =
      ezTargetSuccLeft R p' 0 (ezUniv R p' 0) := by
  have h := singularD_ezUniv_eq R (p' + 1) 0 (p' + 0) rfl
  dsimp only [ezTarget, castMod_rfl] at h
  exact h

theorem singularD_ezUniv_zero_succ (R : Type*) [CommRing R] (q' : ℕ) :
    singularD R (Δ 0 × Δ (q' + 1)) (0 + q')
        (castMod (R := R) (by omega) (ezUniv R 0 (q' + 1))) =
      ezTargetSuccRight R 0 q' (ezUniv R 0 q') := by
  have h := singularD_ezUniv_eq R 0 (q' + 1) (0 + q') (by omega)
  dsimp only [ezTarget, castMod_rfl] at h
  exact h

theorem ezUnivLevel_eq (R : Type*) [CommRing R] {p q n : ℕ} (hn : p + q = n) :
    (ezUnivLevel R n).1 p q hn = ezUniv R p q := by
  subst hn; rfl

theorem singularD_ezUniv_succ_succ (R : Type*) [CommRing R] (p' q' : ℕ) :
    singularD R (Δ (p' + 1) × Δ (q' + 1)) (p' + q' + 1)
        (castMod (R := R) (by omega) (ezUniv R (p' + 1) (q' + 1))) =
      castMod (R := R) (by omega) (ezTargetSuccLeft R p' (q' + 1) (ezUniv R p' (q' + 1))) +
      castMod (R := R) (by omega) (ezTargetSuccRight R (p' + 1) q' (ezUniv R (p' + 1) q')) := by
  have h := singularD_ezUniv_eq R (p' + 1) (q' + 1) (p' + q' + 1) (by omega)
  dsimp only [ezTarget] at h
  rw [ezUnivLevel_eq, ezUnivLevel_eq] at h
  exact h

/-- Component of the Eilenberg-Zilber map at `(p, n - p)` for `p : Fin (n + 1)`. -/
noncomputable def ezComp (R : Type*) [CommRing R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (p : Fin (n + 1)) :
    SingularChainObj R X p.1 ⊗[R] SingularChainObj R Y (n - p.1) →ₗ[R]
      SingularChainObj R (X × Y) n :=
  TensorProduct.lift
    (Finsupp.lift (SingularChainObj R Y (n - p.1) →ₗ[R] SingularChainObj R (X × Y) n)
      R C(Δ p.1, X)
      (fun σ => Finsupp.lift (SingularChainObj R (X × Y) n) R C(Δ (n - p.1), Y)
        (fun τ => singularMapFun R (σ.prodMap τ) n
          (castMod (R := R) (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2))
            (ezUniv R p.1 (n - p.1))))))

@[simp]
theorem ezComp_single_tmul_single (R : Type*) [CommRing R] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (p : Fin (n + 1))
    (σ : C(Δ p.1, X)) (τ : C(Δ (n - p.1), Y)) :
    ezComp R X Y n p (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)) =
      singularMapFun R (σ.prodMap τ) n
        (castMod (R := R) (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2))
          (ezUniv R p.1 (n - p.1))) := by
  simp [ezComp]

/-- The Eilenberg-Zilber chain map on degree `n` chains. -/
noncomputable def ezFun (R : Type*) [CommRing R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) :
    TensorObj (singularChain R X) (singularChain R Y) n →ₗ[R] SingularChainObj R (X × Y) n where
  toFun z := ∑ p : Fin (n + 1), ezComp R X Y n p (z p)
  map_add' x y := by
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (ezComp R X Y n p).map_add (x p) (y p)
  map_smul' r x := by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => (ezComp R X Y n p).map_smul r (x p)

theorem ezFun_tensorIn_single (R : Type*) [CommRing R] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ} (hpq : p + q = n)
    (σ : C(Δ p, X)) (τ : C(Δ q, Y)) :
    ezFun R X Y n (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
        (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))) =
      singularMapFun R (σ.prodMap τ) n (castMod (R := R) hpq (ezUniv R p q)) := by
  subst hpq
  dsimp [ezFun]
  let p0 : Fin (p + q + 1) := ⟨p, by omega⟩
  rw [Finset.sum_eq_single_of_mem p0 (Finset.mem_univ p0)]
  · rw [tensorIn_apply_self]
    erw [castTensor_tmul]
    have hq_eq : p + q - p0.1 = q := by simp [p0]
    have hcast_s : ∀ (q1 : ℕ) (hq1 : q = q1),
        cast (congrArg (fun k => C(Δ k, Y) →₀ R) hq1) (Finsupp.single τ (1 : R)) =
          Finsupp.single (cast (congrArg (fun k => C(Δ k, Y)) hq1) τ) (1 : R) := by
      intro q1 hq1; subst hq1; rfl
    have hcast_σ : ∀ (x : SingularChainObj R X p0.1), cast (rfl : SingularChainObj R X p0.1 = SingularChainObj R X p0.1) x = x :=
      fun _ => rfl
    erw [hcast_σ, hcast_s (p + q - p0.1) hq_eq.symm, ezComp_single_tmul_single]
    have hfin : ∀ (q1 : ℕ) (hq1 : q = q1) (hpq1 : p0.1 + q1 = p + q),
        singularMapFun R (σ.prodMap (cast (congrArg (fun k => C(Δ k, Y)) hq1) τ)) (p + q)
          (castMod (R := R) hpq1 (ezUniv R p0.1 q1)) =
        singularMapFun R (σ.prodMap τ) (p + q) (ezUniv R p q) := by
      intro q1 hq1 hpq1; subst hq1; rfl
    exact hfin (p + q - p0.1) hq_eq.symm (Nat.add_sub_cancel' (Nat.le_of_lt_succ p0.2))
  · intro j _ hne
    rw [tensorIn_apply_ne (n := p + q) (p := p) (q := q) rfl _ (fun hj => hne (Fin.ext hj))]
    exact (ezComp R X Y (p + q) j).map_zero

theorem tensorObj_singular_ext {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (L₁ L₂ : TensorObj (singularChain R X) (singularChain R Y) n →ₗ[R] M)
    (h : ∀ (p : Fin (n + 1)) (σ : C(Δ p.1, X)) (τ : C(Δ (n - p.1), Y)),
      L₁ (tensorIn (C := singularChain R X) (D := singularChain R Y)
        (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2))
        (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))) =
      L₂ (tensorIn (C := singularChain R X) (D := singularChain R Y)
        (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2))
        (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) :
    L₁ = L₂ := by
  ext z
  rw [tensorObj_eq_sum z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction z p using TensorProduct.inductionOn with
  | tmul x y =>
    have hpq := Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)
    let f₁ : SingularChainObj R X p.1 →ₗ[R] SingularChainObj R Y (n - p.1) →ₗ[R] M :=
      { toFun := fun a =>
          { toFun := fun b => L₁ (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq (a ⊗ₜ[R] b))
            map_add' := fun b₁ b₂ => by erw [TensorProduct.tmul_add, map_add, map_add]
            map_smul' := fun r b => by
              change L₁ (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
                (TensorProduct.mk R _ _ a (r • b))) = _
              erw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; rfl }
        map_add' := fun a₁ a₂ => by
          apply LinearMap.ext; intro b
          change L₁ ((tensorIn hpq) ((a₁ + a₂) ⊗ₜ[R] b)) =
            L₁ ((tensorIn hpq) (a₁ ⊗ₜ[R] b)) + L₁ ((tensorIn hpq) (a₂ ⊗ₜ[R] b))
          erw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun r a => by
          apply LinearMap.ext; intro b
          change L₁ ((tensorIn hpq) ((r • a) ⊗ₜ[R] b)) = r • L₁ ((tensorIn hpq) (a ⊗ₜ[R] b))
          erw [← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.map_smul] }
    let f₂ : SingularChainObj R X p.1 →ₗ[R] SingularChainObj R Y (n - p.1) →ₗ[R] M :=
      { toFun := fun a =>
          { toFun := fun b => L₂ (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq (a ⊗ₜ[R] b))
            map_add' := fun b₁ b₂ => by erw [TensorProduct.tmul_add, map_add, map_add]
            map_smul' := fun r b => by
              change L₂ (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
                (TensorProduct.mk R _ _ a (r • b))) = _
              erw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]; rfl }
        map_add' := fun a₁ a₂ => by
          apply LinearMap.ext; intro b
          change L₂ ((tensorIn hpq) ((a₁ + a₂) ⊗ₜ[R] b)) =
            L₂ ((tensorIn hpq) (a₁ ⊗ₜ[R] b)) + L₂ ((tensorIn hpq) (a₂ ⊗ₜ[R] b))
          erw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun r a => by
          apply LinearMap.ext; intro b
          change L₂ ((tensorIn hpq) ((r • a) ⊗ₜ[R] b)) = r • L₂ ((tensorIn hpq) (a ⊗ₜ[R] b))
          erw [← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.map_smul] }
    have hf : f₁ = f₂ := by
      apply Finsupp.lhom_ext
      intro σ r
      apply Finsupp.lhom_ext
      intro τ s
      dsimp [f₁, f₂]
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one s, ← smul_eq_mul, ← Finsupp.smul_single]
      change f₁ (r • Finsupp.single σ (1 : R)) (s • Finsupp.single τ (1 : R)) =
        f₂ (r • Finsupp.single σ (1 : R)) (s • Finsupp.single τ (1 : R))
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply]
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply]
      change s • r • L₁ ((tensorIn hpq) (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))) =
        s • r • L₂ ((tensorIn hpq) (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))
      rw [h p σ τ]
    exact LinearMap.congr_fun (LinearMap.congr_fun hf x) y
  | add a b iha ihb => simp only [map_add] at iha ihb ⊢; rw [iha, ihb]

theorem ez_comm_step (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n p q : ℕ} (hpq : p + q = n + 1) (σ : C(Δ p, X)) (τ : C(Δ q, Y)) :
    singularD R (X × Y) n (ezFun R X Y (n + 1)
        (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) =
      ezFun R X Y n (tensorD (singularChain R X) (singularChain R Y) n
        (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) := by
  rw [ezFun_tensorIn_single R hpq σ τ]
  erw [tensorD_tensorIn (C := singularChain R X) (D := singularChain R Y) hpq]
  rw [map_add]
  have h_d_comm : singularD R (X × Y) n
      (singularMapFun R (σ.prodMap τ) (n + 1) (castMod (R := R) hpq (ezUniv R p q))) =
      singularMapFun R (σ.prodMap τ) n
        (singularD R (Δ p × Δ q) n (castMod (R := R) hpq (ezUniv R p q))) := by
    have hgen : ∀ (m : ℕ) (hm : m = n + 1) (u : SingularChainObj R (Δ p × Δ q) m),
        singularD R (X × Y) n (singularMapFun R (σ.prodMap τ) (n + 1) (castMod (R := R) hm u)) =
          singularMapFun R (σ.prodMap τ) n (singularD R (Δ p × Δ q) n (castMod (R := R) hm u)) := by
      intro m hm u
      subst hm
      exact LinearMap.congr_fun ((singularMap R (σ.prodMap τ)).comm n) u
    exact hgen (p + q) hpq (ezUniv R p q)
  rw [h_d_comm]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      have hq'_eq : q' = n := by omega
      subst hq'_eq
      simp only [lt_self_iff_false, ↓reduceDIte, Nat.zero_lt_succ]
      have h_d : singularD R (Δ 0 × Δ (q' + 1)) q'
          (castMod (R := R) (by omega) (ezUniv R 0 (q' + 1))) =
          castMod (R := R) (zero_add q') (ezTargetSuccRight R 0 q' (ezUniv R 0 q')) := by
        have hgen : ∀ (k : ℕ) (hk : 0 + q' = k)
            (h1 : singularD R (Δ 0 × Δ (q' + 1)) (0 + q') (ezUniv R 0 (q' + 1)) =
              ezTargetSuccRight R 0 q' (ezUniv R 0 q')),
            singularD R (Δ 0 × Δ (q' + 1)) k (castMod (R := R) (by omega) (ezUniv R 0 (q' + 1))) =
              castMod (R := R) hk (ezTargetSuccRight R 0 q' (ezUniv R 0 q')) := by
          intro k hk h1; subst hk; exact h1
        exact hgen q' (zero_add q') (singularD_ezUniv_zero_succ R q')
      rw [h_d]
      have hcast_r : ∀ (m : ℕ) (hm : 0 + q' = m) (u : SingularChainObj R (Δ 0 × Δ q') (0 + q')),
          singularMapFun R (σ.prodMap τ) m (castMod (R := R) hm (ezTargetSuccRight R 0 q' u)) =
          ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
            singularMapFun R (σ.prodMap (τ.comp (faceMap j))) m (castMod (R := R) hm u) := by
        intro m hm u; subst hm
        simp only [castMod_rfl, ezTargetSuccRight, pow_zero, one_smul, map_sum, LinearMap.map_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [singularMapFun_comp]; rfl
      rw [hcast_r q' (zero_add q') (ezUniv R 0 q')]
      have hz0 : (ezFun R X Y q') 0 = 0 := map_zero _
      simp only [hz0, zero_add, pow_zero, one_smul]
      change _ = ezFun R X Y q' (tensorIn (C := singularChain R X) (D := singularChain R Y)
        (p := 0) (q := q') (zero_add q') (Finsupp.single σ (1 : R) ⊗ₜ[R]
          singularD R Y q' (castMod (R := R) (by omega) (Finsupp.single τ (1 : R)))))
      simp only [castMod_rfl, singularD_single]
      erw [TensorProduct.tmul_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = ezFun R X Y q' (tensorIn (C := singularChain R X) (D := singularChain R Y)
        (p := 0) (q := q') (zero_add q') (TensorProduct.mk R _ _ (Finsupp.single σ (1 : R))
          (((-1 : R) ^ j.1) • Finsupp.single (τ.comp (faceMap j)) (1 : R))))
      erw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ezFun_tensorIn_single]
  | succ p' =>
    cases q with
    | zero =>
      have hp'_eq : p' = n := by omega
      subst hp'_eq
      simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, castMod_rfl]
      have h_d : singularD R (Δ (p' + 1) × Δ 0) p' (ezUniv R (p' + 1) 0) =
          ezTargetSuccLeft R p' 0 (ezUniv R p' 0) :=
        singularD_ezUniv_succ_zero R p'
      rw [h_d]
      erw [(ezFun R X Y p').map_zero, add_zero]
      simp only [ezTargetSuccLeft, map_sum, LinearMap.map_smul]
      change _ = ezFun R X Y p' (tensorIn (C := singularChain R X) (D := singularChain R Y)
        (p := p') (q := 0) rfl (singularD R X p' (Finsupp.single σ (1 : R)) ⊗ₜ[R] Finsupp.single τ (1 : R)))
      rw [singularD_single]
      erw [TensorProduct.sum_tmul]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = ezFun R X Y p' (tensorIn (C := singularChain R X) (D := singularChain R Y)
        (p := p') (q := 0) rfl (TensorProduct.mk R _ _
          (((-1 : R) ^ i.1) • Finsupp.single (σ.comp (faceMap i)) (1 : R)) (Finsupp.single τ (1 : R))))
      rw [LinearMap.map_smul]
      erw [LinearMap.smul_apply, LinearMap.map_smul, LinearMap.map_smul, ezFun_tensorIn_single]
      simp only [castMod_rfl]
      erw [singularMapFun_comp]
      rfl
    | succ q' =>
      have hn_eq : p' + q' + 1 = n := by omega
      subst hn_eq
      simp only [Nat.zero_lt_succ, ↓reduceDIte, castMod_rfl, singularD_ezUniv_succ_succ, map_add]
      congr 1
      · have hcast_l : ∀ (m : ℕ) (hm : p' + (q' + 1) = m)
            (u : SingularChainObj R (Δ p' × Δ (q' + 1)) (p' + (q' + 1))),
            singularMapFun R (σ.prodMap τ) m
              (castMod (R := R) hm (ezTargetSuccLeft R p' (q' + 1) u)) =
            ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
              singularMapFun R ((σ.comp (faceMap i)).prodMap τ) m
                (castMod (R := R) hm u) := by
          intro m hm u; subst hm
          simp only [castMod_rfl, ezTargetSuccLeft, map_sum, LinearMap.map_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [singularMapFun_comp]; rfl
        have hcast_l_res := hcast_l (p' + q' + 1) rfl (ezUniv R p' (q' + 1))
        simp only [castMod_rfl] at hcast_l_res
        rw [hcast_l_res]
        change _ = ezFun R X Y (p' + q' + 1)
          (tensorIn (C := singularChain R X) (D := singularChain R Y) (p := p') (q := q' + 1)
            (by omega) (singularD R X p' (Finsupp.single σ (1 : R)) ⊗ₜ[R]
              Finsupp.single τ (1 : R)))
        rw [singularD_single]
        erw [TensorProduct.sum_tmul]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = ezFun R X Y (p' + q' + 1)
          (tensorIn (C := singularChain R X) (D := singularChain R Y) (p := p') (q := q' + 1)
            (by omega) (TensorProduct.mk R _ _
              (((-1 : R) ^ i.1) • Finsupp.single (σ.comp (faceMap i)) (1 : R)) (Finsupp.single τ (1 : R))))
        rw [LinearMap.map_smul]
        erw [LinearMap.smul_apply, LinearMap.map_smul, LinearMap.map_smul, ezFun_tensorIn_single]
        rfl
      · have hcast_r : ∀ (m : ℕ) (hm : (p' + 1) + q' = m)
            (u : SingularChainObj R (Δ (p' + 1) × Δ q') ((p' + 1) + q')),
            singularMapFun R (σ.prodMap τ) m
              (castMod (R := R) hm (ezTargetSuccRight R (p' + 1) q' u)) =
            ((-1 : R) ^ (p' + 1)) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
              singularMapFun R (σ.prodMap (τ.comp (faceMap j))) m
                (castMod (R := R) hm u) := by
          intro m hm u; subst hm
          simp only [castMod_rfl, ezTargetSuccRight, LinearMap.map_smul, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [singularMapFun_comp]; rfl
        rw [hcast_r (p' + q' + 1) (by omega) (ezUniv R (p' + 1) q')]
        rw [LinearMap.map_smul]
        change _ = ((-1 : R) ^ (p' + 1)) • ezFun R X Y (p' + q' + 1)
          (tensorIn (C := singularChain R X) (D := singularChain R Y) (p := p' + 1) (q := q')
            (by omega) (Finsupp.single σ (1 : R) ⊗ₜ[R]
              singularD R Y q' (Finsupp.single τ (1 : R))))
        rw [singularD_single]
        erw [TensorProduct.tmul_sum]
        rw [map_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        change _ = ezFun R X Y (p' + q' + 1)
          (tensorIn (C := singularChain R X) (D := singularChain R Y) (p := p' + 1) (q := q')
            (by omega) (TensorProduct.mk R _ _ (Finsupp.single σ (1 : R))
              (((-1 : R) ^ j.1) • Finsupp.single (τ.comp (faceMap j)) (1 : R))))
        erw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ezFun_tensorIn_single]

/-- The Eilenberg-Zilber (shuffle) chain map `EZ : C_*(X) ⊗ C_*(Y) → C_*(X × Y)`. -/
noncomputable def EZ (R : Type*) [CommRing R] (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    ChainMap (tensorChain (singularChain R X) (singularChain R Y)) (singularChain R (X × Y)) where
  f := ezFun R X Y
  comm n := by
    refine tensorObj_singular_ext
      ((singularD R (X × Y) n).comp (ezFun R X Y (n + 1)))
      ((ezFun R X Y n).comp (tensorD (singularChain R X) (singularChain R Y) n))
      fun p σ τ => ?_
    exact ez_comm_step R (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)) σ τ

theorem tensorMapFun_singular_tensorIn (R : Type*) [CommRing R] {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) {n p q : ℕ} (hpq : p + q = n)
    (x : SingularChainObj R X p) (y : SingularChainObj R Y q) :
    tensorMapFun (singularMap R f) (singularMap R g) n
      (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq (x ⊗ₜ[R] y)) =
      tensorIn (C := singularChain R X') (D := singularChain R Y') hpq
        (singularMapFun R f p x ⊗ₜ[R] singularMapFun R g q y) := by
  subst hpq
  ext j
  by_cases hj : j.1 = p
  · have hj_eq : j = ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩ := Fin.ext hj
    subst hj_eq
    change TensorProduct.map ((singularMap R f).f p) ((singularMap R g).f (p + q - p))
        ((tensorIn (C := singularChain R X) (D := singularChain R Y) rfl (x ⊗ₜ[R] y))
          ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩) =
      (tensorIn (C := singularChain R X') (D := singularChain R Y') rfl
        (singularMapFun R f p x ⊗ₜ[R] singularMapFun R g q y))
        ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
    erw [tensorIn_apply_self, tensorIn_apply_self, castTensor_tmul, castTensor_tmul,
      TensorProduct.map_tmul]
    have hq_eq : p + q - p = q := Nat.add_sub_cancel_left p q
    have hfin : ∀ (q1 : ℕ) (hq1 : q1 = q) (hx : SingularChainObj R X p = SingularChainObj R X p)
        (hy : SingularChainObj R Y q = SingularChainObj R Y q1)
        (hx' : SingularChainObj R X' p = SingularChainObj R X' p)
        (hy' : SingularChainObj R Y' q = SingularChainObj R Y' q1),
        ((singularMap R f).f p (cast hx x) ⊗ₜ[R] (singularMap R g).f q1 (cast hy y)) =
          cast hx' (singularMapFun R f p x) ⊗ₜ[R] cast hy' (singularMapFun R g q y) := by
      intro q1 hq1 hx hy hx' hy'; subst hq1; rfl
    exact hfin (p + q - p) hq_eq rfl (congrArg (SingularChainObj R Y) hq_eq.symm)
      rfl (congrArg (SingularChainObj R Y') hq_eq.symm)
  · change TensorProduct.map ((singularMap R f).f j.1) ((singularMap R g).f (p + q - j.1))
        ((tensorIn (C := singularChain R X) (D := singularChain R Y) rfl (x ⊗ₜ[R] y)) j) =
      (tensorIn (C := singularChain R X') (D := singularChain R Y') rfl
        (singularMapFun R f p x ⊗ₜ[R] singularMapFun R g q y)) j
    erw [tensorIn_apply_ne rfl _ hj, tensorIn_apply_ne rfl _ hj, map_zero]

theorem ez_natural_fun (R : Type*) [CommRing R] {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (n : ℕ) (z : TensorObj (singularChain R X) (singularChain R Y) n) :
    singularMapFun R (f.prodMap g) n (ezFun R X Y n z) =
      ezFun R X' Y' n (tensorMapFun (singularMap R f) (singularMap R g) n z) := by
  refine LinearMap.congr_fun (tensorObj_singular_ext
    ((singularMapFun R (f.prodMap g) n).comp (ezFun R X Y n))
    ((ezFun R X' Y' n).comp (tensorMapFun (singularMap R f) (singularMap R g) n))
    fun p σ τ => ?_) z
  have hpq : p.1 + (n - p.1) = n := Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)
  change singularMapFun R (f.prodMap g) n (ezFun R X Y n
      (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
        (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) =
    ezFun R X' Y' n (tensorMapFun (singularMap R f) (singularMap R g) n
      (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
        (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))))
  rw [tensorMapFun_singular_tensorIn, singularMapFun_single, singularMapFun_single,
    ezFun_tensorIn_single, ezFun_tensorIn_single, singularMapFun_comp]
  rfl

/-- Naturality of the Eilenberg-Zilber map with respect to continuous maps `f : C(X, X')`,
`g : C(Y, Y')`. -/
theorem ez_natural (R : Type*) [CommRing R] {X X' Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) :
    (singularMap R (f.prodMap g)).comp (EZ R X Y) =
      (EZ R X' Y').comp (tensorMap (singularMap R f) (singularMap R g)) := by
  apply ChainMap.ext
  intro n
  apply LinearMap.ext
  intro z
  change singularMapFun R (f.prodMap g) n (ezFun R X Y n z) =
    ezFun R X' Y' n (tensorMapFun (singularMap R f) (singularMap R g) n z)
  exact ez_natural_fun R f g n z

noncomputable def ezCompAwTarget (R : Type*) [CommRing R] (n : ℕ)
    (prev : SingularChainObj R (Δ n × Δ n) (n + 1)) :
    SingularChainObj R (Δ (n + 1) × Δ (n + 1)) (n + 1) :=
  ezFun R (Δ (n + 1)) (Δ (n + 1)) (n + 1) (awUniv R (n + 1)) -
    Finsupp.single (diagSimplex (n + 1)) (1 : R) -
    ∑ i : Fin (n + 2), ((-1 : R) ^ i.1) •
      singularMapFun R ((faceMap i).prodMap (faceMap i)) (n + 1) prev

theorem ezCompAwUniv_step (R : Type*) [CommRing R] (n : ℕ)
    (prev : SingularChainObj R (Δ n × Δ n) (n + 1))
    (hprev : match n with
      | 0 => prev = 0
      | m + 1 => ∃ prev2 : SingularChainObj R (Δ m × Δ m) (m + 1),
          singularD R (Δ (m + 1) × Δ (m + 1)) (m + 1) prev = ezCompAwTarget R m prev2) :
    ∃ w : SingularChainObj R (Δ (n + 1) × Δ (n + 1)) (n + 2),
      singularD R (Δ (n + 1) × Δ (n + 1)) (n + 1) w = ezCompAwTarget R n prev := by
  have hcyc : singularD R (Δ (n + 1) × Δ (n + 1)) n (ezCompAwTarget R n prev) = 0 := by
    simp only [ezCompAwTarget, map_sub]
    have h_aw : singularD R (Δ (n + 1) × Δ (n + 1)) n
        (ezFun R (Δ (n + 1)) (Δ (n + 1)) (n + 1) (awUniv R (n + 1))) =
        ∑ i : Fin (n + 2), ((-1 : R) ^ i.1) •
          singularMapFun R ((faceMap i).prodMap (faceMap i)) n
            (ezFun R (Δ n) (Δ n) n (awUniv R n)) := by
      have hcomm := LinearMap.congr_fun ((EZ R (Δ (n + 1)) (Δ (n + 1))).comm n) (awUniv R (n + 1))
      change singularD R (Δ (n + 1) × Δ (n + 1)) n
          (ezFun R (Δ (n + 1)) (Δ (n + 1)) (n + 1) (awUniv R (n + 1))) =
        ezFun R (Δ (n + 1)) (Δ (n + 1)) n
          (tensorD (singularChain R (Δ (n + 1))) (singularChain R (Δ (n + 1))) n (awUniv R (n + 1))) at hcomm
      rw [hcomm, tensorD_awUniv]
      simp only [awTarget, map_sum, LinearMap.map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (ez_natural_fun R (faceMap i) (faceMap i) n (awUniv R n)).symm
    have h_diag : singularD R (Δ (n + 1) × Δ (n + 1)) n
        (Finsupp.single (diagSimplex (n + 1)) (1 : R)) =
        ∑ i : Fin (n + 2), ((-1 : R) ^ i.1) •
          singularMapFun R ((faceMap i).prodMap (faceMap i)) n
            (Finsupp.single (diagSimplex n) (1 : R)) := by
      rw [singularD_single]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [singularMapFun_single, diagSimplex_comp_faceMap]
    rw [h_aw, h_diag]
    cases n with
    | zero =>
      subst hprev
      simp only [map_zero, smul_zero, Finset.sum_const_zero, sub_zero, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [awUniv_zero, ezFun_tensorIn_single, singularMapFun_single, ezUniv_zero,
        castMod_rfl, singularMapFun_single, singularMapFun_single]
      congr 2
    | succ m =>
      obtain ⟨prev2, hprev2⟩ := hprev
      have h_prev_sum : singularD R (Δ (m + 2) × Δ (m + 2)) (m + 1)
          (∑ i : Fin (m + 3), ((-1 : R) ^ i.1) •
            singularMapFun R ((faceMap i).prodMap (faceMap i)) (m + 2) prev) =
          ∑ i : Fin (m + 3), ((-1 : R) ^ i.1) •
            singularMapFun R ((faceMap i).prodMap (faceMap i)) (m + 1)
              (ezCompAwTarget R m prev2) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul]
        congr 1
        have hcomm := LinearMap.congr_fun
          ((singularMap R ((faceMap i).prodMap (faceMap i))).comm (m + 1)) prev
        change singularD R (Δ (m + 2) × Δ (m + 2)) (m + 1)
            (singularMapFun R ((faceMap i).prodMap (faceMap i)) (m + 2) prev) =
          singularMapFun R ((faceMap i).prodMap (faceMap i)) (m + 1)
            (singularD R (Δ (m + 1) × Δ (m + 1)) (m + 1) prev) at hcomm
        rw [hcomm, hprev2]
      rw [h_prev_sum]
      simp only [ezCompAwTarget, map_sub, smul_sub, Finset.sum_sub_distrib, map_sum,
        LinearMap.map_smul, Finset.smul_sum]
      have h_double : (∑ x : Fin (m + 3), ∑ i : Fin (m + 2),
          (-1 : R) ^ x.1 • (-1 : R) ^ i.1 •
            singularMapFun R ((faceMap x).prodMap (faceMap x)) (m + 1)
              (singularMapFun R ((faceMap i).prodMap (faceMap i)) (m + 1) prev2)) = 0 := by
        have h_eq : ∀ x : Fin (m + 3), ∀ i : Fin (m + 2),
            (-1 : R) ^ x.1 • (-1 : R) ^ i.1 •
              singularMapFun R ((faceMap x).prodMap (faceMap x)) (m + 1)
                (singularMapFun R ((faceMap i).prodMap (faceMap i)) (m + 1) prev2) =
            ((-1 : R) ^ (x.1 + i.1)) •
              singularMapFun R (((faceMap x).comp (faceMap i)).prodMap
                ((faceMap x).comp (faceMap i))) (m + 1) prev2 := by
          intro x i
          rw [smul_smul, ← pow_add, singularMapFun_comp]
          rfl
        simp_rw [h_eq]
        exact sum_faceMap_comp_faceMap_eq_zero (fun f =>
          singularMapFun R (f.prodMap f) (m + 1) prev2)
      rw [h_double, sub_zero, sub_self]
  exact exists_preimage_succ_of_equiv (prod_simplex_homotopyEquiv R (n + 1) (n + 1))
    (ezCompAwTarget R n prev) hcyc

noncomputable def ezCompAwUnivPair (R : Type*) [CommRing R] :
    ∀ n : ℕ, { u : SingularChainObj R (Δ n × Δ n) (n + 1) //
      match n with
      | 0 => u = 0
      | m + 1 => ∃ prev, singularD R (Δ (m + 1) × Δ (m + 1)) (m + 1) u = ezCompAwTarget R m prev }
  | 0 => ⟨0, rfl⟩
  | n + 1 =>
    let ih := ezCompAwUnivPair R n
    ⟨Classical.choose (ezCompAwUniv_step R n ih.1 ih.2),
      ⟨ih.1, Classical.choose_spec (ezCompAwUniv_step R n ih.1 ih.2)⟩⟩

noncomputable def ezCompAwUniv (R : Type*) [CommRing R] (n : ℕ) :
    SingularChainObj R (Δ n × Δ n) (n + 1) :=
  (ezCompAwUnivPair R n).1

theorem ezCompAwUniv_zero (R : Type*) [CommRing R] : ezCompAwUniv R 0 = 0 :=
  (ezCompAwUnivPair R 0).2

theorem singularD_ezCompAwUniv (R : Type*) [CommRing R] (n : ℕ) :
    singularD R (Δ (n + 1) × Δ (n + 1)) (n + 1) (ezCompAwUniv R (n + 1)) =
      ezCompAwTarget R n (ezCompAwUniv R n) :=
  Classical.choose_spec (ezCompAwUniv_step R n (ezCompAwUnivPair R n).1 (ezCompAwUnivPair R n).2)

/-- Chain homotopy operator `s_n : C_n(X × Y) → C_{n+1}(X × Y)` for `EZ ∘ AW ≃ id`. -/
noncomputable def ezCompAwFun (R : Type*) [CommRing R] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    SingularChainObj R (X × Y) n →ₗ[R] SingularChainObj R (X × Y) (n + 1) :=
  Finsupp.lift (SingularChainObj R (X × Y) (n + 1)) R C(Δ n, X × Y)
    (fun σ => singularMapFun R ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ))
      (n + 1) (ezCompAwUniv R n))

@[simp]
theorem ezCompAwFun_single (R : Type*) [CommRing R] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (σ : C(Δ n, X × Y)) (r : R) :
    ezCompAwFun R X Y n (Finsupp.single σ r) =
      r • singularMapFun R ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ))
        (n + 1) (ezCompAwUniv R n) := by
  simp [ezCompAwFun]

/-- `EZ ∘ AW` is chain homotopic to `id` on `singularChain R (X × Y)`. -/
noncomputable def ez_comp_aw (R : Type*) [CommRing R] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    ChainHomotopy ((EZ R X Y).comp (AW R X Y)) (ChainMap.id (singularChain R (X × Y))) where
  s := ezCompAwFun R X Y
  homotopy_zero := by
    refine Finsupp.lhom_ext fun σ r => ?_
    change ezFun R X Y 0 (awFun R X Y 0 (Finsupp.single σ r)) - Finsupp.single σ r =
      singularD R (X × Y) 0 (ezCompAwFun R X Y 0 (Finsupp.single σ r))
    rw [awFun_single, LinearMap.map_smul, awUniv_zero, tensorMapFun_singular_tensorIn,
      singularMapFun_single, singularMapFun_single, ezFun_tensorIn_single,
      ezUniv_zero, castMod_rfl, singularMapFun_single, ezCompAwFun_single,
      ezCompAwUniv_zero, map_zero, smul_zero, map_zero]
    have h_eq : (((ContinuousMap.fst.comp σ).comp (ContinuousMap.id (Δ 0))).prodMap
        ((ContinuousMap.snd.comp σ).comp (ContinuousMap.id (Δ 0)))).comp (diagSimplex 0) = σ := by
      ext x <;> rfl
    rw [h_eq, Finsupp.smul_single, smul_eq_mul, mul_one, sub_self]
  homotopy_succ n := by
    refine Finsupp.lhom_ext fun σ r => ?_
    change ezFun R X Y (n + 1) (awFun R X Y (n + 1) (Finsupp.single σ r)) -
        Finsupp.single σ r =
      singularD R (X × Y) (n + 1) (ezCompAwFun R X Y (n + 1) (Finsupp.single σ r)) +
        ezCompAwFun R X Y n (singularD R (X × Y) n (Finsupp.single σ r))
    have h_r_σ : Finsupp.single σ r = r • Finsupp.single σ (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [awFun_single, LinearMap.map_smul, ← ez_natural_fun, ezCompAwFun_single,
      LinearMap.map_smul]
    have hcomm := LinearMap.congr_fun ((singularMap R
      ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ))).comm (n + 1))
      (ezCompAwUniv R (n + 1))
    change singularD R (X × Y) (n + 1) (singularMapFun R
          ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ)) (n + 2)
          (ezCompAwUniv R (n + 1))) =
        singularMapFun R ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ)) (n + 1)
          (singularD R (Δ (n + 1) × Δ (n + 1)) (n + 1) (ezCompAwUniv R (n + 1))) at hcomm
    rw [hcomm, singularD_ezCompAwUniv]
    simp only [ezCompAwTarget, map_sub]
    have h_diag : singularMapFun R
        ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ)) (n + 1)
        (Finsupp.single (diagSimplex (n + 1)) (1 : R)) = Finsupp.single σ (1 : R) := by
      rw [singularMapFun_single]
      congr 1
    have h_d_σ : ezCompAwFun R X Y n (singularD R (X × Y) n (Finsupp.single σ r)) =
        r • ∑ i : Fin (n + 2), ((-1 : R) ^ i.1) •
          singularMapFun R ((ContinuousMap.fst.comp σ).prodMap (ContinuousMap.snd.comp σ)) (n + 1)
            (singularMapFun R ((faceMap i).prodMap (faceMap i)) (n + 1) (ezCompAwUniv R n)) := by
      rw [h_r_σ]
      erw [LinearMap.map_smul]
      rw [LinearMap.map_smul]
      congr 1
      rw [singularD_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul, ezCompAwFun_single, one_smul, singularMapFun_comp]
      congr 2
    rw [h_diag, h_d_σ, map_sum, h_r_σ]
    simp_rw [LinearMap.map_smul, smul_sub]
    abel

noncomputable def awCompEzTargetLeft (R : Type*) [CommRing R] (n : ℕ)
    (prev : ∀ p q : ℕ, p + q = n →
      TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1))
    (p q : ℕ) (hpq : p + q = n + 1) :
    TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1) :=
  match p with
  | 0 => 0
  | p' + 1 =>
    ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
      tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q))) (n + 1)
        (castMod (R := R) (by omega) (prev p' q (by omega)))

noncomputable def awCompEzTargetRight (R : Type*) [CommRing R] (n : ℕ)
    (prev : ∀ p q : ℕ, p + q = n →
      TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1))
    (p q : ℕ) (hpq : p + q = n + 1) :
    TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1) :=
  match q with
  | 0 => 0
  | q' + 1 =>
    ((-1 : R) ^ p) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
      tensorMapFun (singularMap R (ContinuousMap.id (Δ p))) (singularMap R (faceMap j)) (n + 1)
        (castMod (R := R) (by omega) (prev p q' (by omega)))

noncomputable def awCompEzTarget (R : Type*) [CommRing R] (n : ℕ)
    (prev : ∀ p q : ℕ, p + q = n →
      TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1))
    (p q : ℕ) (hpq : p + q = n + 1) :
    TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1) :=
  awFun R (Δ p) (Δ q) (n + 1) (castMod (R := R) hpq (ezUniv R p q)) -
    tensorIn (C := singularChain R (Δ p)) (D := singularChain R (Δ q)) hpq
      (Finsupp.single (ContinuousMap.id (Δ p)) (1 : R) ⊗ₜ[R]
        Finsupp.single (ContinuousMap.id (Δ q)) (1 : R)) -
    awCompEzTargetLeft R n prev p q hpq -
    awCompEzTargetRight R n prev p q hpq

theorem awCompEzUniv_step (R : Type*) [CommRing R] (n : ℕ)
    (prev : ∀ p q : ℕ, p + q = n →
      TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1))
    (hprev : match n with
      | 0 => ∀ p q (hpq : p + q = 0), prev p q hpq = 0
      | m + 1 => ∃ prev2 : ∀ p q : ℕ, p + q = m →
          TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1),
          ∀ p q (hpq : p + q = m + 1),
            tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (m + 1)
              (castMod (R := R) (by omega) (prev p q hpq)) =
              awCompEzTarget R m prev2 p q hpq)
    (p q : ℕ) (hpq : p + q = n + 1) :
    ∃ w : TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1),
      tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1)
        (castMod (R := R) (by omega) w) = awCompEzTarget R n prev p q hpq := by
  have hcast : ∀ w' : TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 2),
      tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1) w' =
        awCompEzTarget R n prev p q hpq →
      ∃ w : TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1),
        tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1)
          (castMod (R := R) (by omega) w) = awCompEzTarget R n prev p q hpq := by
    intro w' hw'
    have h1 : n + 2 = p + q + 1 := by omega
    have h2 : p + q + 1 = n + 2 := by omega
    refine ⟨castMod (R := R) h1 w', ?_⟩
    have hgen : ∀ (k : ℕ) (hk : n + 2 = k) (hk' : k = n + 2),
        castMod (R := R) hk' (castMod (R := R) hk w') = w' := by
      intro k hk hk'; subst hk; rfl
    rw [hgen (p + q + 1) h1 h2]
    exact hw'
  suffices hcyc : tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) n
      (awCompEzTarget R n prev p q hpq) = 0 by
    obtain ⟨w', hw'⟩ := exists_preimage_succ_of_equiv (tensor_simplex_homotopyEquiv R p q)
      (awCompEzTarget R n prev p q hpq) hcyc
    exact hcast w' hw'
  have h_ez_d : tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) n
      (awFun R (Δ p) (Δ q) (n + 1) (castMod (R := R) hpq (ezUniv R p q))) =
      awFun R (Δ p) (Δ q) n (ezTarget R n (ezUnivLevel R n).1 p q hpq) := by
    have hcomm := LinearMap.congr_fun ((AW R (Δ p) (Δ q)).comm n)
      (castMod (R := R) hpq (ezUniv R p q))
    change tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) n
        (awFun R (Δ p) (Δ q) (n + 1) (castMod (R := R) hpq (ezUniv R p q))) =
      awFun R (Δ p) (Δ q) n (singularD R (Δ p × Δ q) n
        (castMod (R := R) hpq (ezUniv R p q))) at hcomm
    rw [hcomm, singularD_ezUniv_eq]
  have h_ez_left : ∀ (p' q₀ : ℕ) (hpq₀ : p' + 1 + q₀ = n + 1)
      (u : SingularChainObj R (Δ p' × Δ q₀) (p' + q₀)),
      awFun R (Δ (p' + 1)) (Δ q₀) n
        (castMod (R := R) (by omega : p' + q₀ = n) (ezTargetSuccLeft R p' q₀ u)) =
      ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
        tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀))) n
          (awFun R (Δ p') (Δ q₀) n (castMod (R := R) (by omega) u)) := by
    intro p' q₀ hpq₀ u
    have h_l_eq : ∀ (m : ℕ) (hm : p' + q₀ = m),
        awFun R (Δ (p' + 1)) (Δ q₀) m (castMod (R := R) hm (ezTargetSuccLeft R p' q₀ u)) =
        ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
          tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀))) m
            (awFun R (Δ p') (Δ q₀) m (castMod (R := R) hm u)) := by
      intro m hm; subst hm
      simp only [castMod_rfl, ezTargetSuccLeft, map_sum, LinearMap.map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (aw_natural_fun R (faceMap i) (ContinuousMap.id (Δ q₀)) (p' + q₀) u).symm
    exact h_l_eq n (by omega)
  have h_ez_right : ∀ (p₀ q' : ℕ) (hpq₀ : p₀ + (q' + 1) = n + 1)
      (u : SingularChainObj R (Δ p₀ × Δ q') (p₀ + q')),
      awFun R (Δ p₀) (Δ (q' + 1)) n
        (castMod (R := R) (by omega : p₀ + q' = n) (ezTargetSuccRight R p₀ q' u)) =
      ((-1 : R) ^ p₀) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
        tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j)) n
          (awFun R (Δ p₀) (Δ q') n (castMod (R := R) (by omega) u)) := by
    intro p₀ q' hpq₀ u
    have h_r_eq : ∀ (m : ℕ) (hm : p₀ + q' = m),
        awFun R (Δ p₀) (Δ (q' + 1)) m (castMod (R := R) hm (ezTargetSuccRight R p₀ q' u)) =
        ((-1 : R) ^ p₀) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
          tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j)) m
            (awFun R (Δ p₀) (Δ q') m (castMod (R := R) hm u)) := by
      intro m hm; subst hm
      simp only [castMod_rfl, ezTargetSuccRight, LinearMap.map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact (aw_natural_fun R (ContinuousMap.id (Δ p₀)) (faceMap j) (p₀ + q') u).symm
    exact h_r_eq n (by omega)
  have h_in_d : ∀ (p₀ q₀ n₀ : ℕ) (hpq₀ : p₀ + q₀ = n₀ + 1),
      tensorD (singularChain R (Δ p₀)) (singularChain R (Δ q₀)) n₀
        (tensorIn (C := singularChain R (Δ p₀)) (D := singularChain R (Δ q₀)) hpq₀
          (Finsupp.single (ContinuousMap.id (Δ p₀)) (1 : R) ⊗ₜ[R]
            Finsupp.single (ContinuousMap.id (Δ q₀)) (1 : R))) =
      (match hp : p₀ with
      | 0 => 0
      | p' + 1 =>
        ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
          tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀))) n₀
            (tensorIn (C := singularChain R (Δ p')) (D := singularChain R (Δ q₀)) (by omega)
              (Finsupp.single (ContinuousMap.id (Δ p')) (1 : R) ⊗ₜ[R]
                Finsupp.single (ContinuousMap.id (Δ q₀)) (1 : R)))) +
      (match hq : q₀ with
      | 0 => 0
      | q' + 1 =>
        ((-1 : R) ^ p₀) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
          tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j)) n₀
            (tensorIn (C := singularChain R (Δ p₀)) (D := singularChain R (Δ q')) (by omega)
              (Finsupp.single (ContinuousMap.id (Δ p₀)) (1 : R) ⊗ₜ[R]
                Finsupp.single (ContinuousMap.id (Δ q')) (1 : R)))) := by
    intro p₀ q₀ n₀ hpq₀
    erw [tensorD_tensorIn (C := singularChain R (Δ p₀)) (D := singularChain R (Δ q₀)) hpq₀]
    congr 1
    · cases p₀ with
      | zero => simp
      | succ p' =>
        have h_n_eq : n₀ = p' + q₀ := by omega
        subst h_n_eq
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        erw [castMod_rfl, singularD_single]
        erw [TensorProduct.sum_tmul]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change tensorIn (C := singularChain R (Δ (p' + 1))) (D := singularChain R (Δ q₀))
            (by omega) (TensorProduct.mk R _ _
              (((-1 : R) ^ i.1) • Finsupp.single ((ContinuousMap.id (Δ (p' + 1))).comp (faceMap i)) (1 : R))
              (Finsupp.single (ContinuousMap.id (Δ q₀)) (1 : R))) = _
        rw [LinearMap.map_smul]
        erw [LinearMap.smul_apply, LinearMap.map_smul, tensorMapFun_singular_tensorIn,
          singularMapFun_single, singularMapFun_single]
        rfl
    · cases q₀ with
      | zero => simp
      | succ q' =>
        have h_n_eq : n₀ = p₀ + q' := by omega
        subst h_n_eq
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        erw [castMod_rfl, singularD_single, TensorProduct.tmul_sum]
        rw [map_sum]
        refine congrArg (((-1 : R) ^ p₀) • ·) (Finset.sum_congr rfl fun j _ => ?_)
        change tensorIn (C := singularChain R (Δ p₀)) (D := singularChain R (Δ (q' + 1)))
            (by omega) (TensorProduct.mk R _ _ (Finsupp.single (ContinuousMap.id (Δ p₀)) (1 : R))
              (((-1 : R) ^ j.1) • Finsupp.single ((ContinuousMap.id (Δ (q' + 1))).comp (faceMap j)) (1 : R))) = _
        erw [LinearMap.map_smul, LinearMap.map_smul, tensorMapFun_singular_tensorIn,
          singularMapFun_single, singularMapFun_single]
        rfl
  simp only [awCompEzTarget, map_sub]
  rw [h_ez_d, h_in_d p q n hpq]
  cases n with
  | zero =>
    have hprev0 := hprev
    have h_l_zero : awCompEzTargetLeft R 0 prev p q hpq = 0 := by
      unfold awCompEzTargetLeft
      cases p with
      | zero => rfl
      | succ p' => simp [hprev0]
    have h_r_zero : awCompEzTargetRight R 0 prev p q hpq = 0 := by
      unfold awCompEzTargetRight
      cases q with
      | zero => rfl
      | succ q' => simp [hprev0]
    rw [h_l_zero, h_r_zero, map_zero, sub_zero, sub_zero]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        have hq' : q' = 0 := by omega
        subst hq'
        simp only [ezTarget, zero_add, sub_eq_zero, ezUnivLevel_eq]
        rw [h_ez_right 0 0 rfl]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
        rw [castMod_rfl, ezUniv_zero, awFun_single, one_smul, awUniv_zero,
          tensorMapFun_singular_tensorIn, singularMapFun_single, singularMapFun_single]
        rfl
    | succ p' =>
      cases q with
      | zero =>
        have hp' : p' = 0 := by omega
        subst hp'
        simp only [ezTarget, add_zero, sub_eq_zero, ezUnivLevel_eq]
        rw [h_ez_left 0 0 rfl]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        rw [castMod_rfl, ezUniv_zero, awFun_single, one_smul, awUniv_zero,
          tensorMapFun_singular_tensorIn, singularMapFun_single, singularMapFun_single]
        rfl
      | succ q' => omega
  | succ m =>
    obtain ⟨prev2, hprev2⟩ := hprev
    have h_d_left : ∀ (p' q₀ : ℕ) (hpq₀ : p' + 1 + q₀ = m + 2),
        tensorD (singularChain R (Δ (p' + 1))) (singularChain R (Δ q₀)) (m + 1)
          (∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
            tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀)))
              (m + 2) (castMod (R := R) (by omega) (prev p' q₀ (by omega)))) =
        ∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
          tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀)))
            (m + 1) (awCompEzTarget R m prev2 p' q₀ (by omega)) := by
      intro p' q₀ hpq₀
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul]
      congr 1
      have hcomm := LinearMap.congr_fun
        ((tensorMap (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀)))).comm (m + 1))
        (castMod (R := R) (by omega) (prev p' q₀ (by omega)))
      change tensorD (singularChain R (Δ (p' + 1))) (singularChain R (Δ q₀)) (m + 1)
          (tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀)))
            (m + 2) (castMod (R := R) (by omega) (prev p' q₀ (by omega)))) =
        tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀))) (m + 1)
          (tensorD (singularChain R (Δ p')) (singularChain R (Δ q₀)) (m + 1)
            (castMod (R := R) (by omega) (prev p' q₀ (by omega)))) at hcomm
      rw [hcomm, hprev2 p' q₀ (by omega)]
    have h_d_right : ∀ (p₀ q' : ℕ) (hpq₀ : p₀ + (q' + 1) = m + 2),
        tensorD (singularChain R (Δ p₀)) (singularChain R (Δ (q' + 1))) (m + 1)
          (((-1 : R) ^ p₀) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
            tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j))
              (m + 2) (castMod (R := R) (by omega) (prev p₀ q' (by omega)))) =
        ((-1 : R) ^ p₀) • ∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
          tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j))
            (m + 1) (awCompEzTarget R m prev2 p₀ q' (by omega)) := by
      intro p₀ q' hpq₀
      rw [LinearMap.map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul]
      congr 1
      have hcomm := LinearMap.congr_fun
        ((tensorMap (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j))).comm (m + 1))
        (castMod (R := R) (by omega) (prev p₀ q' (by omega)))
      change tensorD (singularChain R (Δ p₀)) (singularChain R (Δ (q' + 1))) (m + 1)
          (tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j))
            (m + 2) (castMod (R := R) (by omega) (prev p₀ q' (by omega)))) =
        tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j)) (m + 1)
          (tensorD (singularChain R (Δ p₀)) (singularChain R (Δ q')) (m + 1)
            (castMod (R := R) (by omega) (prev p₀ q' (by omega)))) at hcomm
      rw [hcomm, hprev2 p₀ q' (by omega)]
    have h_l_cancel : ∀ (p'' q₀ : ℕ) (hpq₀ : p'' + 1 + q₀ = m + 1),
        (∑ i : Fin (p'' + 3), ((-1 : R) ^ i.1) •
          tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀))) (m + 1)
            (awCompEzTargetLeft R m prev2 (p'' + 1) q₀ hpq₀)) = 0 := by
      intro p'' q₀ hpq₀
      simp only [awCompEzTargetLeft, map_sum, LinearMap.map_smul, Finset.smul_sum]
      have h_eq : ∀ i : Fin (p'' + 3), ∀ j : Fin (p'' + 2),
          (-1 : R) ^ i.1 • (-1 : R) ^ j.1 •
            tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q₀))) (m + 1)
              (tensorMapFun (singularMap R (faceMap j)) (singularMap R (ContinuousMap.id (Δ q₀))) (m + 1)
                (castMod (R := R) (by omega) (prev2 p'' q₀ (by omega)))) =
          ((-1 : R) ^ (i.1 + j.1)) •
            tensorMapFun (singularMap R ((faceMap i).comp (faceMap j)))
              (singularMap R (ContinuousMap.id (Δ q₀))) (m + 1)
              (castMod (R := R) (by omega) (prev2 p'' q₀ (by omega))) := by
        intro i j
        rw [smul_smul, ← pow_add, tensorMapFun_comp, ← singularMap_comp, ← singularMap_comp]
        rfl
      simp_rw [h_eq]
      exact sum_faceMap_comp_faceMap_eq_zero (fun f =>
        tensorMapFun (singularMap R f) (singularMap R (ContinuousMap.id (Δ q₀))) (m + 1)
          (castMod (R := R) (by omega) (prev2 p'' q₀ (by omega))))
    have h_r_cancel : ∀ (p₀ q'' : ℕ) (hpq₀ : p₀ + (q'' + 1) = m + 1),
        (∑ j : Fin (q'' + 3), ((-1 : R) ^ j.1) •
          tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap j)) (m + 1)
            (awCompEzTargetRight R m prev2 p₀ (q'' + 1) hpq₀)) = 0 := by
      intro p₀ q'' hpq₀
      simp only [awCompEzTargetRight, LinearMap.map_smul, map_sum]
      have h_swap : (∑ x : Fin (q'' + 3), (-1 : R) ^ x.1 • (-1 : R) ^ p₀ •
          ∑ x_1 : Fin (q'' + 2), (-1 : R) ^ x_1.1 •
            tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap x)) (m + 1)
              (tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R (faceMap x_1)) (m + 1)
                (castMod (R := R) (by omega) (prev2 p₀ q'' (by omega))))) =
          (-1 : R) ^ p₀ • (∑ x : Fin (q'' + 3), ∑ x_1 : Fin (q'' + 2),
            ((-1 : R) ^ (x.1 + x_1.1)) •
              tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀)))
                (singularMap R ((faceMap x).comp (faceMap x_1))) (m + 1)
                (castMod (R := R) (by omega) (prev2 p₀ q'' (by omega)))) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        rw [smul_smul, ← pow_add, tensorMapFun_comp, ← singularMap_comp, ← singularMap_comp]
        rfl
      rw [h_swap, sum_faceMap_comp_faceMap_eq_zero (fun g =>
        tensorMapFun (singularMap R (ContinuousMap.id (Δ p₀))) (singularMap R g) (m + 1)
          (castMod (R := R) (by omega) (prev2 p₀ q'' (by omega)))), smul_zero]
    have h_cross : ∀ (p' q' : ℕ) (hpq' : p' + 1 + (q' + 1) = m + 2),
        (∑ i : Fin (p' + 2), ((-1 : R) ^ i.1) •
          tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ (q' + 1)))) (m + 1)
            (awCompEzTargetRight R m prev2 p' (q' + 1) (by omega))) +
        ((-1 : R) ^ (p' + 1)) • (∑ j : Fin (q' + 2), ((-1 : R) ^ j.1) •
          tensorMapFun (singularMap R (ContinuousMap.id (Δ (p' + 1)))) (singularMap R (faceMap j)) (m + 1)
            (awCompEzTargetLeft R m prev2 (p' + 1) q' (by omega))) = 0 := by
      intro p' q' hpq'
      simp only [awCompEzTargetRight, awCompEzTargetLeft, LinearMap.map_smul, map_sum]
      have h1 : (∑ x : Fin (p' + 2), (-1 : R) ^ x.1 • (-1 : R) ^ p' •
          ∑ j : Fin (q' + 2), (-1 : R) ^ j.1 •
            tensorMapFun (singularMap R (faceMap x)) (singularMap R (ContinuousMap.id (Δ (q' + 1)))) (m + 1)
              (tensorMapFun (singularMap R (ContinuousMap.id (Δ p'))) (singularMap R (faceMap j)) (m + 1)
                (castMod (R := R) (by omega) (prev2 p' q' (by omega))))) =
          (-1 : R) ^ p' • ∑ x : Fin (p' + 2), ∑ j : Fin (q' + 2),
            ((-1 : R) ^ x.1 * (-1 : R) ^ j.1) •
              tensorMapFun (singularMap R (faceMap x)) (singularMap R (faceMap j)) (m + 1)
                (castMod (R := R) (by omega) (prev2 p' q' (by omega))) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, tensorMapFun_comp, ← singularMap_comp, ← singularMap_comp]
        rfl
      have h2 : (-1 : R) ^ (p' + 1) • ∑ j : Fin (q' + 2), (-1 : R) ^ j.1 •
          ∑ i : Fin (p' + 2), (-1 : R) ^ i.1 •
            tensorMapFun (singularMap R (ContinuousMap.id (Δ (p' + 1)))) (singularMap R (faceMap j)) (m + 1)
              (tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ q'))) (m + 1)
                (castMod (R := R) (by omega) (prev2 p' q' (by omega)))) =
          (-1 : R) ^ (p' + 1) • ∑ x : Fin (p' + 2), ∑ j : Fin (q' + 2),
            ((-1 : R) ^ x.1 * (-1 : R) ^ j.1) •
              tensorMapFun (singularMap R (faceMap x)) (singularMap R (faceMap j)) (m + 1)
                (castMod (R := R) (by omega) (prev2 p' q' (by omega))) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm ((-1 : R) ^ j.1), tensorMapFun_comp, ← singularMap_comp,
          ← singularMap_comp]
        rfl
      rw [h1, h2, ← add_smul, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        simp only [ezTarget, awCompEzTargetLeft, map_zero, sub_zero, ezUnivLevel_eq]
        rw [h_ez_right 0 q' hpq]
        dsimp only [awCompEzTargetRight]
        rw [h_d_right 0 q' hpq]
        simp only [awCompEzTarget, map_sub, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
        cases q' with
        | zero =>
          have hm : m = 0 := by omega
          subst hm
          simp only [awCompEzTargetLeft, awCompEzTargetRight, map_zero, smul_zero,
            Finset.sum_const_zero, sub_zero, pow_zero, one_smul]
          abel
        | succ q'' =>
          have hr0 := h_r_cancel 0 q'' (by omega)
          have hl0 : (∑ j : Fin (q'' + 3), (-1 : R) ^ j.1 •
              tensorMapFun (singularMap R (ContinuousMap.id (Δ 0))) (singularMap R (faceMap j)) (m + 1)
                (awCompEzTargetLeft R m prev2 0 (q'' + 1) (by omega))) = 0 := by
            simp [awCompEzTargetLeft]
          simp only [← Finset.smul_sum]
          rw [hl0, hr0, smul_zero, sub_zero, sub_zero]
          abel
    | succ p' =>
      cases q with
      | zero =>
        simp only [ezTarget, awCompEzTargetRight, map_zero, sub_zero, ezUnivLevel_eq]
        rw [h_ez_left p' 0 hpq]
        dsimp only [awCompEzTargetLeft]
        rw [h_d_left p' 0 hpq]
        simp only [awCompEzTarget, map_sub, smul_sub, Finset.sum_sub_distrib]
        cases p' with
        | zero =>
          have hm : m = 0 := by omega
          subst hm
          simp only [awCompEzTargetLeft, awCompEzTargetRight, map_zero, smul_zero,
            Finset.sum_const_zero, sub_zero]
          abel
        | succ p'' =>
          have hl0 := h_l_cancel p'' 0 (by omega)
          have hr0 : (∑ i : Fin (p'' + 3), (-1 : R) ^ i.1 •
              tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ 0))) (m + 1)
                (awCompEzTargetRight R m prev2 (p'' + 1) 0 (by omega))) = 0 := by
            simp only [awCompEzTargetRight, map_zero, smul_zero, Finset.sum_const_zero]
          rw [hl0, hr0, sub_zero, sub_zero]
          abel
      | succ q' =>
        simp only [ezTarget, ezUnivLevel_eq]
        rw [map_add, h_ez_left p' (q' + 1) hpq, h_ez_right (p' + 1) q' hpq]
        dsimp only [awCompEzTargetLeft, awCompEzTargetRight]
        rw [h_d_left p' (q' + 1) hpq, h_d_right (p' + 1) q' hpq]
        simp only [awCompEzTarget, map_sub, smul_sub, Finset.sum_sub_distrib]
        have h_l_any : (∑ i : Fin (p' + 2), (-1 : R) ^ i.1 •
            tensorMapFun (singularMap R (faceMap i)) (singularMap R (ContinuousMap.id (Δ (q' + 1)))) (m + 1)
              (awCompEzTargetLeft R m prev2 p' (q' + 1) (by omega))) = 0 := by
          cases p' with
          | zero => simp [awCompEzTargetLeft]
          | succ p'' => exact h_l_cancel p'' (q' + 1) (by omega)
        have h_r_any : (∑ j : Fin (q' + 2), (-1 : R) ^ j.1 •
            tensorMapFun (singularMap R (ContinuousMap.id (Δ (p' + 1)))) (singularMap R (faceMap j)) (m + 1)
              (awCompEzTargetRight R m prev2 (p' + 1) q' (by omega))) = 0 := by
          cases q' with
          | zero => dsimp only [awCompEzTargetRight]; simp
          | succ q'' => exact h_r_cancel (p' + 1) q'' (by omega)
        have hcross_pq := h_cross p' q' hpq
        rw [h_l_any, h_r_any, smul_zero, sub_zero, sub_zero]
        abel_nf at hcross_pq ⊢
        exact hcross_pq

noncomputable def awCompEzUnivLevel (R : Type*) [CommRing R] :
    ∀ n : ℕ, { f : ∀ p q : ℕ, p + q = n →
      TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1) //
      match n with
      | 0 => ∀ p q (hpq : p + q = 0), f p q hpq = 0
      | m + 1 => ∃ prev, ∀ p q (hpq : p + q = m + 1),
          tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (m + 1)
            (castMod (R := R) (by omega) (f p q hpq)) = awCompEzTarget R m prev p q hpq }
  | 0 => ⟨fun _ _ _ => 0, fun _ _ _ => rfl⟩
  | n + 1 =>
    let ih := awCompEzUnivLevel R n
    ⟨fun p q hpq => Classical.choose (awCompEzUniv_step R n ih.1 ih.2 p q hpq),
      ⟨ih.1, fun p q hpq => Classical.choose_spec (awCompEzUniv_step R n ih.1 ih.2 p q hpq)⟩⟩

noncomputable def awCompEzUniv (R : Type*) [CommRing R] (p q : ℕ) :
    TensorObj (singularChain R (Δ p)) (singularChain R (Δ q)) (p + q + 1) :=
  (awCompEzUnivLevel R (p + q)).1 p q rfl

theorem awCompEzUniv_zero (R : Type*) [CommRing R] : awCompEzUniv R 0 0 = 0 :=
  (awCompEzUnivLevel R 0).2 0 0 rfl

theorem tensorD_awCompEzUniv (R : Type*) [CommRing R] (p q n : ℕ) (hn : p + q = n + 1) :
    tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1)
      (castMod (R := R) (by omega) (awCompEzUniv R p q)) =
      awCompEzTarget R n (awCompEzUnivLevel R n).1 p q hn := by
  have hgen : ∀ (k : ℕ) (hk : p + q = k) (hn' : k = n + 1),
      tensorD (singularChain R (Δ p)) (singularChain R (Δ q)) (n + 1)
        (castMod (R := R) (by omega) ((awCompEzUnivLevel R k).1 p q hk)) =
      awCompEzTarget R n (awCompEzUnivLevel R n).1 p q (hk.trans hn') := by
    intro k hk hn'
    subst hn'
    exact Classical.choose_spec (awCompEzUniv_step R n (awCompEzUnivLevel R n).1
      (awCompEzUnivLevel R n).2 p q hk)
  exact hgen (p + q) rfl hn

noncomputable def awCompEzComp (R : Type*) [CommRing R] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (p : Fin (n + 1)) :
    TensorProduct R ((singularChain R X).X p.1) ((singularChain R Y).X (n - p.1)) →ₗ[R]
      TensorObj (singularChain R X) (singularChain R Y) (n + 1) :=
  TensorProduct.lift
    (Finsupp.lift (SingularChainObj R Y (n - p.1) →ₗ[R]
        TensorObj (singularChain R X) (singularChain R Y) (n + 1))
      R C(Δ p.1, X)
      (fun σ => Finsupp.lift (TensorObj (singularChain R X) (singularChain R Y) (n + 1))
        R C(Δ (n - p.1), Y)
        (fun τ => tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1)
          (castMod (R := R) (by omega) (awCompEzUniv R p.1 (n - p.1))))))

@[simp]
theorem awCompEzComp_single_tmul_single (R : Type*) [CommRing R] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (p : Fin (n + 1))
    (σ : C(Δ p.1, X)) (τ : C(Δ (n - p.1), Y)) :
    awCompEzComp R X Y n p (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)) =
      tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1)
        (castMod (R := R) (by omega) (awCompEzUniv R p.1 (n - p.1))) := by
  change (TensorProduct.lift
      (Finsupp.lift (SingularChainObj R Y (n - p.1) →ₗ[R]
          TensorObj (singularChain R X) (singularChain R Y) (n + 1))
        R C(Δ p.1, X)
        (fun σ => Finsupp.lift (TensorObj (singularChain R X) (singularChain R Y) (n + 1))
          R C(Δ (n - p.1), Y)
          (fun τ => tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1)
            (castMod (R := R) (by omega) (awCompEzUniv R p.1 (n - p.1)))))))
      (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)) = _
  simp

/-- Chain homotopy operator `s_n : (C_*(X) ⊗ C_*(Y))_n → (C_*(X) ⊗ C_*(Y))_{n+1}` for `AW ∘ EZ ≃ id`. -/
noncomputable def awCompEzFun (R : Type*) [CommRing R] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    TensorObj (singularChain R X) (singularChain R Y) n →ₗ[R]
      TensorObj (singularChain R X) (singularChain R Y) (n + 1) where
  toFun z := ∑ p : Fin (n + 1), awCompEzComp R X Y n p (z p)
  map_add' x y := by
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (awCompEzComp R X Y n p).map_add (x p) (y p)
  map_smul' r x := by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => (awCompEzComp R X Y n p).map_smul r (x p)

theorem awCompEzFun_tensorIn_single (R : Type*) [CommRing R] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ} (hpq : p + q = n)
    (σ : C(Δ p, X)) (τ : C(Δ q, Y)) :
    awCompEzFun R X Y n (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
        (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))) =
      tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1)
        (castMod (R := R) (by omega) (awCompEzUniv R p q)) := by
  subst hpq
  dsimp [awCompEzFun]
  let p0 : Fin (p + q + 1) := ⟨p, by omega⟩
  rw [Finset.sum_eq_single_of_mem p0 (Finset.mem_univ p0)]
  · rw [tensorIn_apply_self]
    erw [castTensor_tmul]
    have hq_eq : p + q - p0.1 = q := by simp [p0]
    have hcast_s : ∀ (q1 : ℕ) (hq1 : q = q1),
        cast (congrArg (fun k => C(Δ k, Y) →₀ R) hq1) (Finsupp.single τ (1 : R)) =
          Finsupp.single (cast (congrArg (fun k => C(Δ k, Y)) hq1) τ) (1 : R) := by
      intro q1 hq1; subst hq1; rfl
    have hcast_σ : ∀ (x : SingularChainObj R X p0.1),
        cast (rfl : SingularChainObj R X p0.1 = SingularChainObj R X p0.1) x = x := fun _ => rfl
    erw [hcast_σ, hcast_s (p + q - p0.1) hq_eq.symm, awCompEzComp_single_tmul_single]
    have hfin : ∀ (q1 : ℕ) (hq1 : q = q1) (hpq1 : p0.1 + q1 + 1 = p + q + 1),
        tensorMapFun (singularMap R σ) (singularMap R (cast (congrArg (fun k => C(Δ k, Y)) hq1) τ))
          (p + q + 1) (castMod (R := R) hpq1 (awCompEzUniv R p0.1 q1)) =
        tensorMapFun (singularMap R σ) (singularMap R τ) (p + q + 1)
          (castMod (R := R) rfl (awCompEzUniv R p q)) := by
      intro q1 hq1 hpq1; subst hq1; rfl
    exact hfin (p + q - p0.1) hq_eq.symm (by omega)
  · intro j _ hne
    rw [tensorIn_apply_ne (n := p + q) (p := p) (q := q) rfl _ (fun hj => hne (Fin.ext hj))]
    exact (awCompEzComp R X Y (p + q) j).map_zero

/-- `AW ∘ EZ` is chain homotopic to `id` on `tensorChain (singularChain R X) (singularChain R Y)`. -/
noncomputable def aw_comp_ez (R : Type*) [CommRing R] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    ChainHomotopy ((AW R X Y).comp (EZ R X Y))
      (ChainMap.id (tensorChain (singularChain R X) (singularChain R Y))) where
  s := awCompEzFun R X Y
  homotopy_zero := by
    refine tensorObj_singular_ext
      (((AW R X Y).comp (EZ R X Y)).f 0 -
        (ChainMap.id (tensorChain (singularChain R X) (singularChain R Y))).f 0)
      ((tensorD (singularChain R X) (singularChain R Y) 0).comp (awCompEzFun R X Y 0))
      fun p σ τ => ?_
    have hp0 : p.1 = 0 := Nat.lt_one_iff.mp p.2
    have hq0 : 0 - p.1 = 0 := by omega
    have hp_fin : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hp0
    subst hp_fin
    change awFun R X Y 0 (ezFun R X Y 0 (tensorIn (C := singularChain R X) (D := singularChain R Y)
          rfl (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) -
        tensorIn (C := singularChain R X) (D := singularChain R Y) rfl
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)) =
      tensorD (singularChain R X) (singularChain R Y) 0
        (awCompEzFun R X Y 0 (tensorIn (C := singularChain R X) (D := singularChain R Y) rfl
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))))
    rw [ezFun_tensorIn_single]
    dsimp only
    rw [ezUniv_zero, castMod_rfl, singularMapFun_single,
      awFun_single, one_smul, awUniv_zero, tensorMapFun_singular_tensorIn,
      singularMapFun_single, singularMapFun_single, awCompEzFun_tensorIn_single,
      awCompEzUniv_zero, castMod_rfl, map_zero, map_zero, sub_eq_zero]
    congr 2
  homotopy_succ n := by
    refine tensorObj_singular_ext
      (((AW R X Y).comp (EZ R X Y)).f (n + 1) -
        (ChainMap.id (tensorChain (singularChain R X) (singularChain R Y))).f (n + 1))
      ((tensorD (singularChain R X) (singularChain R Y) (n + 1)).comp (awCompEzFun R X Y (n + 1)) +
        (awCompEzFun R X Y n).comp (tensorD (singularChain R X) (singularChain R Y) n))
      fun p_fin σ τ => ?_
    have hpq : p_fin.1 + (n + 1 - p_fin.1) = n + 1 :=
      Nat.add_sub_cancel' (Nat.le_of_lt_succ p_fin.2)
    change awFun R X Y (n + 1) (ezFun R X Y (n + 1)
          (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
            (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) -
        tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)) =
      tensorD (singularChain R X) (singularChain R Y) (n + 1)
        (awCompEzFun R X Y (n + 1) (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)))) +
      awCompEzFun R X Y n (tensorD (singularChain R X) (singularChain R Y) n
        (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R))))
    rw [ezFun_tensorIn_single, ← aw_natural_fun, awCompEzFun_tensorIn_single]
    have hcomm := LinearMap.congr_fun
      ((tensorMap (singularMap R σ) (singularMap R τ)).comm (n + 1))
      (castMod (R := R) (by omega : p_fin.1 + (n + 1 - p_fin.1) + 1 = n + 1 + 1)
        (awCompEzUniv R p_fin.1 (n + 1 - p_fin.1)))
    change tensorD (singularChain R X) (singularChain R Y) (n + 1)
        (tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1 + 1)
          (castMod (R := R) (by omega : p_fin.1 + (n + 1 - p_fin.1) + 1 = n + 1 + 1)
            (awCompEzUniv R p_fin.1 (n + 1 - p_fin.1)))) =
      tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1)
        (tensorD (singularChain R (Δ p_fin.1)) (singularChain R (Δ (n + 1 - p_fin.1))) (n + 1)
          (castMod (R := R) (by omega : p_fin.1 + (n + 1 - p_fin.1) + 1 = n + 1 + 1)
            (awCompEzUniv R p_fin.1 (n + 1 - p_fin.1)))) at hcomm
    rw [hcomm, tensorD_awCompEzUniv R p_fin.1 (n + 1 - p_fin.1) n hpq]
    simp only [awCompEzTarget, map_sub]
    have h_in_nat : tensorMapFun (singularMap R σ) (singularMap R τ) (n + 1)
        (tensorIn (C := singularChain R (Δ p_fin.1)) (D := singularChain R (Δ (n + 1 - p_fin.1))) hpq
          (Finsupp.single (ContinuousMap.id (Δ p_fin.1)) (1 : R) ⊗ₜ[R]
            Finsupp.single (ContinuousMap.id (Δ (n + 1 - p_fin.1))) (1 : R))) =
        tensorIn (C := singularChain R X) (D := singularChain R Y) hpq
          (Finsupp.single σ (1 : R) ⊗ₜ[R] Finsupp.single τ (1 : R)) := by
      rw [tensorMapFun_singular_tensorIn, singularMapFun_single, singularMapFun_single]
      rfl
    have h_d_tensor_gen : ∀ (p₀ q₀ : ℕ) (hpq₀ : p₀ + q₀ = n + 1)
        (σ₀ : C(Δ p₀, X)) (τ₀ : C(Δ q₀, Y)),
        awCompEzFun R X Y n
          (tensorD (singularChain R X) (singularChain R Y) n
            (tensorIn (C := singularChain R X) (D := singularChain R Y) hpq₀
              (Finsupp.single σ₀ (1 : R) ⊗ₜ[R] Finsupp.single τ₀ (1 : R)))) =
          tensorMapFun (singularMap R σ₀) (singularMap R τ₀) (n + 1)
            (awCompEzTargetLeft R n (awCompEzUnivLevel R n).1 p₀ q₀ hpq₀) +
          tensorMapFun (singularMap R σ₀) (singularMap R τ₀) (n + 1)
            (awCompEzTargetRight R n (awCompEzUnivLevel R n).1 p₀ q₀ hpq₀) := by
      intro p₀ q₀ hpq₀ σ₀ τ₀
      erw [tensorD_tensorIn (C := singularChain R X) (D := singularChain R Y) hpq₀]
      rw [map_add]
      congr 1
      · cases p₀ with
        | zero => simp [awCompEzTargetLeft]
        | succ p' =>
          simp only [awCompEzTargetLeft, Nat.zero_lt_succ, ↓reduceDIte]
          erw [castMod_rfl, singularD_single]
          erw [TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change awCompEzFun R X Y n (tensorIn (C := singularChain R X) (D := singularChain R Y)
              (by omega : p' + q₀ = n)
              (((((-1 : R) ^ i.1) • Finsupp.single (σ₀.comp (faceMap i)) (1 : R)) : (singularChain R X).X p') ⊗ₜ[R]
                (Finsupp.single τ₀ (1 : R) : (singularChain R Y).X q₀))) = _
          erw [← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.map_smul,
            LinearMap.map_smul, awCompEzFun_tensorIn_single]
          congr 1
          have h_lvl : ∀ (m : ℕ) (hm : p' + q₀ = m),
              (awCompEzUnivLevel R m).1 p' q₀ hm = awCompEzUniv R p' q₀ := by
            rintro _ rfl; rfl
          rw [tensorMapFun_comp, ← singularMap_comp, ← singularMap_comp,
            ContinuousMap.comp_id, h_lvl n (by omega)]
      · cases q₀ with
        | zero => simp [awCompEzTargetRight]
        | succ q' =>
          simp only [awCompEzTargetRight, Nat.zero_lt_succ, ↓reduceDIte]
          erw [castMod_rfl, singularD_single, TensorProduct.tmul_sum]
          rw [map_sum]
          erw [LinearMap.map_smul, LinearMap.map_smul, map_sum, map_sum]
          refine congrArg (((-1 : R) ^ p₀) • ·) (Finset.sum_congr rfl fun j _ => ?_)
          change awCompEzFun R X Y n (tensorIn (C := singularChain R X) (D := singularChain R Y)
              (by omega : p₀ + q' = n)
              ((Finsupp.single σ₀ (1 : R) : (singularChain R X).X p₀) ⊗ₜ[R]
                (((((-1 : R) ^ j.1) • Finsupp.single (τ₀.comp (faceMap j)) (1 : R)) : (singularChain R Y).X q')))) = _
          erw [TensorProduct.tmul_smul, LinearMap.map_smul, LinearMap.map_smul,
            LinearMap.map_smul, awCompEzFun_tensorIn_single]
          congr 1
          have h_lvl : ∀ (m : ℕ) (hm : p₀ + q' = m),
              (awCompEzUnivLevel R m).1 p₀ q' hm = awCompEzUniv R p₀ q' := by
            rintro _ rfl; rfl
          rw [tensorMapFun_comp, ← singularMap_comp, ← singularMap_comp,
            ContinuousMap.comp_id, h_lvl n (by omega)]
    rw [h_in_nat, h_d_tensor_gen p_fin.1 (n + 1 - p_fin.1) hpq σ τ]
    abel

/-- **Eilenberg-Zilber theorem**: For any topological spaces `X` and `Y` and commutative ring `R`,
the singular chain complex `singularChain R (X × Y)` is chain homotopy equivalent to the tensor
product chain complex `tensorChain (singularChain R X) (singularChain R Y)`, via the natural
Alexander-Whitney map `AW R X Y` and Eilenberg-Zilber shuffle map `EZ R X Y`. -/
noncomputable def eilenberg_zilber (R : Type*) [CommRing R] (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    ChainHomotopyEquiv (singularChain R (X × Y))
      (tensorChain (singularChain R X) (singularChain R Y)) where
  toFun := AW R X Y
  invFun := EZ R X Y
  left_inv := ez_comp_aw R X Y
  right_inv := aw_comp_ez R X Y

end EilenbergZilberTheorem

end EilenbergZilber
