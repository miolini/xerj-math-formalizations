module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.FinCases

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Abel

/-!
# Vietoris-Begle Mapping Theorem (Algebraic / Bicomplex Form)

This file formalizes the homological-algebra core of the Vietoris-Begle mapping theorem for
first-quadrant cochain bicomplexes over a ring `R`.

## Main results

* `VietorisBegle.CochainBicomplex.edgeCohomologyEquiv`: For a first-quadrant cochain bicomplex `C`
  whose positive vertical columns are exact (`H^q_v(C^{p, •}) = 0` for `q ≥ 1`), the edge
  homomorphism `H^p(H^0_v(C)) →ₗ[R] H^p(Tot C)` is a linear equivalence for every `p : ℕ`.
* `VietorisBegle.vietoris_begle_morphism_iso`: A morphism `φ : C → D` of first-quadrant cochain
  bicomplexes with exact positive vertical columns that induces an isomorphism on
  `H^p(H^0_v)` induces an isomorphism `H^p(Tot C) ≃ₗ[R] H^p(Tot D)` on total cohomology.
* `VietorisBegle.vietoris_begle_resolution_iso`: If `A` is a cochain complex augmented into the
  `q = 0` row of `C` so that `0 → A^p → C^{p, 0} → C^{p, 1} → ...` is exact for every `p`, then
  `H^p(A) ≃ₗ[R] H^p(Tot C)` for all `p : ℕ`.
-/

@[expose] public section

namespace VietorisBegle

universe u v

/-- A cochain complex indexed by `ℕ` of `R`-modules. -/
structure CochainComplex (R : Type u) [Ring R] where
  /-- The `n`-th module of the cochain complex. -/
  obj : ℕ → Type v
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module R (obj n)]
  /-- The `n`-th coboundary map `obj n →ₗ[R] obj (n + 1)`. -/
  d : ∀ n, obj n →ₗ[R] obj (n + 1)
  /-- Successive differentials compose to zero. -/
  d_comp_d : ∀ n (x : obj n), d (n + 1) (d n x) = 0

attribute [instance] CochainComplex.addCommGroup CochainComplex.module

namespace CochainComplex

variable {R : Type u} [Ring R] (A : CochainComplex R)

/-- The `n`-cocycles `Z^n(A) = ker(d_n)`. -/
def cocycles (n : ℕ) : Submodule R (A.obj n) :=
  LinearMap.ker (A.d n)

/-- The `n`-coboundaries `B^n(A) ⊆ Z^n(A)`. -/
def coboundaries (n : ℕ) : Submodule R (A.cocycles n) where
  carrier := match n with
    | 0 => { z | z = 0 }
    | k + 1 => { z | ∃ x : A.obj k, A.d k x = z.1 }
  zero_mem' := by
    cases n with
    | zero => rfl
    | succ k => exact ⟨0, map_zero _⟩
  add_mem' := by
    rintro a b ha hb
    cases n with
    | zero =>
      change a = 0 at ha; change b = 0 at hb
      change a + b = 0
      rw [ha, hb, add_zero]
    | succ k =>
      obtain ⟨x₁, hx₁⟩ := ha
      obtain ⟨x₂, hx₂⟩ := hb
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; rfl⟩
  smul_mem' := by
    rintro r a ha
    cases n with
    | zero =>
      change a = 0 at ha
      change r • a = 0
      rw [ha, smul_zero]
    | succ k =>
      obtain ⟨x, hx⟩ := ha
      exact ⟨r • x, by rw [map_smul, hx]; rfl⟩

/-- The `n`-th cohomology `R`-module `H^n(A) = Z^n(A) / B^n(A)`. -/
abbrev cohomology (n : ℕ) : Type _ :=
  A.cocycles n ⧸ A.coboundaries n

/-- A cochain map between `ℕ`-indexed cochain complexes. -/
structure Hom (A B : CochainComplex R) where
  /-- The component linear maps `A.obj n →ₗ[R] B.obj n`. -/
  f : ∀ n, A.obj n →ₗ[R] B.obj n
  /-- Commutativity with the differentials. -/
  comm : ∀ n (x : A.obj n), B.d n (f n x) = f (n + 1) (A.d n x)

/-- The map on cocycles induced by a cochain map. -/
def Hom.mapCocycles {A B : CochainComplex R} (φ : Hom A B) (n : ℕ) :
    A.cocycles n →ₗ[R] B.cocycles n where
  toFun z := ⟨φ.f n z.1, by
    change B.d n (φ.f n z.1) = 0
    rw [φ.comm, show A.d n z.1 = 0 from z.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The map on cohomology `H^n(A) →ₗ[R] H^n(B)` induced by a cochain map. -/
def Hom.mapCohomology {A B : CochainComplex R} (φ : Hom A B) (n : ℕ) :
    A.cohomology n →ₗ[R] B.cohomology n :=
  Submodule.mapQ (A.coboundaries n) (B.coboundaries n) (φ.mapCocycles n) (by
    intro z hz
    cases n with
    | zero =>
      change z = 0 at hz
      subst hz
      change φ.mapCocycles 0 0 ∈ B.coboundaries 0
      rw [map_zero]
      exact (B.coboundaries 0).zero_mem
    | succ k =>
      obtain ⟨x, hx⟩ := hz
      exact ⟨φ.f k x, by
        change B.d k (φ.f k x) = (φ.mapCocycles (k + 1) z).1
        rw [φ.comm, hx]
        rfl⟩)

theorem Hom.mapCohomology_mk {A B : CochainComplex R} (φ : Hom A B) (n : ℕ) (z : A.cocycles n) :
    φ.mapCohomology n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (φ.mapCocycles n z) :=
  rfl

theorem Hom.mapCohomology_comp {A B C : CochainComplex R} (ψ : Hom B C) (φ : Hom A B) (n : ℕ) :
    (⟨fun k => (ψ.f k).comp (φ.f k), fun k x => by
      simp only [LinearMap.coe_comp, Function.comp_apply, ψ.comm, φ.comm]⟩ : Hom A C).mapCohomology n =
      (ψ.mapCohomology n).comp (φ.mapCohomology n) := by
  ext ⟨z⟩
  rfl

end CochainComplex

/-- A first-quadrant cochain bicomplex `C^{p, q}` (`p, q : ℕ`) of `R`-modules with commuting
horizontal and vertical differentials `d_h` and `d_v`. -/
structure CochainBicomplex (R : Type u) [Ring R] where
  /-- The `(p, q)`-th module `C^{p, q}`. -/
  obj : ℕ → ℕ → Type v
  [addCommGroup : ∀ p q, AddCommGroup (obj p q)]
  [module : ∀ p q, Module R (obj p q)]
  /-- Horizontal differential `C^{p, q} →ₗ[R] C^{p+1, q}`. -/
  dh : ∀ p q, obj p q →ₗ[R] obj (p + 1) q
  /-- Vertical differential `C^{p, q} →ₗ[R] C^{p, q+1}`. -/
  dv : ∀ p q, obj p q →ₗ[R] obj p (q + 1)
  /-- `dh ∘ dh = 0`. -/
  dh_comp_dh : ∀ p q (x : obj p q), dh (p + 1) q (dh p q x) = 0
  /-- `dv ∘ dv = 0`. -/
  dv_comp_dv : ∀ p q (x : obj p q), dv p (q + 1) (dv p q x) = 0
  /-- `dv ∘ dh = dh ∘ dv`. -/
  dv_comp_dh : ∀ p q (x : obj p q), dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)

attribute [instance] CochainBicomplex.addCommGroup CochainBicomplex.module

namespace CochainBicomplex

variable {R : Type u} [Ring R] (C : CochainBicomplex R)

/-- Exactness of all positive vertical columns `H^q_v(C^{p, •}) = 0` for `q ≥ 1`. -/
def ExactPositiveColumns : Prop :=
  ∀ (p q : ℕ) (y : C.obj p (q + 1)), C.dv p (q + 1) y = 0 → ∃ x : C.obj p q, C.dv p q x = y

/-- Transport along an equality of vertical degree indices as an `R`-linear map. -/
def castObj {p q q' : ℕ} (h : q = q') : C.obj p q →ₗ[R] C.obj p q' where
  toFun x := h ▸ x
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

@[simp]
theorem castObj_rfl {p q : ℕ} (x : C.obj p q) : C.castObj rfl x = x := rfl

@[simp]
theorem castObj_zero (p : ℕ) {q q' : ℕ} (h : q = q') : C.castObj (p := p) h 0 = 0 := by
  subst h; rfl

@[simp]
theorem castObj_trans {p q₁ q₂ q₃ : ℕ} (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (x : C.obj p q₁) :
    C.castObj h₂ (C.castObj h₁ x) = C.castObj (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem dh_castObj {p q q' : ℕ} (h : q = q') (x : C.obj p q) :
    C.dh p q' (C.castObj h x) = C.castObj h (C.dh p q x) := by
  subst h; rfl

theorem dv_castObj {p q q' : ℕ} (h : q = q') (x : C.obj p q) :
    C.dv p q' (C.castObj h x) = C.castObj (congrArg (· + 1) h) (C.dv p q x) := by
  subst h; rfl

theorem zsmul_castObj {p q q' : ℕ} (h : q = q') (c : ℤ) (x : C.obj p q) :
    C.castObj h (c • x) = c • C.castObj h x := by
  subst h; rfl

/-- The sign `(-1)^p` in `ℤ` for the total differential. -/
def altSign (p : ℕ) : ℤ := (-1 : ℤ) ^ p

theorem altSign_succ (p : ℕ) : altSign (p + 1) = - altSign p := by
  simp [altSign, pow_succ]

theorem altSign_add_succ (p : ℕ) : altSign p + altSign (p + 1) = 0 := by
  rw [altSign_succ, add_neg_cancel]

theorem altSign_mul_self (p : ℕ) : altSign p * altSign p = 1 := by
  simp [altSign, ← mul_pow]

/-- The `p`-th module of `H^0_v(C) = ker(dv : C^{p, 0} → C^{p, 1})`. -/
def h0vObj (p : ℕ) : Submodule R (C.obj p 0) :=
  LinearMap.ker (C.dv p 0)

/-- The horizontal differential restricts to `H^0_v(C)`. -/
def h0vDh (p : ℕ) : C.h0vObj p →ₗ[R] C.h0vObj (p + 1) where
  toFun z := ⟨C.dh p 0 z.1, by
    change C.dv (p + 1) 0 (C.dh p 0 z.1) = 0
    rw [C.dv_comp_dh, show C.dv p 0 z.1 = 0 from z.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The horizontal cochain complex `H^0_v(C)`. -/
def h0vComplex : CochainComplex R where
  obj p := C.h0vObj p
  d p := C.h0vDh p
  d_comp_d p z := Subtype.ext (C.dh_comp_dh p 0 z.1)

/-- The `n`-th module of the total complex `Tot^n(C) = ∏_{p : Fin (n+1)} C^{p, n - p}`. -/
abbrev totObj (n : ℕ) : Type _ :=
  ∀ p : Fin (n + 1), C.obj p.1 (n - p.1)

instance (n : ℕ) : AddCommGroup (C.totObj n) :=
  Pi.addCommGroup

instance (n : ℕ) : Module R (C.totObj n) :=
  Pi.module _ _ R

/-- Horizontal part of `d_Tot` at index `p : Fin (n + 2)`. -/
def totDhAt (n : ℕ) (x : C.totObj n) (p : Fin (n + 2)) : C.obj p.1 (n + 1 - p.1) :=
  match p with
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hk⟩ =>
    C.castObj (Nat.succ_sub_succ n k).symm (C.dh k (n - k) (x ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

/-- Vertical part of `d_Tot` at index `p : Fin (n + 2)`. -/
def totDvAt (n : ℕ) (x : C.totObj n) (p : Fin (n + 2)) : C.obj p.1 (n + 1 - p.1) :=
  if h : p.1 < n + 1 then
    C.castObj (Nat.succ_sub (Nat.le_of_lt_succ h)).symm
      (altSign p.1 • C.dv p.1 (n - p.1) (x ⟨p.1, h⟩))
  else
    0

theorem totDhAt_add (n : ℕ) (x y : C.totObj n) (p : Fin (n + 2)) :
    C.totDhAt n (x + y) p = C.totDhAt n x p + C.totDhAt n y p := by
  rcases p with ⟨_ | k, hk⟩
  · simp [totDhAt]
  · simp [totDhAt, Pi.add_apply, map_add]

theorem totDhAt_smul (n : ℕ) (r : R) (x : C.totObj n) (p : Fin (n + 2)) :
    C.totDhAt n (r • x) p = r • C.totDhAt n x p := by
  rcases p with ⟨_ | k, hk⟩
  · simp [totDhAt]
  · simp [totDhAt, Pi.smul_apply, map_smul]

theorem totDvAt_add (n : ℕ) (x y : C.totObj n) (p : Fin (n + 2)) :
    C.totDvAt n (x + y) p = C.totDvAt n x p + C.totDvAt n y p := by
  dsimp only [totDvAt]
  split_ifs with h
  · simp [Pi.add_apply, map_add, smul_add]
  · simp

theorem totDvAt_smul (n : ℕ) (r : R) (x : C.totObj n) (p : Fin (n + 2)) :
    C.totDvAt n (r • x) p = r • C.totDvAt n x p := by
  dsimp only [totDvAt]
  split_ifs with h
  · simp [Pi.smul_apply, map_smul, smul_comm r (altSign p.1)]
  · simp

/-- The total differential `Tot^n(C) →ₗ[R] Tot^{n+1}(C)`. -/
def totD (n : ℕ) : C.totObj n →ₗ[R] C.totObj (n + 1) where
  toFun x p := C.totDhAt n x p + C.totDvAt n x p
  map_add' x y := by
    ext p
    simp only [Pi.add_apply, totDhAt_add, totDvAt_add]
    abel
  map_smul' r x := by
    ext p
    simp only [RingHom.id_apply, Pi.smul_apply, totDhAt_smul, totDvAt_smul, smul_add]

@[simp]
theorem totD_apply (n : ℕ) (x : C.totObj n) (p : Fin (n + 2)) :
    C.totD n x p = C.totDhAt n x p + C.totDvAt n x p := rfl

theorem totD_comp_totD (n : ℕ) (x : C.totObj n) : C.totD (n + 1) (C.totD n x) = 0 := by
  ext p
  rw [totD_apply, Pi.zero_apply]
  have h_hh : C.totDhAt (n + 1) (C.totDhAt n x) p = 0 := by
    rcases p with ⟨_ | _ | k, hk⟩
    · rfl
    · dsimp only [totDhAt]
      rw [map_zero, castObj_zero]
    · simp only [totDhAt, dh_castObj, C.dh_comp_dh, map_zero]
  have h_vv : C.totDvAt (n + 1) (C.totDvAt n x) p = 0 := by
    dsimp only [totDvAt]
    split_ifs with h1 h2
    · simp only [dv_castObj, map_zsmul, C.dv_comp_dv, smul_zero, map_zero]
    · simp
    · rfl
  have h_hv_vh : C.totDhAt (n + 1) (C.totDvAt n x) p +
      C.totDvAt (n + 1) (C.totDhAt n x) p = 0 := by
    rcases p with ⟨_ | k, hk⟩
    · simp [totDhAt, totDvAt]
    · by_cases hk_lt : k < n + 1
      · dsimp only [totDhAt, totDvAt]
        split_ifs <;> try omega
        simp only [dh_castObj, dv_castObj, map_zsmul, C.dv_comp_dh, castObj_trans]
        rw [← add_zsmul, altSign_add_succ, zero_zsmul]
      · have hkn : k = n + 1 := by omega
        subst hkn
        dsimp only [totDhAt, totDvAt]
        split_ifs <;> try omega
        simp
  change C.totDhAt (n + 1) (C.totDhAt n x + C.totDvAt n x) p +
      C.totDvAt (n + 1) (C.totDhAt n x + C.totDvAt n x) p = 0
  rw [totDhAt_add, totDvAt_add, h_hh, h_vv, zero_add, add_zero]
  exact h_hv_vh

/-- The total cochain complex `Tot(C)`. -/
def totComplex : CochainComplex R where
  obj n := C.totObj n
  d n := C.totD n
  d_comp_d n x := C.totD_comp_totD n x

/-- Place a single element `a : C.obj k.1 (n - k.1)` at coordinate `k` in `C.totObj n`. -/
def singleTot {n : ℕ} (k : Fin (n + 1)) (a : C.obj k.1 (n - k.1)) : C.totObj n :=
  fun p => if h : p = k then h ▸ a else 0

theorem singleTot_apply_same {n : ℕ} (k : Fin (n + 1)) (a : C.obj k.1 (n - k.1)) :
    C.singleTot k a k = a := by
  simp [singleTot]

theorem singleTot_apply_ne {n : ℕ} (k p : Fin (n + 1)) (h : p ≠ k)
    (a : C.obj k.1 (n - k.1)) : C.singleTot k a p = 0 := by
  simp [singleTot, h]

theorem totD_singleTot_same {n : ℕ} (k : Fin (n + 1)) (a : C.obj k.1 (n - k.1)) :
    C.totD n (C.singleTot k a) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ =
      C.castObj (Nat.succ_sub (Nat.le_of_lt_succ k.isLt)).symm
        (altSign k.1 • C.dv k.1 (n - k.1) a) := by
  rw [totD_apply]
  have h_dh : C.totDhAt n (C.singleTot k a) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ = 0 := by
    rcases k with ⟨_ | m, hm⟩
    · rfl
    · dsimp only [totDhAt]
      have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
      have h_ne : (⟨m, hm'⟩ : Fin (n + 1)) ≠ ⟨m + 1, hm⟩ := Fin.ne_of_val_ne (by simp)
      rw [C.singleTot_apply_ne ⟨m + 1, hm⟩ ⟨m, hm'⟩ h_ne a, map_zero, map_zero]
  have h_dv : C.totDvAt n (C.singleTot k a) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ =
      C.castObj (Nat.succ_sub (Nat.le_of_lt_succ k.isLt)).symm
        (altSign k.1 • C.dv k.1 (n - k.1) a) := by
    dsimp only [totDvAt]
    split_ifs with h
    · rcases k with ⟨k, hk⟩
      dsimp only
      rw [singleTot_apply_same]
    · exact absurd k.isLt h
  rw [h_dh, h_dv, zero_add]

theorem totD_singleTot_succ {n : ℕ} (k : Fin (n + 1)) (a : C.obj k.1 (n - k.1)) :
    C.totD n (C.singleTot k a) ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ =
      C.castObj (Nat.succ_sub_succ n k.1).symm (C.dh k.1 (n - k.1) a) := by
  rw [totD_apply]
  have h_dh : C.totDhAt n (C.singleTot k a) ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ =
      C.castObj (Nat.succ_sub_succ n k.1).symm (C.dh k.1 (n - k.1) a) := by
    rcases k with ⟨k, hk⟩
    dsimp only [totDhAt]
    rw [singleTot_apply_same]
  have h_dv : C.totDvAt n (C.singleTot k a) ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ = 0 := by
    dsimp only [totDvAt]
    split_ifs with h
    · have h_ne : (⟨k.1 + 1, h⟩ : Fin (n + 1)) ≠ k := Fin.ne_of_val_ne (by simp)
      rw [C.singleTot_apply_ne k ⟨k.1 + 1, h⟩ h_ne a, map_zero, smul_zero, map_zero]
    · rfl
  rw [h_dh, h_dv, add_zero]

theorem totD_singleTot_ne {n : ℕ} (k : Fin (n + 1)) (a : C.obj k.1 (n - k.1))
    (p : Fin (n + 2)) (hp1 : p.1 ≠ k.1) (hp2 : p.1 ≠ k.1 + 1) :
    C.totD n (C.singleTot k a) p = 0 := by
  rw [totD_apply]
  have h_dh : C.totDhAt n (C.singleTot k a) p = 0 := by
    rcases p with ⟨_ | m, hm⟩
    · rfl
    · dsimp only [totDhAt]
      have h_ne : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin (n + 1)) ≠ k :=
        Fin.ne_of_val_ne (show m ≠ k.1 by dsimp only at hp2; omega)
      rw [C.singleTot_apply_ne k ⟨m, Nat.lt_of_succ_lt_succ hm⟩ h_ne a, map_zero, map_zero]
  have h_dv : C.totDvAt n (C.singleTot k a) p = 0 := by
    dsimp only [totDvAt]
    split_ifs with h
    · have h_ne : (⟨p.1, h⟩ : Fin (n + 1)) ≠ k := Fin.ne_of_val_ne hp1
      rw [C.singleTot_apply_ne k ⟨p.1, h⟩ h_ne a, map_zero, smul_zero, map_zero]
    · rfl
  rw [h_dh, h_dv, add_zero]

/-- The edge cochain map `H^0_v(C) → Tot(C)`, placing `z ∈ ker(dv : C^{p,0} → C^{p,1})`
at coordinate `(p, 0)`. -/
def edgeHom : CochainComplex.Hom C.h0vComplex C.totComplex where
  f p :=
    { toFun := fun z => C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm z.1)
      map_add' := fun a b => by
        funext q
        by_cases hq : q = ⟨p, Nat.lt_succ_self p⟩
        · subst hq
          change C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm (a.1 + b.1))
            ⟨p, Nat.lt_succ_self p⟩ =
            C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm a.1)
              ⟨p, Nat.lt_succ_self p⟩ +
            C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm b.1)
              ⟨p, Nat.lt_succ_self p⟩
          rw [singleTot_apply_same, singleTot_apply_same, singleTot_apply_same, map_add]
        · change C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm (a.1 + b.1)) q =
            C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm a.1) q +
            C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm b.1) q
          rw [C.singleTot_apply_ne _ _ hq, C.singleTot_apply_ne _ _ hq,
            C.singleTot_apply_ne _ _ hq, add_zero]
      map_smul' := fun r a => by
        funext q
        by_cases hq : q = ⟨p, Nat.lt_succ_self p⟩
        · subst hq
          change C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm (r • a.1))
            ⟨p, Nat.lt_succ_self p⟩ =
            r • C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm a.1)
              ⟨p, Nat.lt_succ_self p⟩
          rw [singleTot_apply_same, singleTot_apply_same, map_smul]
        · change C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm (r • a.1)) q =
            r • C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm a.1) q
          rw [C.singleTot_apply_ne _ _ hq, C.singleTot_apply_ne _ _ hq, smul_zero] }
  comm p z := by
    funext q
    change C.totD p (C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm z.1)) q =
      C.singleTot ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
        (C.castObj (Nat.sub_self (p + 1)).symm (C.dh p 0 z.1)) q
    by_cases hqp : q.1 = p + 1
    · have h_fin : q = ⟨p + 1, Nat.succ_lt_succ (Nat.lt_succ_self p)⟩ := Fin.ext hqp
      subst h_fin
      rw [totD_singleTot_succ, singleTot_apply_same, dh_castObj, castObj_trans]
    · by_cases hq0 : q.1 = p
      · have h_fin : q = ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩ := Fin.ext hq0
        subst h_fin
        rw [totD_singleTot_same, dv_castObj, show C.dv p 0 z.1 = 0 from z.2, map_zero,
          smul_zero, map_zero]
        have h_ne : (⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩ : Fin (p + 2)) ≠
            ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ne_of_val_ne (by simp)
        rw [C.singleTot_apply_ne _ _ h_ne]
      · rw [C.totD_singleTot_ne _ _ q hq0 hqp]
        have h_ne : q ≠ ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ne_of_val_ne hqp
        rw [C.singleTot_apply_ne _ _ h_ne]

/-- Given `x : C.totObj (n + 1)` whose `totD` vanishes at indices `< k` (`k ≤ n + 1`),
there exists `y : C.totObj n` such that `(x - C.totD n y) i = 0` for all `i.1 < k`. -/
private theorem exists_sub_totD_zero_below (hC : C.ExactPositiveColumns) (n : ℕ)
    (x : C.totObj (n + 1)) (k : ℕ) (hk : k ≤ n + 1)
    (hx : ∀ i : Fin (n + 3), i.1 < k → C.totD (n + 1) x i = 0) :
    ∃ y : C.totObj n, ∀ i : Fin (n + 2), i.1 < k → (x - C.totD n y) i = 0 := by
  induction k with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hk) (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    let x' := x - C.totD n y
    have hx'_d : C.totD (n + 1) x' ⟨k, by omega⟩ = 0 := by
      rw [map_sub, C.totD_comp_totD, sub_zero]
      exact hx ⟨k, by omega⟩ (Nat.lt_succ_self k)
    have h_dv_eq : C.dv k (n + 1 - k) (x' ⟨k, by omega⟩) = 0 := by
      rw [totD_apply] at hx'_d
      have h_dh_0 : C.totDhAt (n + 1) x' ⟨k, by omega⟩ = 0 := by
        cases k with
        | zero => rfl
        | succ k' =>
          have hxk0 : x' ⟨k', by omega⟩ = 0 := hy ⟨k', by omega⟩ (Nat.lt_succ_self k')
          simp only [totDhAt, hxk0, map_zero]
      rw [h_dh_0, zero_add] at hx'_d
      dsimp only [totDvAt] at hx'_d
      split_ifs at hx'_d <;> try omega
      have h_smul0 : altSign k • C.dv k (n + 1 - k) (x' ⟨k, by omega⟩) = 0 := by
        have h_inj : C.castObj (Nat.succ_sub (Nat.le_of_lt_succ (by omega : k < n + 2))).symm
            (altSign k • C.dv k (n + 1 - k) (x' ⟨k, by omega⟩)) =
            C.castObj (Nat.succ_sub (Nat.le_of_lt_succ (by omega : k < n + 2))).symm 0 := by
          simpa using hx'_d
        have := congrArg (C.castObj (Nat.succ_sub (Nat.le_of_lt_succ (by omega : k < n + 2)))) h_inj
        simpa [castObj_trans] using this
      have h_sign := congrArg (fun u => altSign k • u) h_smul0
      rw [smul_zero, smul_smul, altSign_mul_self, one_smul] at h_sign
      exact h_sign
    let m := n - k
    have hm_eq : n + 1 - k = m + 1 := by dsimp [m]; omega
    have h_dv_eq' : C.dv k (m + 1) (C.castObj hm_eq (x' ⟨k, by omega⟩)) = 0 := by
      rw [dv_castObj, h_dv_eq, map_zero]
    obtain ⟨u, hu⟩ := hC k m (C.castObj hm_eq (x' ⟨k, by omega⟩)) h_dv_eq'
    let u_tot : C.totObj n := C.singleTot ⟨k, by omega⟩ (altSign k • u)
    refine ⟨y + u_tot, fun i hi => ?_⟩
    have h_sub_eq : (x - C.totD n (y + u_tot)) i = x' i - C.totD n u_tot i := by
      simp [x', map_add, sub_sub]
    rw [h_sub_eq]
    by_cases hik : i.1 < k
    · have hxi0 : x' i = 0 := hy i hik
      rw [hxi0, C.totD_singleTot_ne _ _ i (show i.1 ≠ k by omega) (show i.1 ≠ k + 1 by omega),
        sub_zero]
    · have hik_eq : i.1 = k := by omega
      have h_fin : i = ⟨k, Nat.lt_succ_of_lt (by omega : k < n + 1)⟩ := Fin.ext hik_eq
      rw [h_fin, totD_singleTot_same]
      dsimp only [u_tot]
      change x' ⟨k, Nat.lt_succ_of_lt (by omega : k < n + 1)⟩ -
        C.castObj (Nat.succ_sub (Nat.le_of_lt_succ (by omega : k < n + 1))).symm
          (altSign k • C.dv k m (altSign k • u)) = 0
      simp only [map_zsmul, hu, castObj_trans, castObj_rfl, smul_smul,
        altSign_mul_self, one_smul, sub_self]

/-- **Vietoris-Begle edge isomorphism**: For a first-quadrant cochain bicomplex `C` with exact
positive vertical columns (`H^q_v(C^{p, •}) = 0` for `q ≥ 1`), the edge homomorphism
`H^p(H^0_v(C)) →ₗ[R] H^p(Tot C)` is bijective for every `p : ℕ`. -/
theorem edgeCohomology_bijective (hC : C.ExactPositiveColumns) (p : ℕ) :
    Function.Bijective (C.edgeHom.mapCohomology p) := by
  constructor
  · -- Injectivity
    intro a b hab
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [← sub_eq_zero] at hab ⊢
    rw [← map_sub] at hab
    rw [← Submodule.Quotient.mk_sub] at hab ⊢
    set w := z - z'
    change C.edgeHom.mapCohomology p (Submodule.Quotient.mk w) = 0 at hab
    rw [CochainComplex.Hom.mapCohomology_mk, Submodule.Quotient.mk_eq_zero] at hab
    cases p with
    | zero =>
      change C.edgeHom.mapCocycles 0 w = 0 at hab
      have h0 : (C.edgeHom.mapCocycles 0 w).1 ⟨0, Nat.zero_lt_one⟩ = 0 :=
        congrArg (fun u => u.1 ⟨0, Nat.zero_lt_one⟩) hab
      change C.singleTot ⟨0, Nat.zero_lt_one⟩ (C.castObj (Nat.sub_self 0).symm w.1.1)
        ⟨0, Nat.zero_lt_one⟩ = 0 at h0
      rw [singleTot_apply_same, castObj_rfl] at h0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Subtype.ext (Subtype.ext h0)
    | succ n =>
      obtain ⟨y, hy⟩ := hab
      have hy' : ∃ y' : C.totObj n, C.totD n y' = C.edgeHom.f (n + 1) w ∧
          ∀ i : Fin (n + 1), i.1 < n → y' i = 0 := by
        cases n with
        | zero => exact ⟨y, hy, fun i hi => by omega⟩
        | succ n' =>
          let y₀ : C.totObj (n' + 1) := y
          have hy₀ : C.totD (n' + 1) y₀ = C.edgeHom.f (n' + 2) w := hy
          have hy_zero : ∀ i : Fin (n' + 3), i.1 < n' + 1 → C.totD (n' + 1) y₀ i = 0 := by
            intro i hi
            rw [hy₀]
            exact C.singleTot_apply_ne _ i (Fin.ne_of_val_ne (show i.1 ≠ n' + 2 by omega)) _
          obtain ⟨u, hu⟩ := C.exists_sub_totD_zero_below hC n' y₀ (n' + 1) le_rfl hy_zero
          refine ⟨y₀ - C.totD n' u, ?_, hu⟩
          rw [map_sub, C.totD_comp_totD, sub_zero, hy₀]
      obtain ⟨y', hy'_d, hy'_zero⟩ := hy'
      have h_dv0 : C.dv n 0 (C.castObj (Nat.sub_self n) (y' ⟨n, Nat.lt_succ_self n⟩)) = 0 := by
        have h_at_n := congrArg (fun u => u ⟨n, by omega⟩) hy'_d
        have h_edge_0 : C.edgeHom.f (n + 1) w ⟨n, by omega⟩ = 0 :=
          C.singleTot_apply_ne ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ⟨n, by omega⟩
            (Fin.ne_of_val_ne (by simp)) _
        rw [h_edge_0] at h_at_n
        rw [totD_apply] at h_at_n
        have h_dh_0 : C.totDhAt n y' ⟨n, by omega⟩ = 0 := by
          cases n with
          | zero => rfl
          | succ n' =>
            have hyn0 : y' ⟨n', by omega⟩ = 0 := hy'_zero ⟨n', by omega⟩ (Nat.lt_succ_self n')
            simp only [totDhAt, hyn0, map_zero]
        rw [h_dh_0, zero_add] at h_at_n
        dsimp only [totDvAt] at h_at_n
        split_ifs at h_at_n <;> try omega
        have h_smul0 : altSign n • C.dv n (n - n) (y' ⟨n, Nat.lt_succ_self n⟩) = 0 := by
          have h_inj := congrArg (C.castObj (Nat.succ_sub (Nat.le_of_lt_succ (Nat.lt_succ_self n)))) h_at_n
          simpa [castObj_trans] using h_inj
        have h_sign := congrArg (fun u => altSign n • u) h_smul0
        rw [smul_zero, smul_smul, altSign_mul_self, one_smul] at h_sign
        rw [dv_castObj, h_sign, map_zero]
      let v : C.h0vComplex.obj n := ⟨C.castObj (Nat.sub_self n) (y' ⟨n, Nat.lt_succ_self n⟩), h_dv0⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨v, Subtype.ext ?_⟩
      have h_at_succ := congrArg (fun u => u ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) hy'_d
      change C.totD n y' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
        C.singleTot ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (C.castObj (Nat.sub_self (n + 1)).symm w.1.1)
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ at h_at_succ
      rw [totD_apply, singleTot_apply_same] at h_at_succ
      dsimp only [totDhAt, totDvAt] at h_at_succ
      split_ifs at h_at_succ <;> try omega
      rw [add_zero] at h_at_succ
      change C.dh n 0 (C.castObj (Nat.sub_self n) (y' ⟨n, Nat.lt_succ_self n⟩)) = w.1.1
      rw [dh_castObj]
      have h_inj := congrArg (C.castObj (Nat.sub_self (n + 1))) h_at_succ
      simpa [castObj_trans] using h_inj
  · -- Surjectivity
    intro b
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change C.totD p x = 0 at hx
    cases p with
    | zero =>
      let x₀ : C.totObj 0 := x
      have hx₀ : C.totD 0 x₀ = 0 := hx
      have h_dv0 : C.dv 0 0 (x₀ ⟨0, Nat.zero_lt_one⟩) = 0 := by
        have h0 := congrArg (fun u => u ⟨0, by omega⟩) hx₀
        rw [totD_apply] at h0
        dsimp only [totDhAt, totDvAt] at h0
        split_ifs at h0 <;> try omega
        simpa [altSign] using h0
      have h_dh0 : C.dh 0 0 (x₀ ⟨0, Nat.zero_lt_one⟩) = 0 := by
        have h1 := congrArg (fun u => u ⟨1, by omega⟩) hx₀
        rw [totD_apply] at h1
        dsimp only [totDhAt, totDvAt] at h1
        split_ifs at h1 <;> try omega
        rw [add_zero] at h1
        exact h1
      let z : C.h0vComplex.cocycles 0 := ⟨⟨x₀ ⟨0, Nat.zero_lt_one⟩, h_dv0⟩, Subtype.ext h_dh0⟩
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      rw [CochainComplex.Hom.mapCohomology_mk]
      congr 1
      apply Subtype.ext
      funext q
      fin_cases q
      change C.singleTot ⟨0, Nat.zero_lt_one⟩ (C.castObj (Nat.sub_self 0).symm (x₀ ⟨0, Nat.zero_lt_one⟩))
        ⟨0, Nat.zero_lt_one⟩ = x₀ ⟨0, Nat.zero_lt_one⟩
      rw [singleTot_apply_same]
      rfl
    | succ n =>
      let x₀ : C.totObj (n + 1) := x
      have hx' : C.totD (n + 1) x₀ = 0 := hx
      have hx_zero : ∀ i : Fin (n + 3), i.1 < n + 1 → C.totD (n + 1) x₀ i = 0 :=
        fun i _ => congrArg (fun u => u i) hx'
      obtain ⟨y, hy⟩ := C.exists_sub_totD_zero_below hC n x₀ (n + 1) le_rfl hx_zero
      let x' : C.totObj (n + 1) := x₀ - C.totD n y
      have hx'_d : C.totD (n + 1) x' = 0 := by
        rw [map_sub, C.totD_comp_totD, sub_zero, hx']
      have h_dv0 : C.dv (n + 1) 0 (C.castObj (Nat.sub_self (n + 1)) (x' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) = 0 := by
        have h_at_n := congrArg (fun u => u ⟨n + 1, by omega⟩) hx'_d
        rw [totD_apply] at h_at_n
        dsimp only [totDhAt, totDvAt] at h_at_n
        have hxn0 : x' ⟨n, by omega⟩ = 0 := hy ⟨n, by omega⟩ (Nat.lt_succ_self n)
        rw [hxn0, map_zero, map_zero, zero_add] at h_at_n
        split_ifs at h_at_n <;> try omega
        have h_smul0 : altSign (n + 1) •
            C.dv (n + 1) (n + 1 - (n + 1)) (x' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = 0 := by
          have h_inj := congrArg (C.castObj (Nat.succ_sub (Nat.le_of_lt_succ (Nat.lt_succ_self (n + 1))))) h_at_n
          simpa [castObj_trans] using h_inj
        have h_sign := congrArg (fun u => altSign (n + 1) • u) h_smul0
        rw [smul_zero, smul_smul, altSign_mul_self, one_smul] at h_sign
        rw [dv_castObj, h_sign, map_zero]
      have h_dh0 : C.dh (n + 1) 0 (C.castObj (Nat.sub_self (n + 1)) (x' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) = 0 := by
        have h_at_succ := congrArg (fun u => u ⟨n + 2, Nat.lt_succ_self (n + 2)⟩) hx'_d
        rw [totD_apply] at h_at_succ
        dsimp only [totDhAt, totDvAt] at h_at_succ
        split_ifs at h_at_succ <;> try omega
        rw [add_zero] at h_at_succ
        rw [dh_castObj]
        have h_inj := congrArg (C.castObj (Nat.sub_self (n + 2))) h_at_succ
        simpa [castObj_trans] using h_inj
      let z : C.h0vComplex.cocycles (n + 1) :=
        ⟨⟨C.castObj (Nat.sub_self (n + 1)) (x' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩), h_dv0⟩,
          Subtype.ext h_dh0⟩
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      rw [CochainComplex.Hom.mapCohomology_mk, Submodule.Quotient.eq]
      let neg_y : C.totComplex.obj n := (-y : C.totObj n)
      refine ⟨neg_y, ?_⟩
      funext q
      change C.totD n (-y) q =
        C.singleTot ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
          (C.castObj (Nat.sub_self (n + 1)).symm (C.castObj (Nat.sub_self (n + 1)) (x' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))) q - x₀ q
      rw [map_neg, Pi.neg_apply]
      by_cases hq : q.1 = n + 1
      · have h_fin : q = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hq
        subst h_fin
        rw [singleTot_apply_same, castObj_trans, castObj_rfl]
        simp [x']
      · have h_ne : q ≠ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := fun h => hq (congrArg Fin.val h)
        rw [C.singleTot_apply_ne _ q h_ne]
        have hq_lt : q.1 < n + 1 := by omega
        have hy0 := hy q hq_lt
        dsimp only [x', Pi.sub_apply] at hy0
        rw [zero_sub]
        have : x₀ q = (C.totD n y) q := sub_eq_zero.mp hy0
        rw [this]

/-- The linear equivalence `H^p(H^0_v(C)) ≃ₗ[R] H^p(Tot C)` induced by the edge homomorphism
when `C` has exact positive vertical columns. -/
noncomputable def edgeCohomologyEquiv (hC : C.ExactPositiveColumns) (p : ℕ) :
    C.h0vComplex.cohomology p ≃ₗ[R] C.totComplex.cohomology p :=
  LinearEquiv.ofBijective (C.edgeHom.mapCohomology p) (C.edgeCohomology_bijective hC p)

end CochainBicomplex

/-- A morphism of first-quadrant cochain bicomplexes over `R`. -/
structure CochainBicomplexHom {R : Type u} [Ring R] (C D : CochainBicomplex R) where
  /-- Component linear maps `C^{p, q} →ₗ[R] D^{p, q}`. -/
  f : ∀ p q, C.obj p q →ₗ[R] D.obj p q
  /-- Commutativity with horizontal differentials. -/
  comm_h : ∀ p q (x : C.obj p q), D.dh p q (f p q x) = f (p + 1) q (C.dh p q x)
  /-- Commutativity with vertical differentials. -/
  comm_v : ∀ p q (x : C.obj p q), D.dv p q (f p q x) = f p (q + 1) (C.dv p q x)

namespace CochainBicomplexHom

variable {R : Type u} [Ring R] {C D : CochainBicomplex R}

/-- The induced cochain map `H^0_v(C) → H^0_v(D)`. -/
def toH0vHom (φ : CochainBicomplexHom C D) : CochainComplex.Hom C.h0vComplex D.h0vComplex where
  f p :=
    { toFun := fun z => ⟨φ.f p 0 z.1, by
        change D.dv p 0 (φ.f p 0 z.1) = 0
        rw [φ.comm_v, show C.dv p 0 z.1 = 0 from z.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm p z := Subtype.ext (φ.comm_h p 0 z.1)

/-- The induced cochain map `Tot(C) → Tot(D)`. -/
def toTotHom (φ : CochainBicomplexHom C D) : CochainComplex.Hom C.totComplex D.totComplex where
  f n :=
    { toFun := fun x p => φ.f p.1 (n - p.1) (x p)
      map_add' := fun x y => by
        funext p
        change φ.f p.1 (n - p.1) (x p + y p) = φ.f p.1 (n - p.1) (x p) + φ.f p.1 (n - p.1) (y p)
        exact map_add _ _ _
      map_smul' := fun r x => by
        funext p
        change φ.f p.1 (n - p.1) (r • x p) = r • φ.f p.1 (n - p.1) (x p)
        exact map_smul _ _ _ }
  comm n x := by
    funext p
    let x' : C.totObj n := x
    change D.totD n (fun q => φ.f q.1 (n - q.1) (x' q)) p =
      φ.f p.1 (n + 1 - p.1) (C.totD n x' p)
    rw [CochainBicomplex.totD_apply, CochainBicomplex.totD_apply, map_add]
    congr 1
    · rcases p with ⟨_ | k, hk⟩
      · simp [CochainBicomplex.totDhAt]
      · dsimp only [CochainBicomplex.totDhAt]
        have hcast : ∀ {q q' : ℕ} (h : q = q') (y : C.obj (k + 1) q),
            φ.f (k + 1) q' (C.castObj h y) = D.castObj h (φ.f (k + 1) q y) := by
          intro q q' h y; subst h; rfl
        rw [hcast, φ.comm_h]
    · dsimp only [CochainBicomplex.totDvAt]
      split_ifs with h
      · have hcast : ∀ {q q' : ℕ} (h : q = q') (y : C.obj p.1 q),
            φ.f p.1 q' (C.castObj h y) = D.castObj h (φ.f p.1 q y) := by
          intro q q' h y; subst h; rfl
        rw [hcast, φ.comm_v]
        simp only [map_zsmul, D.zsmul_castObj]
      · simp

/-- Naturality of the edge map: `edge_D ∘ φ_0 = Tot(φ) ∘ edge_C`. -/
theorem edge_naturality (φ : CochainBicomplexHom C D) (p : ℕ) :
    (D.edgeHom.mapCohomology p).comp (φ.toH0vHom.mapCohomology p) =
      (φ.toTotHom.mapCohomology p).comp (C.edgeHom.mapCohomology p) := by
  ext ⟨z, hz_dh⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [CochainComplex.Hom.mapCohomology_mk, CochainComplex.Hom.mapCohomology_mk,
    CochainComplex.Hom.mapCohomology_mk, CochainComplex.Hom.mapCohomology_mk,
    Submodule.Quotient.eq]
  have h_eq : ∀ q : Fin (p + 1),
      D.edgeHom.f p (φ.toH0vHom.f p z) q =
        φ.toTotHom.f p (C.edgeHom.f p z) q := by
    intro q
    change D.singleTot ⟨p, Nat.lt_succ_self p⟩ (D.castObj (Nat.sub_self p).symm (φ.f p 0 z.1)) q =
      φ.f q.1 (p - q.1) (C.singleTot ⟨p, Nat.lt_succ_self p⟩ (C.castObj (Nat.sub_self p).symm z.1) q)
    by_cases hqp : q.1 = p
    · have h_fin : q = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hqp
      subst h_fin
      rw [D.singleTot_apply_same, C.singleTot_apply_same]
      have hcast : ∀ {q₁ q₂ : ℕ} (h : q₁ = q₂) (y : C.obj p q₁),
          φ.f p q₂ (C.castObj h y) = D.castObj h (φ.f p q₁ y) := by
        intro q₁ q₂ h y; subst h; rfl
      rw [hcast]
    · have h_ne : q ≠ ⟨p, Nat.lt_succ_self p⟩ := fun h => hqp (congrArg Fin.val h)
      rw [D.singleTot_apply_ne _ q h_ne, C.singleTot_apply_ne _ q h_ne, map_zero]
  have h_sub_zero : (D.edgeHom.mapCocycles p (φ.toH0vHom.mapCocycles p ⟨z, hz_dh⟩)) -
      (φ.toTotHom.mapCocycles p (C.edgeHom.mapCocycles p ⟨z, hz_dh⟩)) = 0 := by
    apply Subtype.ext
    funext q
    change (D.edgeHom.f p (φ.toH0vHom.f p z)) q - (φ.toTotHom.f p (C.edgeHom.f p z)) q = 0
    exact sub_eq_zero.mpr (h_eq q)
  rw [h_sub_zero]
  exact (D.totComplex.coboundaries p).zero_mem

end CochainBicomplexHom

/-- **Vietoris-Begle mapping theorem (bicomplex morphism form)**:
Let `φ : C → D` be a morphism of first-quadrant cochain bicomplexes with exact positive vertical
columns. If `φ` induces an isomorphism `H^p(H^0_v(C)) → H^p(H^0_v(D))`, then `φ` induces a
linear equivalence `H^p(Tot C) ≃ₗ[R] H^p(Tot D)` on total cohomology. -/
noncomputable def vietoris_begle_morphism_iso {R : Type u} [Ring R]
    {C D : CochainBicomplex R} (φ : CochainBicomplexHom C D)
    (hC : C.ExactPositiveColumns) (hD : D.ExactPositiveColumns)
    (p : ℕ) (hφ : Function.Bijective (φ.toH0vHom.mapCohomology p)) :
    C.totComplex.cohomology p ≃ₗ[R] D.totComplex.cohomology p :=
  (C.edgeCohomologyEquiv hC p).symm.trans
    ((LinearEquiv.ofBijective (φ.toH0vHom.mapCohomology p) hφ).trans
      (D.edgeCohomologyEquiv hD p))

/-- **Vietoris-Begle theorem (acyclic resolution form)**:
If `A` is a cochain complex augmented into `C^{•, 0}` via `ε : A^p →ₗ[R] C^{p, 0}` such that
`0 → A^p → C^{p, 0} → C^{p, 1} → ...` is exact for every `p` (i.e., `ε` is a bijection onto
`ker(dv : C^{p, 0} → C^{p, 1})` and `C` has exact positive vertical columns), then
`H^p(A) ≃ₗ[R] H^p(Tot C)` for every `p : ℕ`. -/
noncomputable def vietoris_begle_resolution_iso {R : Type u} [Ring R]
    (A : CochainComplex R) (C : CochainBicomplex R)
    (hC : C.ExactPositiveColumns)
    (ε : ∀ p, A.obj p →ₗ[R] C.obj p 0)
    (hε_comm : ∀ p (a : A.obj p), C.dh p 0 (ε p a) = ε (p + 1) (A.d p a))
    (hε_dv : ∀ p (a : A.obj p), C.dv p 0 (ε p a) = 0)
    (hε_bij : ∀ p, Function.Bijective (fun a : A.obj p => (⟨ε p a, hε_dv p a⟩ : C.h0vObj p)))
    (p : ℕ) :
    A.cohomology p ≃ₗ[R] C.totComplex.cohomology p := by
  let ψ : CochainComplex.Hom A C.h0vComplex :=
    { f := fun p =>
        { toFun := fun a => ⟨ε p a, hε_dv p a⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      comm := fun p a => Subtype.ext (hε_comm p a) }
  have hψ_bij : Function.Bijective (ψ.mapCohomology p) := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [← sub_eq_zero] at hab ⊢
      rw [← map_sub] at hab
      rw [← Submodule.Quotient.mk_sub] at hab ⊢
      rw [CochainComplex.Hom.mapCohomology_mk, Submodule.Quotient.mk_eq_zero] at hab
      rw [Submodule.Quotient.mk_eq_zero]
      cases p with
      | zero =>
        have h0 : (⟨ε 0 (z - z').1, hε_dv 0 (z - z').1⟩ : C.h0vObj 0) =
            ⟨ε 0 0, hε_dv 0 0⟩ := by
          apply Subtype.ext
          have := congrArg Subtype.val (congrArg Subtype.val hab)
          dsimp only [ψ, CochainComplex.Hom.mapCocycles] at this
          change ε 0 (z - z').1 = 0 at this
          change ε 0 (z - z').1 = ε 0 0
          rw [this, map_zero]
        exact Subtype.ext ((hε_bij 0).1 h0)
      | succ k =>
        obtain ⟨u, hu⟩ := hab
        obtain ⟨a, ha⟩ := (hε_bij k).2 u
        refine ⟨a, (hε_bij (k + 1)).1 ?_⟩
        apply Subtype.ext
        change ε (k + 1) (A.d k a) = ε (k + 1) (z - z').1
        rw [← hε_comm, show ε k a = u.1 from congrArg Subtype.val ha]
        exact congrArg Subtype.val hu
    · intro b
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨a, ha⟩ := (hε_bij p).2 w
      have ha_cocycle : A.d p a = 0 := by
        apply (hε_bij (p + 1)).1
        apply Subtype.ext
        change ε (p + 1) (A.d p a) = ε (p + 1) 0
        rw [← hε_comm, map_zero, show ε p a = w.1 from congrArg Subtype.val ha]
        exact congrArg Subtype.val hw
      refine ⟨Submodule.Quotient.mk ⟨a, ha_cocycle⟩, ?_⟩
      rw [CochainComplex.Hom.mapCohomology_mk]
      congr 1
      exact Subtype.ext ha
  exact (LinearEquiv.ofBijective (ψ.mapCohomology p) hψ_bij).trans (C.edgeCohomologyEquiv hC p)

end VietorisBegle
