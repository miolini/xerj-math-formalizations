/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Pi

/-!
# Leray's Theorem (Weil Bicomplex Theorem)

This file formalizes Leray's theorem on acyclic covers in its general algebraic form
(the Weil bicomplex theorem) for a first-quadrant double complex `C^{p, q}` of `R`-modules:

* `LerayAcyclicCover.FirstQuadrantBicomplex`: a first-quadrant double complex of `R`-modules
  with commuting horizontal differentials `d_h : C^{p, q} ⟶ C^{p+1, q}` and vertical
  differentials `d_v : C^{p, q} ⟶ C^{p, q+1}`.
* `LerayAcyclicCover.FirstQuadrantBicomplex.kerDv0`: the horizontal cochain complex
  `ker(d_v^0 : C^{•, 0} → C^{•, 1})` (modeling Čech cochains `Č^•(U, F)` of a cover).
* `LerayAcyclicCover.FirstQuadrantBicomplex.kerDh0`: the vertical cochain complex
  `ker(d_h^0 : C^{0, •} → C^{1, •})` (modeling global sections `I^•(X)` of an acyclic resolution).
* `LerayAcyclicCover.FirstQuadrantBicomplex.totComplex`: the total cochain complex
  `Tot(C)^n = ∏_{p+q=n} C^{p, q}`.
* `LerayAcyclicCover.FirstQuadrantBicomplex.quasiIso_inclH`: when positive columns are exact,
  `ker(d_v^0) ⟶ Tot(C)` is a quasi-isomorphism.
* `LerayAcyclicCover.FirstQuadrantBicomplex.quasiIso_inclV`: when positive rows are exact,
  `ker(d_h^0) ⟶ Tot(C)` is a quasi-isomorphism.
* `LerayAcyclicCover.FirstQuadrantBicomplex.lerayIso` / `lerayEquiv`: when both positive rows
  and positive columns are exact, `H^n(ker d_v^0) ≅ H^n(Tot C) ≅ H^n(ker d_h^0)`.
-/

@[expose] public section

open CategoryTheory Limits

namespace LerayAcyclicCover

universe u v

variable {R : Type u} [CommRing R]

/-- A first-quadrant bicomplex of `R`-modules indexed by `(p, q) : ℕ × ℕ` with commuting
horizontal differentials `dh` and vertical differentials `dv`. -/
structure FirstQuadrantBicomplex (R : Type u) [CommRing R] where
  /-- The `(p, q)`-term `C^{p, q}` of the bicomplex. -/
  C : ℕ → ℕ → ModuleCat.{v} R
  /-- Horizontal differential `C^{p, q} ⟶ C^{p + 1, q}`. -/
  dh : ∀ p q, C p q ⟶ C (p + 1) q
  /-- Vertical differential `C^{p, q} ⟶ C^{p, q + 1}`. -/
  dv : ∀ p q, C p q ⟶ C p (q + 1)
  /-- `dh ∘ dh = 0`. -/
  dh_comp_dh : ∀ p q, dh p q ≫ dh (p + 1) q = 0
  /-- `dv ∘ dv = 0`. -/
  dv_comp_dv : ∀ p q, dv p q ≫ dv p (q + 1) = 0
  /-- Horizontal and vertical differentials commute: `dh ≫ dv = dv ≫ dh`. -/
  comm : ∀ p q, dh p q ≫ dv (p + 1) q = dv p q ≫ dh p (q + 1)

namespace FirstQuadrantBicomplex

variable (B : FirstQuadrantBicomplex.{u, v} R)

@[simp]
lemma dh_dh (p q : ℕ) (x : B.C p q) : B.dh (p + 1) q (B.dh p q x) = 0 := by
  have h := ModuleCat.hom_ext_iff.mp (B.dh_comp_dh p q)
  exact congrArg (fun f => f x) h

@[simp]
lemma dv_dv (p q : ℕ) (x : B.C p q) : B.dv p (q + 1) (B.dv p q x) = 0 := by
  have h := ModuleCat.hom_ext_iff.mp (B.dv_comp_dv p q)
  exact congrArg (fun f => f x) h

@[simp]
lemma dv_dh (p q : ℕ) (x : B.C p q) :
    B.dv (p + 1) q (B.dh p q x) = B.dh p (q + 1) (B.dv p q x) := by
  have h := ModuleCat.hom_ext_iff.mp (B.comm p q)
  exact congrArg (fun f => f x) h

/-- Exactness of positive columns: for every `p` and `q`, every vertical cocycle in `C^{p, q+1}`
is a vertical coboundary from `C^{p, q}`. -/
def ExactColumns (B : FirstQuadrantBicomplex.{u, v} R) : Prop :=
  ∀ (p q : ℕ) (x : B.C p (q + 1)), B.dv p (q + 1) x = 0 → ∃ y : B.C p q, B.dv p q y = x

/-- Exactness of positive rows: for every `p` and `q`, every horizontal cocycle in `C^{p+1, q}`
is a horizontal coboundary from `C^{p, q}`. -/
def ExactRows (B : FirstQuadrantBicomplex.{u, v} R) : Prop :=
  ∀ (p q : ℕ) (x : B.C (p + 1) q), B.dh (p + 1) q x = 0 → ∃ y : B.C p q, B.dh p q y = x

/-- The transposed first-quadrant bicomplex obtained by swapping horizontal and vertical
directions. -/
def flip (B : FirstQuadrantBicomplex.{u, v} R) : FirstQuadrantBicomplex.{u, v} R where
  C p q := B.C q p
  dh p q := B.dv q p
  dv p q := B.dh q p
  dh_comp_dh p q := B.dv_comp_dv q p
  dv_comp_dv p q := B.dh_comp_dh q p
  comm p q := (B.comm q p).symm

lemma exactColumns_flip_iff : B.flip.ExactColumns ↔ B.ExactRows :=
  ⟨fun h p q x hx => h q p x hx, fun h p q x hx => h q p x hx⟩

lemma exactRows_flip_iff : B.flip.ExactRows ↔ B.ExactColumns :=
  ⟨fun h p q x hx => h q p x hx, fun h p q x hx => h q p x hx⟩

/-- The horizontal cochain complex `ker(d_v^0 : C^{•, 0} → C^{•, 1})`. -/
def kerDv0 : CochainComplex (ModuleCat.{v} R) ℕ where
  X p := ModuleCat.of R (LinearMap.ker (B.dv p 0).hom)
  d i j :=
    if h : i + 1 = j then
      (ModuleCat.ofHom
        { toFun := fun (x : LinearMap.ker (B.dv i 0).hom) =>
            (⟨B.dh i 0 x.1, by
              rw [LinearMap.mem_ker]
              change B.dv (i + 1) 0 (B.dh i 0 x.1) = 0
              rw [B.dv_dh, LinearMap.mem_ker.mp x.2, map_zero]⟩ :
              LinearMap.ker (B.dv (i + 1) 0).hom)
          map_add' := fun x y => by ext; simp
          map_smul' := fun c x => by ext; simp } :
          ModuleCat.of R (LinearMap.ker (B.dv i 0).hom) ⟶
            ModuleCat.of R (LinearMap.ker (B.dv (i + 1) 0).hom)) ≫
        eqToHom (by subst h; rfl)
    else 0
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    simp [hij]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst hij hjk
    ext x
    simp

@[simp]
lemma kerDv0_d_succ (i : ℕ) (x : B.kerDv0.X i) :
    (B.kerDv0.d i (i + 1) x).1 = B.dh i 0 x.1 := by
  dsimp [kerDv0]
  split_ifs with h
  · simp only [ModuleCat.hom_comp, ModuleCat.hom_id]
    rfl
  · contradiction

/-- The vertical cochain complex `ker(d_h^0 : C^{0, •} → C^{1, •})`. -/
def kerDh0 : CochainComplex (ModuleCat.{v} R) ℕ :=
  B.flip.kerDv0

/-- The degree-`n` object of the total complex: `∏_{p+q=n} C^{p, q}`. -/
def totObj (n : ℕ) : ModuleCat.{v} R :=
  ModuleCat.of R (∀ x : { x : ℕ × ℕ // x.1 + x.2 = n }, B.C x.1.1 x.1.2)

/-- Elementwise total differential `Tot(C)^n → Tot(C)^{n+1}`, given by
`(dTot f)_{p, q} = d_h(f_{p-1, q}) + (-1)^p d_v(f_{p, q-1})`. -/
def dTotFun (n : ℕ) (f : B.totObj n) :
    ∀ x : { x : ℕ × ℕ // x.1 + x.2 = n + 1 }, B.C x.1.1 x.1.2
  | ⟨(p, q), hpq⟩ =>
    (match p, hpq with
    | 0, _ => 0
    | p' + 1, hpq => B.dh p' q (f ⟨(p', q), by omega⟩)) +
    (match q, hpq with
    | 0, _ => 0
    | q' + 1, hpq => ((-1 : R) ^ p) • B.dv p q' (f ⟨(p, q'), by omega⟩))

/-- The total differential `totObj n ⟶ totObj (n + 1)`. -/
def dTot (n : ℕ) : B.totObj n ⟶ B.totObj (n + 1) :=
  ModuleCat.ofHom
    { toFun := B.dTotFun n
      map_add' := fun f g => by
        funext ⟨⟨p, q⟩, hpq⟩
        rcases p with _ | p' <;> rcases q with _ | q' <;>
          simp [dTotFun, map_add, smul_add, add_add_add_comm]
      map_smul' := fun c f => by
        funext ⟨⟨p, q⟩, hpq⟩
        rcases p with _ | p' <;> rcases q with _ | q' <;>
          simp [dTotFun, map_smul, smul_add, smul_comm c ((-1 : R) ^ _)] }

@[simp]
lemma dTot_apply_zero_succ (n : ℕ) (f : B.totObj n) (q : ℕ) (hq : 0 + (q + 1) = n + 1) :
    B.dTot n f ⟨(0, q + 1), hq⟩ = B.dv 0 q (f ⟨(0, q), by omega⟩) := by
  change B.dTotFun n f ⟨(0, q + 1), hq⟩ = _
  simp [dTotFun]

@[simp]
lemma dTot_apply_succ_zero (n : ℕ) (f : B.totObj n) (p : ℕ) (hp : p + 1 + 0 = n + 1) :
    B.dTot n f ⟨(p + 1, 0), hp⟩ = B.dh p 0 (f ⟨(p, 0), by omega⟩) := by
  change B.dTotFun n f ⟨(p + 1, 0), hp⟩ = _
  simp [dTotFun]

@[simp]
lemma dTot_apply_succ_succ (n : ℕ) (f : B.totObj n) (p q : ℕ)
    (hpq : (p + 1) + (q + 1) = n + 1) :
    B.dTot n f ⟨(p + 1, q + 1), hpq⟩ =
      B.dh p (q + 1) (f ⟨(p, q + 1), by omega⟩) +
        ((-1 : R) ^ (p + 1)) • B.dv (p + 1) q (f ⟨(p + 1, q), by omega⟩) := by
  change B.dTotFun n f ⟨(p + 1, q + 1), hpq⟩ = _
  simp [dTotFun]

lemma dTot_dTot (n : ℕ) (f : B.totObj n) : B.dTot (n + 1) (B.dTot n f) = 0 := by
  funext ⟨⟨p, q⟩, hpq⟩
  change B.dTot (n + 1) (B.dTot n f) ⟨(p, q), hpq⟩ = 0
  rcases p with _ | p'
  · rcases q with _ | q'
    · omega
    · rcases q' with _ | q''
      · omega
      · simp [B.dv_dv]
  · rcases q with _ | q'
    · rcases p' with _ | p''
      · omega
      · simp [B.dh_dh]
    · rcases p' with _ | p'' <;> rcases q' with _ | q''
      · simp [B.dv_dh, pow_succ]
      · simp [B.dv_dh, B.dv_dv, pow_succ]
      · simp [B.dh_dh, B.dv_dh, pow_succ]
      · simp only [dTot_apply_succ_succ, map_add, map_smul, B.dh_dh, B.dv_dv, B.dv_dh,
          smul_zero, zero_add, add_zero]
        have h0 : (-1 : R) ^ (p'' + 1) + (-1 : R) ^ (p'' + 1 + 1) = 0 := by
          rw [pow_succ]; ring
        rw [← add_smul, h0, zero_smul]

/-- The total cochain complex `Tot(C)` of the first-quadrant bicomplex `B`. -/
def totComplex : CochainComplex (ModuleCat.{v} R) ℕ where
  X := B.totObj
  d i j := if h : i + 1 = j then B.dTot i ≫ eqToHom (by subst h; rfl) else 0
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    simp [hij]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst hij hjk
    ext f
    simp [B.dTot_dTot]

@[simp]
lemma totComplex_d_succ_eq (n : ℕ) :
    B.totComplex.d n (n + 1) = B.dTot n := by
  dsimp [totComplex]
  split_ifs
  · simp
  · contradiction

@[simp]
lemma totComplex_d_succ (n : ℕ) (f : B.totComplex.X n) :
    B.totComplex.d n (n + 1) f = B.dTot n f := by
  rw [totComplex_d_succ_eq]
  rfl

/-- Elementwise map for `inclH : ker(d_v^0) ⟶ Tot(C)`. -/
def inclHFun (n : ℕ) (x : B.kerDv0.X n) :
    ∀ y : { y : ℕ × ℕ // y.1 + y.2 = n }, B.C y.1.1 y.1.2
  | ⟨(p, 0), hp⟩ => (by omega : p = n) ▸ x.1
  | ⟨(_, _ + 1), _⟩ => 0

lemma inclHFun_add (n : ℕ) (x y : B.kerDv0.X n) :
    B.inclHFun n (x + y) = B.inclHFun n x + B.inclHFun n y := by
  funext ⟨⟨p, q⟩, hpq⟩
  rcases q with _ | q'
  · have hp : p = n := by omega
    subst hp
    rfl
  · simp [inclHFun]

lemma inclHFun_smul (n : ℕ) (c : R) (x : B.kerDv0.X n) :
    B.inclHFun n (c • x) = c • B.inclHFun n x := by
  funext ⟨⟨p, q⟩, hpq⟩
  rcases q with _ | q'
  · have hp : p = n := by omega
    subst hp
    rfl
  · simp [inclHFun]

/-- The canonical inclusion `ker(d_v^0) ⟶ Tot(C)` placing `ker(d_v^0)^n` at `(n, 0)`. -/
def inclH : B.kerDv0 ⟶ B.totComplex where
  f n := ModuleCat.ofHom
    { toFun := B.inclHFun n
      map_add' := B.inclHFun_add n
      map_smul' := B.inclHFun_smul n }
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    ext x
    funext ⟨⟨p, q⟩, hpq⟩
    change (B.totComplex.d i (i + 1)) (B.inclHFun i x) ⟨(p, q), hpq⟩ =
      B.inclHFun (i + 1) (B.kerDv0.d i (i + 1) x) ⟨(p, q), hpq⟩
    rw [totComplex_d_succ_eq]
    let y : B.totObj i := B.inclHFun i x
    change B.dTot i y ⟨(p, q), hpq⟩ =
      B.inclHFun (i + 1) (B.kerDv0.d i (i + 1) x) ⟨(p, q), hpq⟩
    rcases q with _ | q'
    · rcases p with _ | p'
      · omega
      · rw [dTot_apply_succ_zero]
        have hp : p' = i := by omega
        subst hp
        simp [y, inclHFun, kerDv0]
        rfl
    · rcases p with _ | p'
      · rw [dTot_apply_zero_succ]
        have hq : q' = i := by omega
        subst hq
        rcases q' with _ | i'
        · have hx : B.dv 0 0 x.1 = 0 := LinearMap.mem_ker.mp x.2
          simp [y, inclHFun, hx]
        · simp [y, inclHFun]
      · rw [dTot_apply_succ_succ]
        rcases q' with _ | q''
        · have hp : p' + 1 = i := by omega
          subst hp
          have hx : B.dv (p' + 1) 0 x.1 = 0 := LinearMap.mem_ker.mp x.2
          simp [y, inclHFun, hx]
        · simp [y, inclHFun]

/-- The canonical isomorphism `Tot(B) ≅ Tot(B.flip)` given by `(f^flip)_{q, p} = (-1)^{pq} f_{p, q}`. -/
def flipTotIso : B.totComplex ≅ B.flip.totComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := ModuleCat.ofHom
          { toFun := fun f ⟨⟨q, p⟩, _⟩ => ((-1 : R) ^ (p * q)) • f ⟨(p, q), by omega⟩
            map_add' := fun f g => by funext ⟨⟨q, p⟩, _⟩; exact smul_add _ _ _
            map_smul' := fun c f => by
              funext ⟨⟨q, p⟩, _⟩
              change ((-1 : R) ^ (p * q)) • (c • f ⟨(p, q), by omega⟩) =
                c • (((-1 : R) ^ (p * q)) • f ⟨(p, q), by omega⟩)
              rw [← mul_smul, mul_comm, mul_smul] }
        inv := ModuleCat.ofHom
          { toFun := fun g ⟨⟨p, q⟩, _⟩ => ((-1 : R) ^ (p * q)) • g ⟨(q, p), by omega⟩
            map_add' := fun f g => by funext ⟨⟨p, q⟩, _⟩; exact smul_add _ _ _
            map_smul' := fun c f => by
              funext ⟨⟨p, q⟩, _⟩
              change ((-1 : R) ^ (p * q)) • (c • f ⟨(q, p), by omega⟩) =
                c • (((-1 : R) ^ (p * q)) • f ⟨(q, p), by omega⟩)
              rw [← mul_smul, mul_comm, mul_smul] }
        hom_inv_id := by
          ext f
          funext ⟨⟨p, q⟩, hpq⟩
          change ((-1 : R) ^ (p * q)) • (((-1 : R) ^ (p * q)) • f ⟨(p, q), hpq⟩) = f ⟨(p, q), hpq⟩
          rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
        inv_hom_id := by
          ext g
          funext ⟨⟨q, p⟩, hqp⟩
          change ((-1 : R) ^ (p * q)) • (((-1 : R) ^ (p * q)) • g ⟨(q, p), hqp⟩) = g ⟨(q, p), hqp⟩
          rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] })
    (by
      intro i j hij
      change i + 1 = j at hij
      subst hij
      ext f
      funext ⟨⟨q, p⟩, hqp⟩
      rw [totComplex_d_succ_eq, totComplex_d_succ_eq]
      let g : B.totObj i := f
      let g' : B.flip.totObj i := fun ⟨⟨q', p'⟩, _⟩ =>
        ((-1 : R) ^ (p' * q')) • g ⟨(p', q'), by omega⟩
      change B.flip.dTot i g' ⟨(q, p), hqp⟩ =
        ((-1 : R) ^ (p * q)) • B.dTot i g ⟨(p, q), by omega⟩
      rcases q with _ | q' <;> rcases p with _ | p'
      · omega
      · rw [dTot_apply_zero_succ, dTot_apply_succ_zero]
        simp [g', flip]
        rfl
      · rw [dTot_apply_succ_zero, dTot_apply_zero_succ]
        simp [g', flip]
        rfl
      · rw [dTot_apply_succ_succ, dTot_apply_succ_succ]
        change (B.dv (p' + 1) q') (((-1 : R) ^ ((p' + 1) * q')) • g ⟨(p' + 1, q'), by omega⟩) +
            ((-1 : R) ^ (q' + 1)) • (B.dh p' (q' + 1))
              (((-1 : R) ^ (p' * (q' + 1))) • g ⟨(p', q' + 1), by omega⟩) =
          ((-1 : R) ^ ((p' + 1) * (q' + 1))) •
            ((B.dh p' (q' + 1)) (g ⟨(p', q' + 1), by omega⟩) +
              ((-1 : R) ^ (p' + 1)) • (B.dv (p' + 1) q') (g ⟨(p' + 1, q'), by omega⟩))
        rw [smul_add, map_smul, map_smul, ← mul_smul, ← mul_smul]
        have h1 : (-1 : R) ^ ((p' + 1) * (q' + 1)) * (-1 : R) ^ (p' + 1) =
            (-1 : R) ^ ((p' + 1) * q') := by
          rw [← pow_add]
          have hpow : (-1 : R) ^ ((p' + 1) * 2) = 1 := by
            rw [mul_comm, pow_mul, neg_one_sq, one_pow]
          have : (p' + 1) * (q' + 1) + (p' + 1) = (p' + 1) * q' + (p' + 1) * 2 := by ring
          rw [this, pow_add, hpow, mul_one]
        have h2 : (-1 : R) ^ (q' + 1) * (-1 : R) ^ (p' * (q' + 1)) =
            (-1 : R) ^ ((p' + 1) * (q' + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [h1, h2]
        exact add_comm _ _)

/-- The canonical inclusion `ker(d_h^0) ⟶ Tot(C)` placing `ker(d_h^0)^n` at `(0, n)`. -/
def inclV : B.kerDh0 ⟶ B.totComplex :=
  B.flip.inclH ≫ B.flipTotIso.inv

/-- An element of `totObj n` supported at a single bidegree `(p₀, q₀)` with `p₀ + q₀ = n`. -/
def singleTot (n p₀ q₀ : ℕ) (h₀ : p₀ + q₀ = n) (y : B.C p₀ q₀) : B.totObj n :=
  fun ⟨⟨p, q⟩, hpq⟩ =>
    if hp : p = p₀ then
      if hq : q = q₀ then by subst hp; subst hq; exact y else 0
    else 0

@[simp]
lemma singleTot_self (n p₀ q₀ : ℕ) (h₀ : p₀ + q₀ = n) (y : B.C p₀ q₀) :
    B.singleTot n p₀ q₀ h₀ y ⟨(p₀, q₀), h₀⟩ = y := by
  simp [singleTot]

lemma singleTot_ne (n p₀ q₀ : ℕ) (h₀ : p₀ + q₀ = n) (y : B.C p₀ q₀)
    (p q : ℕ) (hpq : p + q = n) (hne : p ≠ p₀ ∨ q ≠ q₀) :
    B.singleTot n p₀ q₀ h₀ y ⟨(p, q), hpq⟩ = 0 := by
  rcases hne with hne | hne
  · simp [singleTot, hne]
  · simp [singleTot, hne]

lemma dTot_singleTot_lt (m k q₀ : ℕ) (hk : k + q₀ = m) (y : B.C k q₀)
    (p q : ℕ) (hpq : p + q = m + 1) (hplt : p < k) :
    B.dTot m (B.singleTot m k q₀ hk y) ⟨(p, q), hpq⟩ = 0 := by
  rcases p with _ | p'
  · rcases q with _ | q'
    · omega
    · rw [dTot_apply_zero_succ]
      rw [B.singleTot_ne m k q₀ hk y 0 q' (by omega) (Or.inl (by omega)), map_zero]
  · rcases q with _ | q'
    · rw [dTot_apply_succ_zero]
      rw [B.singleTot_ne m k q₀ hk y p' 0 (by omega) (Or.inl (by omega)), map_zero]
    · rw [dTot_apply_succ_succ]
      rw [B.singleTot_ne m k q₀ hk y p' (q' + 1) (by omega) (Or.inl (by omega))]
      rw [B.singleTot_ne m k q₀ hk y (p' + 1) q' (by omega) (Or.inl (by omega))]
      simp

lemma dTot_singleTot_at_succ (m k q₀ : ℕ) (hk : k + (q₀ + 1) = m + 1) (y : B.C k q₀)
    (hkm : k + q₀ = m) :
    B.dTot m (B.singleTot m k q₀ hkm ((-1 : R) ^ k • y)) ⟨(k, q₀ + 1), hk⟩ = B.dv k q₀ y := by
  rcases k with _ | k'
  · rw [dTot_apply_zero_succ, singleTot_self]
    simp
  · rw [dTot_apply_succ_succ]
    rw [B.singleTot_ne m (k' + 1) q₀ hkm _ k' (q₀ + 1) (by omega) (Or.inl (by omega))]
    rw [singleTot_self, map_zero, zero_add, map_smul, ← mul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]

/-- Staircase adjustment for surjectivity in positive degree `m + 1`:
any cocycle `z` in `Tot(C)^{m+1}` is cohomologous to `inclH x` for some cocycle `x` in `ker(d_v^0)^{m+1}`. -/
lemma surj_staircase (hcol : B.ExactColumns) (m : ℕ) (z : B.totObj (m + 1))
    (hz : B.dTot (m + 1) z = 0) :
    ∃ (w : B.totObj m) (x : B.kerDv0.X (m + 1)),
      B.kerDv0.d (m + 1) (m + 2) x = 0 ∧
        z - (show B.totObj (m + 1) from B.inclHFun (m + 1) x) = B.dTot m w := by
  have hstep : ∀ k : ℕ, k ≤ m + 1 →
      ∃ (z' : B.totObj (m + 1)) (w : B.totObj m),
        B.dTot (m + 1) z' = 0 ∧
        (∀ p q hpq, p < k → z' ⟨(p, q), hpq⟩ = 0) ∧
        z - z' = B.dTot m w := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨z, 0, hz, fun _ _ _ hp => absurd hp (Nat.not_lt_zero _), by simp⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨z', w', hz', hzero, hdiff⟩
      have hkm : k ≤ m := by omega
      have hq_pos : 1 ≤ m + 1 - k := by omega
      obtain ⟨q₀, hq₀⟩ : ∃ q₀, m + 1 - k = q₀ + 1 := ⟨m - k, by omega⟩
      have hkz : B.dv k (q₀ + 1) (z' ⟨(k, q₀ + 1), by omega⟩) = 0 := by
        have hcomp : B.dTot (m + 1) z' ⟨(k, q₀ + 2), by omega⟩ = 0 := by
          rw [hz']; rfl
        rcases k with _ | k'
        · rw [dTot_apply_zero_succ] at hcomp
          exact hcomp
        · rw [dTot_apply_succ_succ, hzero k' (q₀ + 2) (by omega) (Nat.lt_succ_self k'),
            map_zero, zero_add] at hcomp
          have hmul := congrArg (fun a : B.C (k' + 1) (q₀ + 2) => ((-1 : R) ^ (k' + 1)) • a) hcomp
          rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at hmul
          exact hmul
      obtain ⟨y, hy⟩ := hcol k q₀ (z' ⟨(k, q₀ + 1), by omega⟩) hkz
      let u : B.totObj m := B.singleTot m k q₀ (by omega) ((-1 : R) ^ k • y)
      refine ⟨z' - B.dTot m u, w' + u, ?_, ?_, ?_⟩
      · rw [map_sub, hz', B.dTot_dTot, sub_zero]
      · intro p q hpq hplt
        change z' ⟨(p, q), hpq⟩ - B.dTot m u ⟨(p, q), hpq⟩ = 0
        by_cases hpk : p < k
        · rw [hzero p q hpq hpk, B.dTot_singleTot_lt m k q₀ (by omega) _ p q hpq hpk, sub_zero]
        · have hpeq : p = k := by omega
          subst hpeq
          have hqeq : q = q₀ + 1 := by omega
          subst hqeq
          rw [B.dTot_singleTot_at_succ m p q₀ (by omega) y (by omega), hy, sub_self]
      · rw [map_add, ← hdiff]
        abel
  rcases hstep (m + 1) le_rfl with ⟨z', w, hz', hzero, hdiff⟩
  have hker : z' ⟨(m + 1, 0), rfl⟩ ∈ LinearMap.ker (B.dv (m + 1) 0).hom := by
    rw [LinearMap.mem_ker]
    have hcomp : B.dTot (m + 1) z' ⟨(m + 1, 1), by omega⟩ = 0 := by
      rw [hz']; rfl
    rw [dTot_apply_succ_succ, hzero m 1 (by omega) (Nat.lt_succ_self m), map_zero, zero_add] at hcomp
    have hmul := congrArg (fun a : B.C (m + 1) 1 => ((-1 : R) ^ (m + 1)) • a) hcomp
    rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at hmul
    exact hmul
  let x : B.kerDv0.X (m + 1) := ⟨z' ⟨(m + 1, 0), rfl⟩, hker⟩
  have hx_cyc : B.kerDv0.d (m + 1) (m + 2) x = 0 := by
    apply Subtype.ext
    have hcomp : B.dTot (m + 1) z' ⟨(m + 2, 0), rfl⟩ = 0 := by
      rw [hz']; rfl
    rw [dTot_apply_succ_zero] at hcomp
    rw [kerDv0_d_succ]
    exact hcomp
  have hz'_eq : z' = (show B.totObj (m + 1) from B.inclHFun (m + 1) x) := by
    funext ⟨⟨p, q⟩, hpq⟩
    rcases q with _ | q'
    · have hp : p = m + 1 := by omega
      subst hp
      rfl
    · rw [hzero p (q' + 1) hpq (by omega)]
      rfl
  rw [hz'_eq] at hdiff
  exact ⟨w, x, hx_cyc, hdiff⟩

/-- Staircase adjustment for injectivity in degree `m + 1`:
if `inclH x = dTot m w`, then `x` is a coboundary in `ker(d_v^0)`. -/
lemma inj_staircase (hcol : B.ExactColumns) (m : ℕ) (x : B.kerDv0.X (m + 1))
    (w : B.totObj m) (hw : B.dTot m w = B.inclH.f (m + 1) x) :
    ∃ y : B.kerDv0.X m, B.kerDv0.d m (m + 1) y = x := by
  rcases m with _ | r
  · have hker : w ⟨(0, 0), rfl⟩ ∈ LinearMap.ker (B.dv 0 0).hom := by
      rw [LinearMap.mem_ker]
      have hcomp := congrArg (fun f : B.totObj 1 => f ⟨(0, 1), rfl⟩) hw
      rw [dTot_apply_zero_succ] at hcomp
      exact hcomp
    let y₀ : B.kerDv0.X 0 := ⟨w ⟨(0, 0), rfl⟩, hker⟩
    refine ⟨y₀, ?_⟩
    apply Subtype.ext
    have hcomp := congrArg (fun f : B.totObj 1 => f ⟨(1, 0), rfl⟩) hw
    rw [dTot_apply_succ_zero] at hcomp
    rw [kerDv0_d_succ]
    change B.dh 0 0 (w ⟨(0, 0), rfl⟩) = B.inclHFun 1 x ⟨(1, 0), rfl⟩ at hcomp
    exact hcomp
  · have hstep : ∀ k : ℕ, k ≤ r + 1 →
        ∃ w' : B.totObj (r + 1),
          B.dTot (r + 1) w' = B.inclH.f (r + 2) x ∧
          (∀ p q hpq, p < k → w' ⟨(p, q), hpq⟩ = 0) := by
      intro k hk
      induction k with
      | zero => exact ⟨w, hw, fun _ _ _ hp => absurd hp (Nat.not_lt_zero _)⟩
      | succ k ih =>
        rcases ih (Nat.le_of_succ_le hk) with ⟨w', hw', hzero⟩
        obtain ⟨q₀, hq₀⟩ : ∃ q₀, r + 1 - k = q₀ + 1 := ⟨r - k, by omega⟩
        have hkw : B.dv k (q₀ + 1) (w' ⟨(k, q₀ + 1), by omega⟩) = 0 := by
          have hcomp := congrArg (fun f : B.totObj (r + 2) => f ⟨(k, q₀ + 2), by omega⟩) hw'
          have hincl : (B.inclH.f (r + 2) x) ⟨(k, q₀ + 2), by omega⟩ = 0 := rfl
          rw [hincl] at hcomp
          rcases k with _ | k'
          · rw [dTot_apply_zero_succ] at hcomp
            exact hcomp
          · rw [dTot_apply_succ_succ, hzero k' (q₀ + 2) (by omega) (Nat.lt_succ_self k'),
              map_zero, zero_add] at hcomp
            have hmul := congrArg (fun a : B.C (k' + 1) (q₀ + 2) => ((-1 : R) ^ (k' + 1)) • a) hcomp
            rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at hmul
            exact hmul
        obtain ⟨y, hy⟩ := hcol k q₀ (w' ⟨(k, q₀ + 1), by omega⟩) hkw
        let u : B.totObj r := B.singleTot r k q₀ (by omega) ((-1 : R) ^ k • y)
        refine ⟨w' - B.dTot r u, ?_, ?_⟩
        · rw [map_sub, hw', B.dTot_dTot]
          exact sub_zero _
        · intro p q hpq hplt
          change w' ⟨(p, q), hpq⟩ - B.dTot r u ⟨(p, q), hpq⟩ = 0
          by_cases hpk : p < k
          · rw [hzero p q hpq hpk, B.dTot_singleTot_lt r k q₀ (by omega) _ p q hpq hpk, sub_zero]
          · have hpeq : p = k := by omega
            subst hpeq
            have hqeq : q = q₀ + 1 := by omega
            subst hqeq
            rw [B.dTot_singleTot_at_succ r p q₀ (by omega) y (by omega), hy, sub_self]
    rcases hstep (r + 1) le_rfl with ⟨w', hw', hzero⟩
    have hker : w' ⟨(r + 1, 0), rfl⟩ ∈ LinearMap.ker (B.dv (r + 1) 0).hom := by
      rw [LinearMap.mem_ker]
      have hcomp := congrArg (fun f : B.totObj (r + 2) => f ⟨(r + 1, 1), by omega⟩) hw'
      have hincl : (B.inclH.f (r + 2) x) ⟨(r + 1, 1), by omega⟩ = 0 := rfl
      rw [hincl, dTot_apply_succ_succ, hzero r 1 (by omega) (Nat.lt_succ_self r),
        map_zero, zero_add] at hcomp
      have hmul := congrArg (fun a : B.C (r + 1) 1 => ((-1 : R) ^ (r + 1)) • a) hcomp
      rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at hmul
      exact hmul
    let y₀ : B.kerDv0.X (r + 1) := ⟨w' ⟨(r + 1, 0), rfl⟩, hker⟩
    refine ⟨y₀, ?_⟩
    apply Subtype.ext
    have hcomp := congrArg (fun f : B.totObj (r + 2) => f ⟨(r + 2, 0), rfl⟩) hw'
    rw [dTot_apply_succ_zero] at hcomp
    rw [kerDv0_d_succ]
    change B.dh (r + 1) 0 (w' ⟨(r + 1, 0), rfl⟩) = B.inclHFun (r + 2) x ⟨(r + 2, 0), rfl⟩ at hcomp
    exact hcomp

/-- When positive columns of `B` are exact, `inclH : ker(d_v^0) ⟶ Tot(C)` is a
quasi-isomorphism. -/
theorem quasiIso_inclH (hcol : B.ExactColumns) : QuasiIso B.inclH where
  quasiIsoAt n := by
    let Φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) (ComplexShape.up ℕ) n).map
      B.inclH
    let S₁ := B.kerDv0.sc n
    let S₂ := B.totComplex.sc n
    refine ⟨⟨?_⟩⟩
    change IsIso (ShortComplex.homologyMap Φ)
    have hsurj : Function.Surjective (ShortComplex.homologyMap Φ) := by
      intro y
      obtain ⟨⟨z, hz⟩, hy⟩ : ∃ c : LinearMap.ker S₂.g.hom,
          Submodule.Quotient.mk c = S₂.moduleCatHomologyIso.hom y :=
        Submodule.Quotient.mk_surjective _ (S₂.moduleCatHomologyIso.hom y)
      have hy_eq : y = S₂.homologyπ (S₂.moduleCatCyclesIso.inv ⟨z, hz⟩) := by
        apply (ModuleCat.mono_iff_injective S₂.moduleCatHomologyIso.hom).mp inferInstance
        rw [← hy]
        simp
      have hz_d : B.dTot n z = 0 := by
        have hg : S₂.g z = 0 := LinearMap.mem_ker.mp hz
        have hnext : (ComplexShape.up ℕ).next n = n + 1 :=
          (ComplexShape.up ℕ).next_eq' (rfl : n + 1 = n + 1)
        have hd : ∀ {j : ℕ} (hj : j = n + 1) (u : B.totComplex.X n),
            B.totComplex.d n j u = 0 → B.dTot n u = 0 := by
          intro j hj u hu
          subst hj
          rwa [totComplex_d_succ] at hu
        exact hd hnext z hg
      rcases n with _ | m
      · let z₀ : B.totObj 0 := z
        have hz_d0 : B.dTot 0 z₀ = 0 := hz_d
        have hker : z₀ ⟨(0, 0), rfl⟩ ∈ LinearMap.ker (B.dv 0 0).hom := by
          rw [LinearMap.mem_ker]
          have hcomp := congrArg (fun f : B.totObj 1 => f ⟨(0, 1), rfl⟩) hz_d0
          rw [dTot_apply_zero_succ] at hcomp
          exact hcomp
        let x : B.kerDv0.X 0 := ⟨z₀ ⟨(0, 0), rfl⟩, hker⟩
        have hx_cyc : S₁.g x = 0 := by
          have hcomp := congrArg (fun f : B.totObj 1 => f ⟨(1, 0), rfl⟩) hz_d0
          rw [dTot_apply_succ_zero] at hcomp
          have hx0 : B.kerDv0.d 0 1 x = 0 := by
            apply Subtype.ext
            rw [kerDv0_d_succ]
            exact hcomp
          have hnext : (ComplexShape.up ℕ).next 0 = 1 :=
            (ComplexShape.up ℕ).next_eq' (rfl : 0 + 1 = 1)
          have hd : ∀ {j : ℕ} (hj : j = 1), B.kerDv0.d 0 j x = 0 := by
            intro j hj
            subst hj
            exact hx0
          exact hd hnext
        have hzx : z = B.inclH.f 0 x := by
          funext ⟨⟨p, q⟩, hpq⟩
          have hp : p = 0 := by omega
          have hq : q = 0 := by omega
          subst hp; subst hq
          rfl
        refine ⟨S₁.homologyπ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩), ?_⟩
        rw [hy_eq]
        have hnat := congrArg (fun φ => φ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩))
          (ShortComplex.homologyπ_naturality Φ)
        change (ShortComplex.homologyMap Φ)
            (S₁.homologyπ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩)) =
          S₂.homologyπ (ShortComplex.cyclesMap Φ
            (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩)) at hnat
        rw [hnat]
        congr 1
        apply (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
        have hi := congrArg (fun φ => φ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩))
          (ShortComplex.cyclesMap_i Φ)
        have hi1 : S₁.iCycles (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩) = x :=
          congrArg (fun φ => φ ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩) S₁.moduleCatCyclesIso_inv_iCycles
        have hi2 : S₂.iCycles (S₂.moduleCatCyclesIso.inv ⟨z, hz⟩) = z :=
          congrArg (fun φ => φ ⟨z, hz⟩) S₂.moduleCatCyclesIso_inv_iCycles
        change S₂.iCycles (ShortComplex.cyclesMap Φ
            (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩)) =
          Φ.τ₂ (S₁.iCycles (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩)) at hi
        rw [hi, hi1, hi2]
        exact hzx.symm
      · obtain ⟨w, x, hx_cyc, hdiff⟩ := B.surj_staircase hcol m z hz_d
        have hx_ker : S₁.g x = 0 := by
          have hnext : (ComplexShape.up ℕ).next (m + 1) = m + 2 :=
            (ComplexShape.up ℕ).next_eq' (rfl : m + 1 + 1 = m + 2)
          have hd : ∀ {j : ℕ} (hj : j = m + 2), B.kerDv0.d (m + 1) j x = 0 := by
            intro j hj
            subst hj
            exact hx_cyc
          exact hd hnext
        refine ⟨S₁.homologyπ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩), ?_⟩
        rw [hy_eq]
        have hnat := congrArg (fun φ => φ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩))
          (ShortComplex.homologyπ_naturality Φ)
        change (ShortComplex.homologyMap Φ)
            (S₁.homologyπ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩)) =
          S₂.homologyπ (ShortComplex.cyclesMap Φ
            (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩)) at hnat
        rw [hnat]
        apply (ModuleCat.mono_iff_injective S₂.moduleCatHomologyIso.hom).mp inferInstance
        rw [ShortComplex.π_moduleCatCyclesIso_hom_apply, ShortComplex.π_moduleCatCyclesIso_hom_apply]
        have hinv : S₂.moduleCatCyclesIso.hom (S₂.moduleCatCyclesIso.inv ⟨z, hz⟩) = ⟨z, hz⟩ :=
          congrArg (fun φ => φ ⟨z, hz⟩) S₂.moduleCatCyclesIso.inv_hom_id
        rw [hinv]
        apply (Submodule.Quotient.eq _).mpr
        have hprev : (ComplexShape.up ℕ).prev (m + 1) = m :=
          (ComplexShape.up ℕ).prev_eq' (rfl : m + 1 = m + 1)
        have hd_exists : ∀ {i : ℕ} (hi : i = m) (w : B.totObj m),
            ∃ u : B.totComplex.X i, B.totComplex.d i (m + 1) u = B.dTot m w := by
          intro i hi w
          subst hi
          exact ⟨w, B.totComplex_d_succ i w⟩
        obtain ⟨u, hu⟩ := hd_exists hprev w
        refine ⟨-u, ?_⟩
        ext1
        have hval : (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap Φ
            (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩))).1 = B.inclH.f (m + 1) x := by
          have hi := congrArg (fun φ => φ (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩))
            (ShortComplex.cyclesMap_i Φ)
          have hi1 : S₁.iCycles (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩) = x :=
            congrArg (fun φ => φ ⟨x, LinearMap.mem_ker.mpr hx_ker⟩) S₁.moduleCatCyclesIso_inv_iCycles
          have hi2 : (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap Φ
              (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩))).1 =
              S₂.iCycles (ShortComplex.cyclesMap Φ
                (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩)) :=
            congrArg (fun φ => φ (ShortComplex.cyclesMap Φ
              (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩))) S₂.moduleCatCyclesIso_hom_i
          change S₂.iCycles (ShortComplex.cyclesMap Φ
              (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩)) =
            Φ.τ₂ (S₁.iCycles (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩)) at hi
          rw [hi2, hi, hi1]
          rfl
        change S₂.f (-u) = (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap Φ
          (S₁.moduleCatCyclesIso.inv ⟨x, LinearMap.mem_ker.mpr hx_ker⟩))).1 - z
        rw [hval]
        let z_tot : B.totObj (m + 1) := z
        let incl_tot : B.totObj (m + 1) := B.inclHFun (m + 1) x
        change B.totComplex.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) (-u) = incl_tot - z_tot
        rw [map_neg, hu, ← hdiff]
        change -(z_tot - incl_tot) = incl_tot - z_tot
        exact neg_sub z_tot incl_tot
    have hinj : Function.Injective (ShortComplex.homologyMap Φ) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨⟨x, hx⟩, hax⟩ : ∃ c : LinearMap.ker S₁.g.hom,
          Submodule.Quotient.mk c = S₁.moduleCatHomologyIso.hom a :=
        Submodule.Quotient.mk_surjective _ (S₁.moduleCatHomologyIso.hom a)
      have ha_eq : a = S₁.homologyπ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩) := by
        apply (ModuleCat.mono_iff_injective S₁.moduleCatHomologyIso.hom).mp inferInstance
        rw [← hax]
        simp
      rw [ha_eq] at ha
      have hnat := congrArg (fun φ => φ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩))
        (ShortComplex.homologyπ_naturality Φ)
      change (ShortComplex.homologyMap Φ) (S₁.homologyπ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩)) =
        S₂.homologyπ (ShortComplex.cyclesMap Φ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩)) at hnat
      rw [hnat] at ha
      have hq0 := congrArg S₂.moduleCatHomologyIso.hom ha
      rw [map_zero, ShortComplex.π_moduleCatCyclesIso_hom_apply] at hq0
      obtain ⟨w0, hw0⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq0
      have hval : (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap Φ
          (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩))).1 = B.inclH.f n x := by
        have hi := congrArg (fun φ => φ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩))
          (ShortComplex.cyclesMap_i Φ)
        have hi1 : S₁.iCycles (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩) = x :=
          congrArg (fun φ => φ ⟨x, hx⟩) S₁.moduleCatCyclesIso_inv_iCycles
        have hi2 : (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap Φ
            (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩))).1 =
            S₂.iCycles (ShortComplex.cyclesMap Φ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩)) :=
          congrArg (fun φ => φ (ShortComplex.cyclesMap Φ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩)))
            S₂.moduleCatCyclesIso_hom_i
        change S₂.iCycles (ShortComplex.cyclesMap Φ (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩)) =
          Φ.τ₂ (S₁.iCycles (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩)) at hi
        rw [hi2, hi, hi1]
        rfl
      have hw0' : S₂.f w0 = B.inclH.f n x := by
        have := congrArg Subtype.val hw0
        simpa [ShortComplex.moduleCatToCycles, hval] using this
      rcases n with _ | m
      · have hsf0 : S₂.f w0 = 0 := by
          have hrel : ¬ (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
            intro h
            change (ComplexShape.up ℕ).prev 0 + 1 = 0 at h
            omega
          dsimp [S₂, HomologicalComplex.sc]
          rw [B.totComplex.shape _ _ hrel]
          rfl
        rw [hsf0] at hw0'
        have hx0 : x = 0 := by
          apply Subtype.ext
          have hcomp := congrArg (fun f : B.totObj 0 => f ⟨(0, 0), rfl⟩) hw0'.symm
          change B.inclHFun 0 x ⟨(0, 0), rfl⟩ = 0 at hcomp
          exact hcomp
        subst hx0
        rw [ha_eq]
        apply (ModuleCat.mono_iff_injective S₁.moduleCatHomologyIso.hom).mp inferInstance
        simp
        exact ⟨0, rfl⟩
      · have hprev : (ComplexShape.up ℕ).prev (m + 1) = m :=
          (ComplexShape.up ℕ).prev_eq' (rfl : m + 1 = m + 1)
        have hd_tot : ∀ {i : ℕ} (hi : i = m) (u : B.totComplex.X i),
            ∃ w : B.totObj m, B.totComplex.d i (m + 1) u = B.dTot m w := by
          intro i hi u
          subst hi
          exact ⟨u, B.totComplex_d_succ i u⟩
        obtain ⟨w, hw_sf⟩ := hd_tot hprev w0
        have hw_d : B.dTot m w = B.inclH.f (m + 1) x := hw_sf.symm.trans hw0'
        obtain ⟨y, hy⟩ := B.inj_staircase hcol m x w hw_d
        rw [ha_eq]
        apply (ModuleCat.mono_iff_injective S₁.moduleCatHomologyIso.hom).mp inferInstance
        rw [map_zero, ShortComplex.π_moduleCatCyclesIso_hom_apply]
        have hinv : S₁.moduleCatCyclesIso.hom (S₁.moduleCatCyclesIso.inv ⟨x, hx⟩) = ⟨x, hx⟩ :=
          congrArg (fun φ => φ ⟨x, hx⟩) S₁.moduleCatCyclesIso.inv_hom_id
        rw [hinv]
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        have hd_ker : ∀ {i : ℕ} (hi : i = m) (y : B.kerDv0.X m),
            ∃ y' : B.kerDv0.X i, B.kerDv0.d i (m + 1) y' = B.kerDv0.d m (m + 1) y := by
          intro i hi y
          subst hi
          exact ⟨y, rfl⟩
        obtain ⟨y', hy'⟩ := hd_ker hprev y
        refine ⟨y', ?_⟩
        ext1
        exact hy'.trans hy
    let e := LinearEquiv.ofBijective (ShortComplex.homologyMap Φ).hom ⟨hinj, hsurj⟩
    exact ⟨⟨ModuleCat.ofHom e.symm.toLinearMap,
      ModuleCat.hom_ext (LinearMap.ext fun a => e.left_inv a),
      ModuleCat.hom_ext (LinearMap.ext fun b => e.right_inv b)⟩⟩

private lemma quasiIso_comp_of {C : Type*} [Category C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} {K L M : HomologicalComplex C c}
    (φ : K ⟶ L) (φ' : L ⟶ M) [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    [∀ i, M.HasHomology i] (hφ : QuasiIso φ) (hφ' : QuasiIso φ') :
    QuasiIso (φ ≫ φ') :=
  quasiIso_comp φ φ'

/-- When positive rows of `B` are exact, `inclV : ker(d_h^0) ⟶ Tot(C)` is a
quasi-isomorphism. -/
theorem quasiIso_inclV (hrow : B.ExactRows) : QuasiIso B.inclV := by
  unfold inclV
  exact quasiIso_comp_of B.flip.inclH B.flipTotIso.inv
    (B.flip.quasiIso_inclH (B.exactColumns_flip_iff.mpr hrow)) inferInstance

/-- Canonical cohomology isomorphism `H^n(ker d_v^0) ≅ H^n(Tot C)` when positive columns are
exact. -/
noncomputable def lerayTotalIsoOfExactColumns (hcol : B.ExactColumns) (n : ℕ) :
    B.kerDv0.homology n ≅ B.totComplex.homology n :=
  @asIso _ _ _ _ ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℕ) n).map
    B.inclH) ((B.quasiIso_inclH hcol).quasiIsoAt n).1.1

/-- Canonical cohomology isomorphism `H^n(ker d_h^0) ≅ H^n(Tot C)` when positive rows are
exact. -/
noncomputable def lerayTotalIsoOfExactRows (hrow : B.ExactRows) (n : ℕ) :
    B.kerDh0.homology n ≅ B.totComplex.homology n :=
  @asIso _ _ _ _ ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℕ) n).map
    B.inclV) ((B.quasiIso_inclV hrow).quasiIsoAt n).1.1

/-- **Leray's Theorem (Weil Bicomplex Theorem)**:
for a first-quadrant bicomplex `B` of `R`-modules with exact positive columns and exact positive
rows, there is a canonical isomorphism `H^n(ker d_v^0) ≅ H^n(ker d_h^0)` factoring through
`H^n(Tot B)`. -/
noncomputable def lerayIso (hcol : B.ExactColumns) (hrow : B.ExactRows) (n : ℕ) :
    B.kerDv0.homology n ≅ B.kerDh0.homology n :=
  (B.lerayTotalIsoOfExactColumns hcol n) ≪≫ (B.lerayTotalIsoOfExactRows hrow n).symm

/-- Linear-equivalence form of **Leray's Theorem**:
`H^n(ker d_v^0) ≃ₗ[R] H^n(ker d_h^0)`. -/
noncomputable def lerayEquiv (hcol : B.ExactColumns) (hrow : B.ExactRows) (n : ℕ) :
    ↥(B.kerDv0.homology n) ≃ₗ[R] ↥(B.kerDh0.homology n) :=
  (B.lerayIso hcol hrow n).toLinearEquiv

/-- Statement of **Leray's Theorem** asserting the simultaneous canonical isomorphisms
`H^n(ker d_v^0) ≅ H^n(Tot C) ≅ H^n(ker d_h^0)`. -/
theorem leray_theorem (hcol : B.ExactColumns) (hrow : B.ExactRows) (n : ℕ) :
    Nonempty (B.kerDv0.homology n ≅ B.totComplex.homology n) ∧
    Nonempty (B.totComplex.homology n ≅ B.kerDh0.homology n) ∧
    Nonempty (B.kerDv0.homology n ≅ B.kerDh0.homology n) :=
  ⟨⟨B.lerayTotalIsoOfExactColumns hcol n⟩,
   ⟨(B.lerayTotalIsoOfExactRows hrow n).symm⟩,
   ⟨B.lerayIso hcol hrow n⟩⟩

end FirstQuadrantBicomplex

end LerayAcyclicCover
