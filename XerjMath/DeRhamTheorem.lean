/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# De Rham's Theorem (Bott-Tu Čech-de Rham Bicomplex Proof)

This file formalizes Bott-Tu's proof of de Rham's theorem via the Čech-de Rham double complex
for a good open cover `𝒰`:

* `DeRhamTheorem.Cohomology`: the cohomology `ker d_k / im d_{k-1}` of a cochain complex
  over `ℝ` (with `k = 0` having `ker d_0`).
* `DeRhamTheorem.CechDeRhamBicomplex`: a double complex `C p q` (`p, q : ℕ`) of differential
  forms on `(p + 1)`-fold intersections of a cover `𝒰`, equipped with:
  - global differential forms `Ω q` and restriction `r q : Ω q →ₗ[ℝ] C 0 q`,
  - Čech cochains `Cech p` of locally constant `ℝ`-valued functions and inclusion
    `ι p : Cech p →ₗ[ℝ] C p 0`,
  - Čech coboundary `δ p q : C p q →ₗ[ℝ] C (p + 1) q` and exterior derivative
    `d p q : C p q →ₗ[ℝ] C p (q + 1)` satisfying `δ² = 0`, `d² = 0`, and `δ ∘ d = d ∘ δ`,
  - exactness of augmented Čech rows (from a partition of unity subordinate to `𝒰`),
  - exactness of augmented de Rham columns (from the Poincaré lemma on good intersections).
* `DeRhamTheorem.deRham_iso_tot`: `r` induces a linear isomorphism `H^k_{dR}(M) ≃ₗ[ℝ] H^k(Tot)`.
* `DeRhamTheorem.cech_iso_tot`: `ι` induces a linear isomorphism `H^k_{Čech}(𝒰, ℝ) ≃ₗ[ℝ] H^k(Tot)`.
* `DeRhamTheorem.de_rham_theorem`: composing the two yields `H^k_{dR}(M) ≃ₗ[ℝ] H^k_{Čech}(𝒰, ℝ)`.
-/

@[expose] public section

namespace DeRhamTheorem

section Cohomology

/-- The `k`-th cohomology `ker d_k / im d_{k-1}` of a `ℕ`-indexed cochain complex over `ℝ`
(where `im d_{-1}` is `⊥`). -/
def Cohomology (X : ℕ → Type*) [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    (d : ∀ k, X k →ₗ[ℝ] X (k + 1)) (k : ℕ) : Type _ :=
  match k with
  | 0 => LinearMap.ker (d 0)
  | k + 1 =>
    LinearMap.ker (d (k + 1)) ⧸
      (LinearMap.range (d k)).comap (LinearMap.ker (d (k + 1))).subtype

instance (X : ℕ → Type*) [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    (d : ∀ k, X k →ₗ[ℝ] X (k + 1)) (k : ℕ) :
    AddCommGroup (Cohomology X d k) := by
  cases k with
  | zero => exact inferInstanceAs (AddCommGroup (LinearMap.ker (d 0)))
  | succ k => exact inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (X : ℕ → Type*) [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    (d : ∀ k, X k →ₗ[ℝ] X (k + 1)) (k : ℕ) :
    Module ℝ (Cohomology X d k) := by
  cases k with
  | zero => exact inferInstanceAs (Module ℝ (LinearMap.ker (d 0)))
  | succ k => exact inferInstanceAs (Module ℝ (_ ⧸ _))

/-- A cochain map `f : X → Y` induces a linear map on cohomology `H^k(X) →ₗ[ℝ] H^k(Y)`. -/
def inducedCohomology {X Y : ℕ → Type*}
    [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    {dX : ∀ k, X k →ₗ[ℝ] X (k + 1)} {dY : ∀ k, Y k →ₗ[ℝ] Y (k + 1)}
    (f : ∀ k, X k →ₗ[ℝ] Y k)
    (hf : ∀ k, dY k ∘ₗ f k = f (k + 1) ∘ₗ dX k)
    (k : ℕ) :
    Cohomology X dX k →ₗ[ℝ] Cohomology Y dY k :=
  match k with
  | 0 =>
    { toFun := fun x => ⟨f 0 x.1, by
        have h := LinearMap.congr_fun (hf 0) x.1
        simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero] at h
        exact h⟩
      map_add' := fun x y => Subtype.ext (map_add (f 0) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (f 0) c x.1) }
  | k + 1 =>
    let g : LinearMap.ker (dX (k + 1)) →ₗ[ℝ]
        LinearMap.ker (dY (k + 1)) ⧸
          (LinearMap.range (dY k)).comap (LinearMap.ker (dY (k + 1))).subtype :=
      { toFun := fun x => Submodule.Quotient.mk ⟨f (k + 1) x.1, by
          have h := LinearMap.congr_fun (hf (k + 1)) x.1
          simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero] at h
          exact h⟩
        map_add' := fun x y => by
          apply congrArg Submodule.Quotient.mk
          exact Subtype.ext (map_add (f (k + 1)) x.1 y.1)
        map_smul' := fun c x => by
          apply congrArg Submodule.Quotient.mk
          exact Subtype.ext (map_smul (f (k + 1)) c x.1) }
    let res : Cohomology X dX (k + 1) →ₗ[ℝ] Cohomology Y dY (k + 1) :=
      Submodule.liftQ _ g
        (fun x hx => by
          change g x = 0
          dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Submodule.Quotient.mk_eq_zero]
          rw [Submodule.mem_comap, LinearMap.mem_range] at hx
          rcases hx with ⟨z, hz⟩
          rw [Submodule.mem_comap, LinearMap.mem_range]
          refine ⟨f k z, ?_⟩
          have h := LinearMap.congr_fun (hf k) z
          simp only [LinearMap.comp_apply] at h
          rw [h]
          exact congrArg (f (k + 1)) hz)
    res

@[simp]
lemma inducedCohomology_succ_mk {X Y : ℕ → Type*}
    [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    {dX : ∀ k, X k →ₗ[ℝ] X (k + 1)} {dY : ∀ k, Y k →ₗ[ℝ] Y (k + 1)}
    (f : ∀ k, X k →ₗ[ℝ] Y k)
    (hf : ∀ k, dY k ∘ₗ f k = f (k + 1) ∘ₗ dX k)
    (k : ℕ) (x : LinearMap.ker (dX (k + 1))) :
    inducedCohomology f hf (k + 1) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f (k + 1) x.1, by
        have h := LinearMap.congr_fun (hf (k + 1)) x.1
        simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero] at h
        exact h⟩ : LinearMap.ker (dY (k + 1))) :=
  Submodule.liftQ_apply _ _ _

/-- A cochain map `f : X → Y` that is a quasi-isomorphism in degree `k` (injective and surjective
on cohomology classes) induces a linear isomorphism `H^k(X) ≃ₗ[ℝ] H^k(Y)`. -/
noncomputable def quasiIsoEquiv {X Y : ℕ → Type*}
    [∀ k, AddCommGroup (X k)] [∀ k, Module ℝ (X k)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
    {dX : ∀ k, X k →ₗ[ℝ] X (k + 1)} {dY : ∀ k, Y k →ₗ[ℝ] Y (k + 1)}
    (f : ∀ k, X k →ₗ[ℝ] Y k)
    (hf : ∀ k, dY k ∘ₗ f k = f (k + 1) ∘ₗ dX k)
    (k : ℕ)
    (hinj : Function.Injective (inducedCohomology f hf k))
    (hsurj : Function.Surjective (inducedCohomology f hf k)) :
    Cohomology X dX k ≃ₗ[ℝ] Cohomology Y dY k :=
  LinearEquiv.ofBijective (inducedCohomology f hf k) ⟨hinj, hsurj⟩

end Cohomology

section Bicomplex

/-- The Čech-de Rham bicomplex of a good open cover `𝒰` on a manifold `M`:
* `Ω q` is global `q`-forms on `M`, with exterior derivative `dΩ q : Ω q →ₗ[ℝ] Ω (q + 1)`.
* `Cech p` is Čech `p`-cochains with coefficients in `ℝ`, with coboundary `δC p`.
* `C p q` is Čech `p`-cochains with coefficients in `Ω^q`, with Čech coboundary `δ p q` and
  exterior derivative `d p q` satisfying `δ² = 0`, `d² = 0`, and `δ ∘ d = d ∘ δ`.
* Augmented Čech rows `0 → Ω q → C 0 q → C 1 q → ...` are exact (partition of unity).
* Augmented de Rham columns `0 → Cech p → C p 0 → C p 1 → ...` are exact (Poincaré lemma). -/
structure CechDeRhamBicomplex where
  Ω : ℕ → Type*
  [instAddΩ : ∀ q, AddCommGroup (Ω q)]
  [instModΩ : ∀ q, Module ℝ (Ω q)]
  dΩ : ∀ q, Ω q →ₗ[ℝ] Ω (q + 1)
  Cech : ℕ → Type*
  [instAddCech : ∀ p, AddCommGroup (Cech p)]
  [instModCech : ∀ p, Module ℝ (Cech p)]
  δC : ∀ p, Cech p →ₗ[ℝ] Cech (p + 1)
  C : ℕ → ℕ → Type*
  [instAddC : ∀ p q, AddCommGroup (C p q)]
  [instModC : ∀ p q, Module ℝ (C p q)]
  δ : ∀ p q, C p q →ₗ[ℝ] C (p + 1) q
  d : ∀ p q, C p q →ₗ[ℝ] C p (q + 1)
  r : ∀ q, Ω q →ₗ[ℝ] C 0 q
  ι : ∀ p, Cech p →ₗ[ℝ] C p 0
  -- Differential identities:
  δ_comp_δ : ∀ p q, δ (p + 1) q ∘ₗ δ p q = 0
  d_comp_d : ∀ p q, d p (q + 1) ∘ₗ d p q = 0
  δ_comp_d : ∀ p q, δ p (q + 1) ∘ₗ d p q = d (p + 1) q ∘ₗ δ p q
  -- Augmentation compatibility:
  r_comm_d : ∀ q, d 0 q ∘ₗ r q = r (q + 1) ∘ₗ dΩ q
  δ_comp_r : ∀ q, δ 0 q ∘ₗ r q = 0
  ι_comm_δ : ∀ p, δ p 0 ∘ₗ ι p = ι (p + 1) ∘ₗ δC p
  d_comp_ι : ∀ p, d p 0 ∘ₗ ι p = 0
  -- Row exactness (partition of unity subordinate to the cover):
  r_inj : ∀ q, Function.Injective (r q)
  row_exact_zero : ∀ q (x : C 0 q), δ 0 q x = 0 → ∃ ω : Ω q, r q ω = x
  row_exact_succ : ∀ p q (x : C (p + 1) q), δ (p + 1) q x = 0 → ∃ y : C p q, δ p q y = x
  -- Column exactness (Poincaré lemma on contractible finite intersections):
  ι_inj : ∀ p, Function.Injective (ι p)
  col_exact_zero : ∀ p (x : C p 0), d p 0 x = 0 → ∃ c : Cech p, ι p c = x
  col_exact_succ : ∀ p q (x : C p (q + 1)), d p (q + 1) x = 0 → ∃ y : C p q, d p q y = x

attribute [instance] CechDeRhamBicomplex.instAddΩ CechDeRhamBicomplex.instModΩ
  CechDeRhamBicomplex.instAddCech CechDeRhamBicomplex.instModCech
  CechDeRhamBicomplex.instAddC CechDeRhamBicomplex.instModC

section TotalComplex

variable (B : CechDeRhamBicomplex)

/-- Degree `k` of the total complex `Tot^k = ∏_{p : Fin (k + 1)} C p (k - p)`. -/
abbrev Tot (k : ℕ) : Type _ :=
  ∀ p : Fin (k + 1), B.C p.1 (k - p.1)

def cCast {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : B.C p₁ q₁) :
    B.C p₂ q₂ := by
  subst hp hq
  exact x

@[simp]
lemma cCast_rfl {p q : ℕ} (x : B.C p q) : cCast B rfl rfl x = x := rfl

lemma cCast_trans {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hp1 : p₁ = p₂) (hp2 : p₂ = p₃) (hq1 : q₁ = q₂) (hq2 : q₂ = q₃) (x : B.C p₁ q₁) :
    cCast B hp2 hq2 (cCast B hp1 hq1 x) = cCast B (hp1.trans hp2) (hq1.trans hq2) x := by
  subst hp1 hp2 hq1 hq2
  rfl

lemma cCast_add {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x y : B.C p₁ q₁) :
    cCast B hp hq (x + y) = cCast B hp hq x + cCast B hp hq y := by
  subst hp hq; rfl

lemma cCast_smul {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (c : ℝ)
    (x : B.C p₁ q₁) :
    cCast B hp hq (c • x) = c • cCast B hp hq x := by
  subst hp hq; rfl

lemma cCast_zero {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    cCast B hp hq (0 : B.C p₁ q₁) = 0 := by
  subst hp hq; rfl

lemma cCast_d {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : B.C p₁ q₁) :
    cCast B hp (congrArg (· + 1) hq) (B.d p₁ q₁ x) = B.d p₂ q₂ (cCast B hp hq x) := by
  subst hp hq; rfl

lemma cCast_δ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : B.C p₁ q₁) :
    cCast B (congrArg (· + 1) hp) hq (B.δ p₁ q₁ x) = B.δ p₂ q₂ (cCast B hp hq x) := by
  subst hp hq; rfl

lemma cCast_inj {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {x y : B.C p₁ q₁} (h : cCast B hp hq x = cCast B hp hq y) : x = y := by
  subst hp hq; exact h

/-- Single-bidegree element of `Tot B k` supported at `p : Fin (k + 1)`. -/
def singleTot {k : ℕ} (p : Fin (k + 1)) (x : B.C p.1 (k - p.1)) : Tot B k :=
  fun j => if h : j = p then cCast B (congrArg Fin.val h.symm)
    (congrArg (k - ·) (congrArg Fin.val h.symm)) x else 0

@[simp]
lemma singleTot_self {k : ℕ} (p : Fin (k + 1)) (x : B.C p.1 (k - p.1)) :
    singleTot B p x p = x := by
  simp [singleTot]

lemma singleTot_eq {k : ℕ} {p j : Fin (k + 1)} (h : j = p)
    (x : B.C p.1 (k - p.1)) :
    singleTot B p x j = cCast B (congrArg Fin.val h.symm)
      (congrArg (k - ·) (congrArg Fin.val h.symm)) x := by
  subst h; simp

lemma singleTot_ne {k : ℕ} {p j : Fin (k + 1)} (h : j ≠ p)
    (x : B.C p.1 (k - p.1)) : singleTot B p x j = 0 := by
  simp [singleTot, h]

/-- The `δ`-part of the total differential at index `p : Fin (k + 2)`. -/
def Dδ (k : ℕ) (α : Tot B k) (p : Fin (k + 2)) : B.C p.1 (k + 1 - p.1) :=
  if hp0 : p.1 = 0 then 0
  else
    have hp_lt : p.1 - 1 < k + 1 := by omega
    cCast B (by omega : p.1 - 1 + 1 = p.1) (by omega : k - (p.1 - 1) = k + 1 - p.1)
      (B.δ (p.1 - 1) (k - (p.1 - 1)) (α ⟨p.1 - 1, hp_lt⟩))

/-- The `d`-part of the total differential at index `p : Fin (k + 2)`. -/
def Dd (k : ℕ) (α : Tot B k) (p : Fin (k + 2)) : B.C p.1 (k + 1 - p.1) :=
  if hpk : p.1 = k + 1 then 0
  else
    have hp_lt : p.1 < k + 1 := by omega
    (-1 : ℝ) ^ p.1 •
      cCast B rfl (by omega : k - p.1 + 1 = k + 1 - p.1)
        (B.d p.1 (k - p.1) (α ⟨p.1, hp_lt⟩))

/-- The total differential `D k : Tot B k →ₗ[ℝ] Tot B (k + 1)`, given at bidegree
`(p, k + 1 - p)` by `δ(α_{p-1}) + (-1)^p d(α_p)`. -/
def D (k : ℕ) : Tot B k →ₗ[ℝ] Tot B (k + 1) where
  toFun α p := Dδ B k α p + Dd B k α p
  map_add' α β := by
    funext p
    simp only [Pi.add_apply, Dδ, Dd]
    split_ifs <;> simp [cCast_add, map_add, smul_add]; abel
  map_smul' c α := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply, Dδ, Dd]
    split_ifs <;> simp [cCast_smul, map_smul, smul_zero, smul_add, smul_comm c ((-1 : ℝ) ^ p.1)]

/-- `D (k + 1) (D k α) = 0`, using `δ² = 0`, `d² = 0`, and `δ ∘ d = d ∘ δ` with alternating
signs `(-1)^p`. -/
theorem D_comp_D (k : ℕ) : D B (k + 1) ∘ₗ D B k = 0 := by
  apply LinearMap.ext
  intro α
  funext p
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  change Dδ B (k + 1) (D B k α) p + Dd B (k + 1) (D B k α) p = 0
  have hD_apply : ∀ (j : ℕ) (β : Tot B j) (q : Fin (j + 2)),
      D B j β q = Dδ B j β q + Dd B j β q := fun _ _ _ => rfl
  have hDδ_split : Dδ B (k + 1) (D B k α) p =
      (if hp0 : p.1 = 0 then (0 : B.C p.1 (k + 2 - p.1)) else
        cCast B (by omega : p.1 - 1 + 1 = p.1) (by omega : k + 1 - (p.1 - 1) = k + 2 - p.1)
          (B.δ (p.1 - 1) (k + 1 - (p.1 - 1)) (Dδ B k α ⟨p.1 - 1, by omega⟩))) +
      (if hp0 : p.1 = 0 then (0 : B.C p.1 (k + 2 - p.1)) else
        cCast B (by omega : p.1 - 1 + 1 = p.1) (by omega : k + 1 - (p.1 - 1) = k + 2 - p.1)
          (B.δ (p.1 - 1) (k + 1 - (p.1 - 1)) (Dd B k α ⟨p.1 - 1, by omega⟩))) := by
    dsimp only [Dδ]
    by_cases hp0 : p.1 = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte]
      rw [hD_apply, map_add, cCast_add]
      rfl
  have hDd_split : Dd B (k + 1) (D B k α) p =
      (if hpk2 : p.1 = k + 2 then (0 : B.C p.1 (k + 2 - p.1)) else
        (-1 : ℝ) ^ p.1 • cCast B rfl (by omega : k + 1 - p.1 + 1 = k + 2 - p.1)
          (B.d p.1 (k + 1 - p.1) (Dδ B k α ⟨p.1, by omega⟩))) +
      (if hpk2 : p.1 = k + 2 then (0 : B.C p.1 (k + 2 - p.1)) else
        (-1 : ℝ) ^ p.1 • cCast B rfl (by omega : k + 1 - p.1 + 1 = k + 2 - p.1)
          (B.d p.1 (k + 1 - p.1) (Dd B k α ⟨p.1, by omega⟩))) := by
    dsimp only [Dd]
    by_cases hpk2 : p.1 = k + 2
    · simp [hpk2]
    · simp only [hpk2, ↓reduceDIte]
      rw [hD_apply, map_add, cCast_add, smul_add]
      rfl
  have hδδ : (if hp0 : p.1 = 0 then (0 : B.C p.1 (k + 2 - p.1)) else
      cCast B (by omega : p.1 - 1 + 1 = p.1) (by omega : k + 1 - (p.1 - 1) = k + 2 - p.1)
        (B.δ (p.1 - 1) (k + 1 - (p.1 - 1)) (Dδ B k α ⟨p.1 - 1, by omega⟩))) = 0 := by
    by_cases hp0 : p.1 = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte, Dδ]
      by_cases hp1 : p.1 - 1 = 0
      · simp [hp1, cCast_zero]
      · simp only [hp1, ↓reduceDIte]
        rw [← cCast_δ B (by omega : p.1 - 1 - 1 + 1 = p.1 - 1)
          (by omega : k - (p.1 - 1 - 1) = k + 1 - (p.1 - 1))]
        rw [cCast_trans]
        have h0 := LinearMap.congr_fun (B.δ_comp_δ (p.1 - 1 - 1) (k - (p.1 - 1 - 1)))
          (α ⟨p.1 - 1 - 1, by omega⟩)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        have h_eq : B.δ (p.1 - 1 - 1 + 1) (k - (p.1 - 1 - 1))
            (B.δ (p.1 - 1 - 1) (k - (p.1 - 1 - 1)) (α ⟨p.1 - 1 - 1, by omega⟩)) = 0 := h0
        rw [h_eq, cCast_zero]
  have hdd : (if hpk2 : p.1 = k + 2 then (0 : B.C p.1 (k + 2 - p.1)) else
      (-1 : ℝ) ^ p.1 • cCast B rfl (by omega : k + 1 - p.1 + 1 = k + 2 - p.1)
        (B.d p.1 (k + 1 - p.1) (Dd B k α ⟨p.1, by omega⟩))) = 0 := by
    by_cases hpk2 : p.1 = k + 2
    · simp [hpk2]
    · simp only [hpk2, ↓reduceDIte, Dd]
      by_cases hpk1 : p.1 = k + 1
      · simp [hpk1, cCast_zero]
      · simp only [hpk1, ↓reduceDIte]
        rw [map_smul, cCast_smul, ← cCast_d B rfl (by omega : k - p.1 + 1 = k + 1 - p.1)]
        rw [cCast_trans]
        have h0 := LinearMap.congr_fun (B.d_comp_d p.1 (k - p.1)) (α ⟨p.1, by omega⟩)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        rw [h0, cCast_zero, smul_zero, smul_zero]
  have hδd : (if hp0 : p.1 = 0 then (0 : B.C p.1 (k + 2 - p.1)) else
        cCast B (by omega : p.1 - 1 + 1 = p.1) (by omega : k + 1 - (p.1 - 1) = k + 2 - p.1)
          (B.δ (p.1 - 1) (k + 1 - (p.1 - 1)) (Dd B k α ⟨p.1 - 1, by omega⟩))) +
      (if hpk2 : p.1 = k + 2 then (0 : B.C p.1 (k + 2 - p.1)) else
        (-1 : ℝ) ^ p.1 • cCast B rfl (by omega : k + 1 - p.1 + 1 = k + 2 - p.1)
          (B.d p.1 (k + 1 - p.1) (Dδ B k α ⟨p.1, by omega⟩))) = 0 := by
    by_cases hp0 : p.1 = 0
    · simp [hp0, Dδ, cCast_zero]
    · by_cases hpk2 : p.1 = k + 2
      · have hpk1 : p.1 - 1 = k + 1 := by omega
        simp [hpk2, Dd, cCast_zero]
      · have hpk1 : p.1 - 1 ≠ k + 1 := by omega
        simp only [hp0, hpk2, hpk1, ↓reduceDIte, Dδ, Dd]
        rw [map_smul, cCast_smul, ← cCast_δ B rfl (by omega : k - (p.1 - 1) + 1 = k + 1 - (p.1 - 1))]
        rw [cCast_trans]
        rw [← cCast_d B (by omega : p.1 - 1 + 1 = p.1) (by omega : k - (p.1 - 1) = k + 1 - p.1)]
        rw [cCast_trans]
        have hcomm := LinearMap.congr_fun (B.δ_comp_d (p.1 - 1) (k - (p.1 - 1)))
          (α ⟨p.1 - 1, by omega⟩)
        simp only [LinearMap.comp_apply] at hcomm
        have h_cast_comm :
            cCast B (by omega : p.1 - 1 + 1 = p.1)
              (by omega : k - (p.1 - 1) + 1 = k + 2 - p.1)
              (B.δ (p.1 - 1) (k - (p.1 - 1) + 1)
                (B.d (p.1 - 1) (k - (p.1 - 1)) (α ⟨p.1 - 1, by omega⟩))) =
            cCast B (by omega : p.1 - 1 + 1 = p.1)
              (by omega : k - (p.1 - 1) + 1 = k + 2 - p.1)
              (B.d (p.1 - 1 + 1) (k - (p.1 - 1))
                (B.δ (p.1 - 1) (k - (p.1 - 1)) (α ⟨p.1 - 1, by omega⟩))) := by
          rw [hcomm]
        rw [h_cast_comm, ← add_smul]
        have hpow : (-1 : ℝ) ^ (p.1 - 1) + (-1 : ℝ) ^ p.1 = 0 := by
          have hp_eq : p.1 = (p.1 - 1) + 1 := by omega
          rw [show (-1 : ℝ) ^ p.1 = (-1 : ℝ) ^ (p.1 - 1 + 1) from congrArg _ hp_eq, pow_succ]
          ring
        rw [hpow, zero_smul]
  rw [hDδ_split, hDd_split, hδδ, hdd, zero_add, add_zero, hδd]

/-- Restriction cochain map `rTot k : B.Ω k →ₗ[ℝ] Tot B k` concentrated in bidegree `(0, k)`. -/
def rTot (k : ℕ) : B.Ω k →ₗ[ℝ] Tot B k where
  toFun ω := singleTot B ⟨0, Nat.succ_pos k⟩ (cCast B rfl (by omega : k = k - 0) (B.r k ω))
  map_add' ω₁ ω₂ := by
    funext p
    by_cases hp : p = ⟨0, Nat.succ_pos k⟩
    · subst hp; simp only [Pi.add_apply, map_add, cCast_add, singleTot_self]
    · simp only [Pi.add_apply, singleTot_ne B hp, add_zero]
  map_smul' c ω := by
    funext p
    by_cases hp : p = ⟨0, Nat.succ_pos k⟩
    · subst hp; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, cCast_smul, singleTot_self]
    · simp only [Pi.smul_apply, RingHom.id_apply, singleTot_ne B hp, smul_zero]

/-- `rTot` is a cochain map `D k ∘ₗ rTot k = rTot (k + 1) ∘ₗ B.dΩ k`. -/
theorem D_comp_rTot (k : ℕ) : D B k ∘ₗ rTot B k = rTot B (k + 1) ∘ₗ B.dΩ k := by
  apply LinearMap.ext
  intro ω
  funext p
  simp only [LinearMap.comp_apply]
  change Dδ B k (rTot B k ω) p + Dd B k (rTot B k ω) p = rTot B (k + 1) (B.dΩ k ω) p
  have hδ0 : Dδ B k (rTot B k ω) p = 0 := by
    dsimp only [Dδ]
    by_cases hp0 : p.1 = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte]
      by_cases hp1 : p.1 - 1 = 0
      · have haux : ∀ (j : ℕ) (hj : j = 0) (hj_lt : j < k + 1),
            B.δ j (k - j) (rTot B k ω ⟨j, hj_lt⟩) = 0 := by
          intro j hj hj_lt
          subst hj
          dsimp only [rTot, LinearMap.coe_mk, AddHom.coe_mk]
          rw [singleTot_self, ← cCast_δ B rfl (by omega : k = k - 0)]
          have h0 := LinearMap.congr_fun (B.δ_comp_r k) ω
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
          rw [h0, cCast_zero]
        rw [haux (p.1 - 1) hp1 (by omega), cCast_zero]
      · have hne : (⟨p.1 - 1, by omega⟩ : Fin (k + 1)) ≠ ⟨0, Nat.succ_pos k⟩ :=
          fun h => hp1 (congrArg Fin.val h)
        dsimp only [rTot, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleTot_ne B hne, map_zero, cCast_zero]
  rw [hδ0, zero_add]
  by_cases hp0 : p.1 = 0
  · have hp_fin : p = ⟨0, Nat.succ_pos (k + 1)⟩ := by ext; exact hp0
    subst hp_fin
    simp only [Dd, Nat.zero_ne_add_one, ↓reduceDIte,
      pow_zero, one_smul, rTot, LinearMap.coe_mk, AddHom.coe_mk, singleTot_self]
    rw [← cCast_d B rfl (by omega : k = k - 0), cCast_trans]
    have hcomm := LinearMap.congr_fun (B.r_comm_d k) ω
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
  · have hne : p ≠ ⟨0, Nat.succ_pos (k + 1)⟩ := fun h => hp0 (congrArg Fin.val h)
    dsimp only [rTot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [singleTot_ne B hne]
    dsimp only [Dd]
    by_cases hpk : p.1 = k + 1
    · simp [hpk]
    · simp only [hpk, ↓reduceDIte]
      have hne' : (⟨p.1, by omega⟩ : Fin (k + 1)) ≠ ⟨0, Nat.succ_pos k⟩ :=
        fun h => hp0 (congrArg Fin.val h)
      rw [singleTot_ne B hne', map_zero, cCast_zero, smul_zero]

/-- Inclusion cochain map `ιTot k : B.Cech k →ₗ[ℝ] Tot B k` concentrated in bidegree `(k, 0)`. -/
def ιTot (k : ℕ) : B.Cech k →ₗ[ℝ] Tot B k where
  toFun c := singleTot B ⟨k, Nat.lt_succ_self k⟩ (cCast B rfl (by omega : 0 = k - k) (B.ι k c))
  map_add' c₁ c₂ := by
    funext p
    by_cases hp : p = ⟨k, Nat.lt_succ_self k⟩
    · subst hp; simp only [Pi.add_apply, map_add, cCast_add, singleTot_self]
    · simp only [Pi.add_apply, singleTot_ne B hp, add_zero]
  map_smul' a c := by
    funext p
    by_cases hp : p = ⟨k, Nat.lt_succ_self k⟩
    · subst hp; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, cCast_smul, singleTot_self]
    · simp only [Pi.smul_apply, RingHom.id_apply, singleTot_ne B hp, smul_zero]

/-- `ιTot` is a cochain map `D k ∘ₗ ιTot k = ιTot (k + 1) ∘ₗ B.δC k`. -/
theorem D_comp_ιTot (k : ℕ) : D B k ∘ₗ ιTot B k = ιTot B (k + 1) ∘ₗ B.δC k := by
  apply LinearMap.ext
  intro c
  funext p
  simp only [LinearMap.comp_apply]
  change Dδ B k (ιTot B k c) p + Dd B k (ιTot B k c) p = ιTot B (k + 1) (B.δC k c) p
  have hd0 : Dd B k (ιTot B k c) p = 0 := by
    dsimp only [Dd]
    by_cases hpk : p.1 = k + 1
    · simp [hpk]
    · simp only [hpk, ↓reduceDIte]
      by_cases hpk0 : p.1 = k
      · have haux : ∀ (j : ℕ) (hj : j = k) (hj_lt : j < k + 1),
            B.d j (k - j) (ιTot B k c ⟨j, hj_lt⟩) = 0 := by
          intro j hj hj_lt
          subst hj
          dsimp only [ιTot, LinearMap.coe_mk, AddHom.coe_mk]
          rw [singleTot_self, ← cCast_d B rfl (by omega : 0 = j - j)]
          have h0 := LinearMap.congr_fun (B.d_comp_ι j) c
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
          rw [h0, cCast_zero]
        rw [haux p.1 hpk0 (by omega), cCast_zero, smul_zero]
      · have hne : (⟨p.1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ :=
          fun h => hpk0 (congrArg Fin.val h)
        dsimp only [ιTot, LinearMap.coe_mk, AddHom.coe_mk]
        rw [singleTot_ne B hne, map_zero, cCast_zero, smul_zero]
  rw [hd0, add_zero]
  by_cases hpk : p.1 = k + 1
  · have hp_fin : p = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by ext; exact hpk
    subst hp_fin
    simp only [Dδ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      ιTot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [singleTot_eq B (Fin.ext rfl :
      (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩)]
    rw [cCast_trans, ← cCast_δ B (by omega : k = k + 1 - 1) (by omega : 0 = k - (k + 1 - 1)),
      cCast_trans]
    have hcomm := LinearMap.congr_fun (B.ι_comm_δ k) c
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, singleTot_self]
  · have hne : p ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := fun h => hpk (congrArg Fin.val h)
    dsimp only [ιTot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [singleTot_ne B hne]
    dsimp only [Dδ]
    by_cases hp0 : p.1 = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte]
      have hne' : (⟨p.1 - 1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ :=
        fun h => hpk (by have := congrArg Fin.val h; dsimp at this; omega)
      rw [singleTot_ne B hne', map_zero, cCast_zero]

/-- Downward induction lemma for row exactness: any cocycle `α : Tot B k` can be replaced by a
cohomologous cocycle supported at `p = 0`. -/
lemma row_kill_above :
    ∀ (k m : ℕ), m ≤ k →
      ∀ (α : Tot B k), D B k α = 0 → (∀ p : Fin (k + 1), m < p.1 → α p = 0) →
        ∃ (α' : Tot B k), D B k α' = 0 ∧ (∀ p : Fin (k + 1), p.1 ≠ 0 → α' p = 0) ∧
          (match k with
           | 0 => α = α'
           | k' + 1 => ∃ β : Tot B k', α - α' = D B k' β) := by
  intro k m
  induction m with
  | zero =>
    intro _ α hD hzero
    refine ⟨α, hD, fun p hp => hzero p (Nat.pos_of_ne_zero hp), ?_⟩
    cases k with
    | zero => rfl
    | succ k' => exact ⟨0, by simp⟩
  | succ m' ih =>
    intro hm α hD hzero
    cases k with
    | zero => omega
    | succ k' =>
      have hm'_le : m' ≤ k' + 1 := by omega
      have hm2 : m' + 2 < k' + 3 := by omega
      have hDm1 : Dδ B (k' + 1) α ⟨m' + 2, hm2⟩ + Dd B (k' + 1) α ⟨m' + 2, hm2⟩ = 0 :=
        congrArg (fun z => z ⟨m' + 2, hm2⟩) hD
      have hDd0 : Dd B (k' + 1) α ⟨m' + 2, hm2⟩ = 0 := by
        dsimp only [Dd]
        by_cases hpk : m' + 2 = k' + 2
        · simp [hpk]
        · simp only [hpk, ↓reduceDIte]
          rw [hzero ⟨m' + 2, by omega⟩ (by simp), map_zero, cCast_zero, smul_zero]
      rw [hDd0, add_zero] at hDm1
      dsimp only [Dδ] at hDm1
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte] at hDm1
      have hδ0 : B.δ (m' + 1) (k' + 1 - (m' + 1)) (α ⟨m' + 1, by omega⟩) = 0 := by
        have h' : cCast B (by omega : m' + 2 - 1 + 1 = m' + 2)
            (by omega : k' + 1 - (m' + 2 - 1) = k' + 2 - (m' + 2))
            (B.δ (m' + 2 - 1) (k' + 1 - (m' + 2 - 1)) (α ⟨m' + 2 - 1, by omega⟩)) =
            cCast B (by omega : m' + 2 - 1 + 1 = m' + 2)
              (by omega : k' + 1 - (m' + 2 - 1) = k' + 2 - (m' + 2)) 0 := by
          rw [hDm1, cCast_zero]
        have h'' := cCast_inj B _ _ h'
        have haux : ∀ (j : ℕ) (hj : j = m' + 1),
            B.δ j (k' + 1 - j) (α ⟨j, by omega⟩) = 0 →
            B.δ (m' + 1) (k' + 1 - (m' + 1)) (α ⟨m' + 1, by omega⟩) = 0 := by
          intro j hj h; subst hj; exact h
        exact haux (m' + 2 - 1) (by omega) h''
      obtain ⟨y, hy⟩ := B.row_exact_succ m' (k' + 1 - (m' + 1)) (α ⟨m' + 1, by omega⟩) hδ0
      let γ : Tot B k' := singleTot B ⟨m', by omega⟩
        (cCast B rfl (by omega : k' + 1 - (m' + 1) = k' - m') y)
      let α₁ : Tot B (k' + 1) := α - D B k' γ
      have hD₁ : D B (k' + 1) α₁ = 0 := by
        rw [map_sub, hD]
        have h0 := LinearMap.congr_fun (D_comp_D B k') γ
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        rw [h0, sub_zero]
      have hzero₁ : ∀ p : Fin (k' + 2), m' < p.1 → α₁ p = 0 := by
        intro p hp
        simp only [α₁, Pi.sub_apply]
        rcases show p.1 = m' + 1 ∨ m' + 1 < p.1 by omega with hp_eq | hp_gt
        · have hp_fin : p = ⟨m' + 1, by omega⟩ := by ext; exact hp_eq
          rw [hp_fin]
          have hDdγ : Dd B k' γ ⟨m' + 1, by omega⟩ = 0 := by
            dsimp only [Dd]
            by_cases hpk : m' + 1 = k' + 1
            · simp [hpk]
            · simp only [hpk, ↓reduceDIte]
              have hne : (⟨m' + 1, by omega⟩ : Fin (k' + 1)) ≠ ⟨m', by omega⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [γ]
              rw [singleTot_ne B hne, map_zero, cCast_zero, smul_zero]
          have hDδγ : Dδ B k' γ ⟨m' + 1, by omega⟩ = α ⟨m' + 1, by omega⟩ := by
            dsimp only [Dδ]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
            dsimp only [γ]
            rw [singleTot_eq B (Fin.ext (Nat.add_sub_cancel m' 1) :
              (⟨m' + 1 - 1, by omega⟩ : Fin (k' + 1)) = ⟨m', by omega⟩)]
            rw [cCast_trans, ← cCast_δ B (by omega : m' = m' + 1 - 1)
              (by omega : k' + 1 - (m' + 1) = k' - (m' + 1 - 1)), cCast_trans, hy, cCast_rfl]
          change α ⟨m' + 1, _⟩ - (Dδ B k' γ ⟨m' + 1, _⟩ + Dd B k' γ ⟨m' + 1, _⟩) = 0
          rw [hDdγ, add_zero, hDδγ, sub_self]
        · have hαp : α p = 0 := hzero p hp_gt
          have hDδγ : Dδ B k' γ p = 0 := by
            dsimp only [Dδ]
            by_cases hp0 : p.1 = 0
            · simp [hp0]
            · simp only [hp0, ↓reduceDIte]
              have hne : (⟨p.1 - 1, by omega⟩ : Fin (k' + 1)) ≠ ⟨m', by omega⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [γ]
              rw [singleTot_ne B hne, map_zero, cCast_zero]
          have hDdγ : Dd B k' γ p = 0 := by
            dsimp only [Dd]
            by_cases hpk : p.1 = k' + 1
            · simp [hpk]
            · simp only [hpk, ↓reduceDIte]
              have hne : (⟨p.1, by omega⟩ : Fin (k' + 1)) ≠ ⟨m', by omega⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [γ]
              rw [singleTot_ne B hne, map_zero, cCast_zero, smul_zero]
          change α p - (Dδ B k' γ p + Dd B k' γ p) = 0
          rw [hαp, hDδγ, hDdγ, add_zero, sub_zero]
      obtain ⟨α', hD', hzero', β, hβ⟩ := ih hm'_le α₁ hD₁ hzero₁
      refine ⟨α', hD', hzero', γ + β, ?_⟩
      rw [map_add, ← hβ]
      simp only [α₁]
      abel

/-- **Row-exactness implies `rTot` is a quasi-isomorphism**: `H^k_{dR}(M) ≃ₗ[ℝ] H^k(Tot)`. -/
noncomputable def deRham_iso_tot (k : ℕ) :
    Cohomology B.Ω B.dΩ k ≃ₗ[ℝ] Cohomology (Tot B) (D B) k := by
  refine quasiIsoEquiv (rTot B) (D_comp_rTot B) k ?_ ?_
  · cases k with
    | zero =>
      intro ω₁ ω₂ h
      apply Subtype.ext
      apply B.r_inj 0
      have h0 := congrArg (fun x => x.1 ⟨0, Nat.succ_pos 0⟩) h
      change singleTot B ⟨0, Nat.succ_pos 0⟩ (cCast B rfl (by omega : 0 = 0 - 0) (B.r 0 ω₁.1))
          ⟨0, Nat.succ_pos 0⟩ =
        singleTot B ⟨0, Nat.succ_pos 0⟩ (cCast B rfl (by omega : 0 = 0 - 0) (B.r 0 ω₂.1))
          ⟨0, Nat.succ_pos 0⟩ at h0
      rw [singleTot_self, singleTot_self] at h0
      exact cCast_inj B rfl _ h0
    | succ k' =>
      intro x₁ x₂ h
      induction x₁ using Submodule.Quotient.induction_on with | _ ω₁ =>
      induction x₂ using Submodule.Quotient.induction_on with | _ ω₂ =>
      rw [inducedCohomology_succ_mk, inducedCohomology_succ_mk] at h
      dsimp only [Cohomology] at h ⊢
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at h
      rcases h with ⟨β, hβ⟩
      have hkill : ∀ (m : ℕ), m ≤ k' →
          ∀ (β₀ : Tot B k'), D B k' β₀ = rTot B (k' + 1) (ω₁.1 - ω₂.1) →
            (∀ p : Fin (k' + 1), m < p.1 → β₀ p = 0) →
            ∃ η : B.Ω k', B.dΩ k' η = ω₁.1 - ω₂.1 := by
        intro m
        induction m with
        | zero =>
          intro _ β₀ hDβ hzero
          have hD1 : D B k' β₀ ⟨1, by omega⟩ = rTot B (k' + 1) (ω₁.1 - ω₂.1) ⟨1, by omega⟩ :=
            congrArg (fun z => z ⟨1, by omega⟩) hDβ
          have hne : (⟨1, by omega⟩ : Fin (k' + 2)) ≠ ⟨0, Nat.succ_pos (k' + 1)⟩ :=
            fun h => absurd (congrArg Fin.val h) one_ne_zero
          dsimp only [rTot, LinearMap.coe_mk, AddHom.coe_mk] at hD1
          rw [singleTot_ne B hne] at hD1
          change Dδ B k' β₀ ⟨1, by omega⟩ + Dd B k' β₀ ⟨1, by omega⟩ = 0 at hD1
          have hDd0 : Dd B k' β₀ ⟨1, by omega⟩ = 0 := by
            dsimp only [Dd]
            by_cases hpk : (1 : ℕ) = k' + 1
            · split_ifs; rfl
            · simp only [hpk, ↓reduceDIte]
              rw [hzero ⟨1, by omega⟩ (by simp), map_zero, cCast_zero, smul_zero]
          rw [hDd0, add_zero] at hD1
          dsimp only [Dδ] at hD1
          simp only [one_ne_zero, ↓reduceDIte] at hD1
          have hδ0 : B.δ 0 k' (cCast B rfl (by omega : k' - 0 = k') (β₀ ⟨0, Nat.succ_pos k'⟩)) = 0 := by
            have h' : cCast B (by omega : 1 - 1 + 1 = 1) (by omega : k' - (1 - 1) = k' + 1 - 1)
                (B.δ (1 - 1) (k' - (1 - 1)) (β₀ ⟨1 - 1, by omega⟩)) = 0 := hD1
            have h'' := cCast_inj B _ _ (h'.trans (cCast_zero B _ _).symm)
            rw [← cCast_δ B rfl (by omega : k' - 0 = k'), h'', cCast_zero]
          obtain ⟨η, hη⟩ := B.row_exact_zero k' _ hδ0
          refine ⟨η, B.r_inj (k' + 1) ?_⟩
          have hD0 : D B k' β₀ ⟨0, Nat.succ_pos (k' + 1)⟩ =
              rTot B (k' + 1) (ω₁.1 - ω₂.1) ⟨0, Nat.succ_pos (k' + 1)⟩ :=
            congrArg (fun z => z ⟨0, Nat.succ_pos (k' + 1)⟩) hDβ
          have hDδ0 : Dδ B k' β₀ ⟨0, Nat.succ_pos (k' + 1)⟩ = 0 := by simp [Dδ]
          change Dδ B k' β₀ ⟨0, _⟩ + Dd B k' β₀ ⟨0, _⟩ = _ at hD0
          rw [hDδ0, zero_add] at hD0
          dsimp only [Dd, rTot, LinearMap.coe_mk, AddHom.coe_mk] at hD0
          simp only [Nat.zero_ne_add_one, ↓reduceDIte, pow_zero, one_smul, singleTot_self] at hD0
          have hβ0 : β₀ ⟨0, Nat.succ_pos k'⟩ = cCast B rfl (by omega : k' = k' - 0) (B.r k' η) := by
            have := congrArg (cCast B rfl (by omega : k' = k' - 0)) hη
            rw [cCast_trans, cCast_rfl] at this
            exact this.symm
          rw [hβ0, ← cCast_d B rfl (by omega : k' = k' - 0), cCast_trans] at hD0
          have hcomm := LinearMap.congr_fun (B.r_comm_d k') η
          simp only [LinearMap.comp_apply] at hcomm
          rw [hcomm] at hD0
          exact cCast_inj B rfl (by omega : k' + 1 = k' + 1 - 0) hD0
        | succ m' ih =>
          intro hm β₀ hDβ hzero
          have hDm2 : D B k' β₀ ⟨m' + 2, by omega⟩ =
              rTot B (k' + 1) (ω₁.1 - ω₂.1) ⟨m' + 2, by omega⟩ :=
            congrArg (fun z => z ⟨m' + 2, by omega⟩) hDβ
          have hne : (⟨m' + 2, by omega⟩ : Fin (k' + 2)) ≠ ⟨0, Nat.succ_pos (k' + 1)⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [rTot, LinearMap.coe_mk, AddHom.coe_mk] at hDm2
          rw [singleTot_ne B hne] at hDm2
          change Dδ B k' β₀ ⟨m' + 2, by omega⟩ + Dd B k' β₀ ⟨m' + 2, by omega⟩ = 0 at hDm2
          have hDd0 : Dd B k' β₀ ⟨m' + 2, by omega⟩ = 0 := by
            dsimp only [Dd]
            by_cases hpk : m' + 2 = k' + 1
            · simp [hpk]
            · simp only [hpk, ↓reduceDIte]
              rw [hzero ⟨m' + 2, by omega⟩ (by simp), map_zero, cCast_zero, smul_zero]
          rw [hDd0, add_zero] at hDm2
          dsimp only [Dδ] at hDm2
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte] at hDm2
          have hδ0 : B.δ (m' + 1) (k' - (m' + 1)) (β₀ ⟨m' + 1, by omega⟩) = 0 := by
            have h' : cCast B (by omega : m' + 2 - 1 + 1 = m' + 2)
                (by omega : k' - (m' + 2 - 1) = k' + 1 - (m' + 2))
                (B.δ (m' + 2 - 1) (k' - (m' + 2 - 1)) (β₀ ⟨m' + 2 - 1, by omega⟩)) =
                cCast B (by omega : m' + 2 - 1 + 1 = m' + 2)
                  (by omega : k' - (m' + 2 - 1) = k' + 1 - (m' + 2)) 0 := by
              rw [hDm2, cCast_zero]
            have h'' := cCast_inj B _ _ h'
            have haux : ∀ (j : ℕ) (hj : j = m' + 1),
                B.δ j (k' - j) (β₀ ⟨j, by omega⟩) = 0 →
                B.δ (m' + 1) (k' - (m' + 1)) (β₀ ⟨m' + 1, by omega⟩) = 0 := by
              intro j hj h; subst hj; exact h
            exact haux (m' + 2 - 1) (by omega) h''
          obtain ⟨y, hy⟩ := B.row_exact_succ m' (k' - (m' + 1)) (β₀ ⟨m' + 1, by omega⟩) hδ0
          cases k' with
          | zero => omega
          | succ k'' =>
            let γ : Tot B k'' := singleTot B ⟨m', by omega⟩
              (cCast B rfl (by omega : k'' + 1 - (m' + 1) = k'' - m') y)
            let β₁ : Tot B (k'' + 1) := β₀ - D B k'' γ
            have hDβ₁ : D B (k'' + 1) β₁ = rTot B (k'' + 2) (ω₁.1 - ω₂.1) := by
              rw [map_sub, hDβ]
              have h0 := LinearMap.congr_fun (D_comp_D B k'') γ
              simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
              rw [h0, sub_zero]
            have hzero₁ : ∀ p : Fin (k'' + 2), m' < p.1 → β₁ p = 0 := by
              intro p hp
              simp only [β₁, Pi.sub_apply]
              rcases show p.1 = m' + 1 ∨ m' + 1 < p.1 by omega with hp_eq | hp_gt
              · have hp_fin : p = ⟨m' + 1, by omega⟩ := by ext; exact hp_eq
                rw [hp_fin]
                have hDdγ : Dd B k'' γ ⟨m' + 1, by omega⟩ = 0 := by
                  dsimp only [Dd]
                  by_cases hpk : m' + 1 = k'' + 1
                  · simp [hpk]
                  · simp only [hpk, ↓reduceDIte]
                    have hne' : (⟨m' + 1, by omega⟩ : Fin (k'' + 1)) ≠ ⟨m', by omega⟩ :=
                      fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [γ]
                    rw [singleTot_ne B hne', map_zero, cCast_zero, smul_zero]
                have hDδγ : Dδ B k'' γ ⟨m' + 1, by omega⟩ = β₀ ⟨m' + 1, by omega⟩ := by
                  dsimp only [Dδ]
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
                  dsimp only [γ]
                  rw [singleTot_eq B (Fin.ext (Nat.add_sub_cancel m' 1) :
                    (⟨m' + 1 - 1, by omega⟩ : Fin (k'' + 1)) = ⟨m', by omega⟩)]
                  rw [cCast_trans, ← cCast_δ B (by omega : m' = m' + 1 - 1)
                    (by omega : k'' + 1 - (m' + 1) = k'' - (m' + 1 - 1)), cCast_trans, hy, cCast_rfl]
                change β₀ ⟨m' + 1, _⟩ - (Dδ B k'' γ ⟨m' + 1, _⟩ + Dd B k'' γ ⟨m' + 1, _⟩) = 0
                rw [hDdγ, add_zero, hDδγ, sub_self]
              · have hβ0p : β₀ p = 0 := hzero p hp_gt
                have hDδγ : Dδ B k'' γ p = 0 := by
                  dsimp only [Dδ]
                  by_cases hp0 : p.1 = 0
                  · simp [hp0]
                  · simp only [hp0, ↓reduceDIte]
                    have hne' : (⟨p.1 - 1, by omega⟩ : Fin (k'' + 1)) ≠ ⟨m', by omega⟩ :=
                      fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [γ]
                    rw [singleTot_ne B hne', map_zero, cCast_zero]
                have hDdγ : Dd B k'' γ p = 0 := by
                  dsimp only [Dd]
                  by_cases hpk : p.1 = k'' + 1
                  · simp [hpk]
                  · simp only [hpk, ↓reduceDIte]
                    have hne' : (⟨p.1, by omega⟩ : Fin (k'' + 1)) ≠ ⟨m', by omega⟩ :=
                      fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [γ]
                    rw [singleTot_ne B hne', map_zero, cCast_zero, smul_zero]
                change β₀ p - (Dδ B k'' γ p + Dd B k'' γ p) = 0
                rw [hβ0p, hDδγ, hDdγ, add_zero, sub_zero]
            exact ih (by omega) β₁ hDβ₁ hzero₁
      have hβ' : D B k' β = rTot B (k' + 1) (ω₁.1 - ω₂.1) := by simpa [map_sub] using hβ
      obtain ⟨η, hη⟩ := hkill k' le_rfl β hβ' (fun p hp => by omega)
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      exact ⟨η, by simp [hη]⟩
  · intro y
    cases k with
    | zero =>
      dsimp only [Cohomology] at y
      have hδ0 : B.δ 0 0 (cCast B rfl (by omega : 0 - 0 = 0) (y.1 ⟨0, Nat.succ_pos 0⟩)) = 0 := by
        have hD := congrArg (fun z => z ⟨1, by omega⟩) (LinearMap.mem_ker.mp y.2)
        change Dδ B 0 y.1 ⟨1, by omega⟩ + Dd B 0 y.1 ⟨1, by omega⟩ = 0 at hD
        have hDd0 : Dd B 0 y.1 ⟨1, by omega⟩ = 0 := by simp [Dd]
        rw [hDd0, add_zero] at hD
        dsimp only [Dδ] at hD
        simp only [one_ne_zero, ↓reduceDIte] at hD
        have h' : cCast B (by omega : 1 - 1 + 1 = 1) (by omega : 0 - (1 - 1) = 0 + 1 - 1)
            (B.δ (1 - 1) (0 - (1 - 1)) (y.1 ⟨1 - 1, by omega⟩)) =
            cCast B (by omega : 1 - 1 + 1 = 1) (by omega : 0 - (1 - 1) = 0 + 1 - 1) 0 := by
          rw [hD, cCast_zero]
        simpa using cCast_inj B _ _ h'
      obtain ⟨ω, hω⟩ := B.row_exact_zero 0 _ hδ0
      have hdω : B.dΩ 0 ω = 0 := by
        apply B.r_inj 1
        have hcomm := LinearMap.congr_fun (B.r_comm_d 0) ω
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hω]
        have hD := congrArg (fun z => z 0) (LinearMap.mem_ker.mp y.2)
        change Dδ B 0 y.1 0 + Dd B 0 y.1 0 = 0 at hD
        have hDδ0 : Dδ B 0 y.1 0 = 0 := by simp [Dδ]
        have hDd0 : Dd B 0 y.1 0 = 0 := by
          rw [← zero_add (Dd B 0 y.1 0), ← hDδ0]
          exact hD
        dsimp only [Dd] at hDd0
        simp only [Fin.val_zero, Nat.zero_ne_add_one, ↓reduceDIte, pow_zero, one_smul] at hDd0
        have h' : cCast B rfl (by omega : 0 - 0 + 1 = 0 + 1 - 0)
            (B.d 0 (0 - 0) (y.1 ⟨0, Nat.succ_pos 0⟩)) = 0 := hDd0
        have h'' := cCast_inj B _ _ (h'.trans (cCast_zero B rfl _).symm)
        rw [← cCast_d B rfl (by omega : 0 - 0 = 0), h'', cCast_zero, map_zero]
      refine ⟨⟨ω, hdω⟩, ?_⟩
      apply Subtype.ext
      funext p
      have hp0 : p = ⟨0, Nat.succ_pos 0⟩ := Fin.eq_zero p
      subst hp0
      have hω' := congrArg (cCast B rfl (by omega : 0 = 0 - 0)) hω
      change singleTot B ⟨0, Nat.succ_pos 0⟩ (cCast B rfl (by omega : 0 = 0 - 0) (B.r 0 ω))
          ⟨0, Nat.succ_pos 0⟩ = y.1 ⟨0, Nat.succ_pos 0⟩
      rw [singleTot_self]
      simpa [cCast_trans] using hω'
    | succ k' =>
      induction y using Submodule.Quotient.induction_on with | _ α =>
      obtain ⟨α', hD', hzero', β, hβ⟩ :=
        row_kill_above B (k' + 1) (k' + 1) le_rfl α.1 (LinearMap.mem_ker.mp α.2) (fun p hp => by omega)
      have hδ0 : B.δ 0 (k' + 1) (cCast B rfl (by omega : k' + 1 - 0 = k' + 1)
          (α' ⟨0, Nat.succ_pos (k' + 1)⟩)) = 0 := by
        have hD1 := congrArg (fun z => z ⟨1, by omega⟩) hD'
        change Dδ B (k' + 1) α' ⟨1, by omega⟩ + Dd B (k' + 1) α' ⟨1, by omega⟩ = 0 at hD1
        have hDd0 : Dd B (k' + 1) α' ⟨1, by omega⟩ = 0 := by
          dsimp only [Dd]
          by_cases hpk : (1 : ℕ) = k' + 2
          · exfalso; omega
          · simp only [hpk, ↓reduceDIte]
            rw [hzero' ⟨1, by omega⟩ one_ne_zero, map_zero, cCast_zero, smul_zero]
        rw [hDd0, add_zero] at hD1
        dsimp only [Dδ] at hD1
        simp only [one_ne_zero, ↓reduceDIte] at hD1
        have h' : cCast B (by omega : 1 - 1 + 1 = 1) (by omega : k' + 1 - (1 - 1) = k' + 2 - 1)
            (B.δ (1 - 1) (k' + 1 - (1 - 1)) (α' ⟨1 - 1, by omega⟩)) = 0 := hD1
        have h'' := cCast_inj B _ _ (h'.trans (cCast_zero B _ _).symm)
        rw [← cCast_δ B rfl (by omega : k' + 1 - 0 = k' + 1), h'', cCast_zero]
      obtain ⟨ω, hω⟩ := B.row_exact_zero (k' + 1) _ hδ0
      have hdω : B.dΩ (k' + 1) ω = 0 := by
        apply B.r_inj (k' + 2)
        have hcomm := LinearMap.congr_fun (B.r_comm_d (k' + 1)) ω
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hω]
        have hD0 : Dδ B (k' + 1) α' ⟨0, Nat.succ_pos (k' + 2)⟩ +
            Dd B (k' + 1) α' ⟨0, Nat.succ_pos (k' + 2)⟩ = 0 :=
          congrArg (fun z => z ⟨0, Nat.succ_pos (k' + 2)⟩) hD'
        dsimp only [Dδ] at hD0
        simp only [↓reduceDIte, zero_add] at hD0
        dsimp only [Dd] at hD0
        simp only [Nat.zero_ne_add_one, ↓reduceDIte, pow_zero, one_smul] at hD0
        have h' : cCast B rfl (by omega : k' + 1 - 0 + 1 = k' + 2 - 0)
            (B.d 0 (k' + 1 - 0) (α' ⟨0, Nat.succ_pos (k' + 1)⟩)) = 0 := hD0
        have h'' := cCast_inj B _ _ (h'.trans (cCast_zero B rfl _).symm)
        rw [← cCast_d B rfl (by omega : k' + 1 - 0 = k' + 1), h'', cCast_zero, map_zero]
      refine ⟨Submodule.Quotient.mk (⟨ω, hdω⟩ : LinearMap.ker (B.dΩ (k' + 1))), ?_⟩
      rw [inducedCohomology_succ_mk]
      dsimp only [Cohomology]
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨-β, ?_⟩
      rw [map_neg]
      change -(D B k' β) = rTot B (k' + 1) ω - α.1
      funext p
      by_cases hp0 : p.1 = 0
      · have hp_fin : p = ⟨0, Nat.succ_pos (k' + 1)⟩ := by ext; exact hp0
        subst hp_fin
        have hα' : rTot B (k' + 1) ω ⟨0, Nat.succ_pos (k' + 1)⟩ =
            α' ⟨0, Nat.succ_pos (k' + 1)⟩ := by
          dsimp only [rTot, LinearMap.coe_mk, AddHom.coe_mk]
          rw [singleTot_self, hω, cCast_trans, cCast_rfl]
        have hβ0 := congrArg (fun z => z ⟨0, Nat.succ_pos (k' + 1)⟩) hβ
        simp only [Pi.sub_apply] at hβ0
        simp only [Pi.sub_apply, Pi.neg_apply, hα', ← hβ0]
        abel
      · have hne : p ≠ ⟨0, Nat.succ_pos (k' + 1)⟩ := fun h => hp0 (congrArg Fin.val h)
        have hrt0 : rTot B (k' + 1) ω p = 0 := singleTot_ne B hne _
        have hα'0 : α' p = 0 := hzero' p hp0
        have hβp := congrArg (fun z => z p) hβ
        simp only [Pi.sub_apply, hα'0, sub_zero] at hβp
        simp only [Pi.sub_apply, Pi.neg_apply, hrt0, zero_sub, ← hβp]

/-- Upward induction lemma for column exactness: any cocycle `α : Tot B k` can be replaced by a
cohomologous cocycle supported at `p = k`. -/
lemma col_kill_below_aux :
    ∀ (k r : ℕ), r ≤ k →
      ∀ (α : Tot B k), D B k α = 0 → (∀ p : Fin (k + 1), p.1 < k - r → α p = 0) →
        ∃ (α' : Tot B k), D B k α' = 0 ∧ (∀ p : Fin (k + 1), p.1 ≠ k → α' p = 0) ∧
          (match k with
           | 0 => α = α'
           | k' + 1 => ∃ β : Tot B k', α - α' = D B k' β) := by
  intro k r
  induction r with
  | zero =>
    intro _ α hD hzero
    refine ⟨α, hD, fun p hp => hzero p (by omega), ?_⟩
    cases k with
    | zero => rfl
    | succ k' => exact ⟨0, by simp⟩
  | succ r' ih =>
    intro hr α hD hzero
    cases k with
    | zero => omega
    | succ k' =>
      let p₀ : ℕ := k' - r'
      have hp₀_lt : p₀ < k' + 1 := by omega
      have hDp : Dδ B (k' + 1) α ⟨p₀, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp₀_lt)⟩ +
          Dd B (k' + 1) α ⟨p₀, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp₀_lt)⟩ = 0 :=
        congrArg (fun z => z ⟨p₀, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp₀_lt)⟩) hD
      have hDδ0 : Dδ B (k' + 1) α ⟨p₀, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp₀_lt)⟩ = 0 := by
        dsimp only [Dδ]
        by_cases hp0 : p₀ = 0
        · simp [hp0]
        · simp only [hp0, ↓reduceDIte]
          rw [hzero ⟨p₀ - 1, by omega⟩ (by dsimp; omega), map_zero, cCast_zero]
      rw [hDδ0, zero_add] at hDp
      dsimp only [Dd] at hDp
      have hpk : p₀ ≠ k' + 2 := by omega
      simp only [hpk, ↓reduceDIte] at hDp
      have h0_smul : cCast B rfl (by omega : k' + 1 - p₀ + 1 = k' + 2 - p₀)
          (B.d p₀ (k' + 1 - p₀) (α ⟨p₀, by omega⟩)) = 0 := by
        have := congrArg (((-1 : ℝ) ^ p₀) • ·) hDp
        rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero]
          at this
        exact this
      have hd0 : B.d p₀ (k' + 1 - p₀) (α ⟨p₀, by omega⟩) = 0 := by
        have h' : cCast B rfl (by omega : k' + 1 - p₀ + 1 = k' + 2 - p₀)
            (B.d p₀ (k' + 1 - p₀) (α ⟨p₀, by omega⟩)) =
            cCast B rfl (by omega : k' + 1 - p₀ + 1 = k' + 2 - p₀) 0 := by
          rw [h0_smul, cCast_zero]
        exact cCast_inj B _ _ h'
      have hq_eq : k' + 1 - p₀ = (k' - p₀) + 1 := by omega
      have hd0' : B.d p₀ ((k' - p₀) + 1)
          (cCast B rfl hq_eq (α ⟨p₀, by omega⟩)) = 0 := by
        rw [← cCast_d B rfl hq_eq, hd0, cCast_zero]
      obtain ⟨y, hy⟩ := B.col_exact_succ p₀ (k' - p₀) _ hd0'
      let γ : Tot B k' := singleTot B ⟨p₀, hp₀_lt⟩ ((-1 : ℝ) ^ p₀ • y)
      let α₁ : Tot B (k' + 1) := α - D B k' γ
      have hD₁ : D B (k' + 1) α₁ = 0 := by
        rw [map_sub, hD]
        have h0 := LinearMap.congr_fun (D_comp_D B k') γ
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        rw [h0, sub_zero]
      have hzero₁ : ∀ p : Fin (k' + 2), p.1 < k' + 1 - r' → α₁ p = 0 := by
        intro p hp
        simp only [α₁, Pi.sub_apply]
        rcases show p.1 < p₀ ∨ p.1 = p₀ by omega with hp_lt | hp_eq
        · have hαp : α p = 0 := hzero p (by omega)
          have hDδγ : Dδ B k' γ p = 0 := by
            dsimp only [Dδ]
            by_cases hp0 : p.1 = 0
            · simp [hp0]
            · simp only [hp0, ↓reduceDIte]
              have hne : (⟨p.1 - 1, by omega⟩ : Fin (k' + 1)) ≠ ⟨p₀, hp₀_lt⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [γ]
              rw [singleTot_ne B hne, map_zero, cCast_zero]
          have hDdγ : Dd B k' γ p = 0 := by
            dsimp only [Dd]
            by_cases hpk' : p.1 = k' + 1
            · simp [hpk']
            · simp only [hpk', ↓reduceDIte]
              have hne : (⟨p.1, by omega⟩ : Fin (k' + 1)) ≠ ⟨p₀, hp₀_lt⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [γ]
              rw [singleTot_ne B hne, map_zero, cCast_zero, smul_zero]
          change α p - (Dδ B k' γ p + Dd B k' γ p) = 0
          rw [hαp, hDδγ, hDdγ, add_zero, sub_zero]
        · have hp_fin : p = ⟨p₀, by omega⟩ := by ext; exact hp_eq
          rw [hp_fin]
          have hDδγ : Dδ B k' γ ⟨p₀, by omega⟩ = 0 := by
            dsimp only [Dδ]
            by_cases hp0 : p₀ = 0
            · simp [hp0]
            · simp only [hp0, ↓reduceDIte]
              have hne : (⟨p₀ - 1, by omega⟩ : Fin (k' + 1)) ≠ ⟨p₀, hp₀_lt⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [γ]
              rw [singleTot_ne B hne, map_zero, cCast_zero]
          have hDdγ : Dd B k' γ ⟨p₀, by omega⟩ = α ⟨p₀, by omega⟩ := by
            dsimp only [Dd]
            have hpk' : p₀ ≠ k' + 1 := by omega
            simp only [hpk', ↓reduceDIte]
            dsimp only [γ]
            rw [singleTot_self, map_smul, cCast_smul, smul_smul, ← pow_add, ← two_mul,
              pow_mul, neg_one_sq, one_pow, one_smul, hy, cCast_trans, cCast_rfl]
          change α ⟨p₀, _⟩ - (Dδ B k' γ ⟨p₀, _⟩ + Dd B k' γ ⟨p₀, _⟩) = 0
          rw [hDδγ, zero_add, hDdγ, sub_self]
      obtain ⟨α', hD', hzero', β, hβ⟩ := ih (by omega) α₁ hD₁ hzero₁
      refine ⟨α', hD', hzero', γ + β, ?_⟩
      rw [map_add, ← hβ]
      simp only [α₁]
      abel

lemma col_kill_below :
    ∀ (k m : ℕ), m ≤ k →
      ∀ (α : Tot B k), D B k α = 0 → (∀ p : Fin (k + 1), p.1 < m → α p = 0) →
        ∃ (α' : Tot B k), D B k α' = 0 ∧ (∀ p : Fin (k + 1), p.1 ≠ k → α' p = 0) ∧
          (match k with
           | 0 => α = α'
           | k' + 1 => ∃ β : Tot B k', α - α' = D B k' β) := by
  intro k m hm α hD hzero
  exact col_kill_below_aux B k (k - m) (Nat.sub_le k m) α hD fun p hp => hzero p (by omega)

/-- **Column-exactness implies `ιTot` is a quasi-isomorphism**: `H^k_{Čech}(𝒰, ℝ) ≃ₗ[ℝ] H^k(Tot)`. -/
noncomputable def cech_iso_tot (k : ℕ) :
    Cohomology B.Cech B.δC k ≃ₗ[ℝ] Cohomology (Tot B) (D B) k := by
  refine quasiIsoEquiv (ιTot B) (D_comp_ιTot B) k ?_ ?_
  · cases k with
    | zero =>
      intro c₁ c₂ h
      apply Subtype.ext
      apply B.ι_inj 0
      have h0 := congrArg (fun x => x.1 ⟨0, Nat.succ_pos 0⟩) h
      change singleTot B ⟨0, Nat.succ_pos 0⟩ (cCast B rfl (by omega : 0 = 0 - 0) (B.ι 0 c₁.1))
          ⟨0, Nat.succ_pos 0⟩ =
        singleTot B ⟨0, Nat.succ_pos 0⟩ (cCast B rfl (by omega : 0 = 0 - 0) (B.ι 0 c₂.1))
          ⟨0, Nat.succ_pos 0⟩ at h0
      rw [singleTot_self, singleTot_self] at h0
      exact cCast_inj B rfl _ h0
    | succ k' =>
      intro x₁ x₂ h
      induction x₁ using Submodule.Quotient.induction_on with | _ c₁ =>
      induction x₂ using Submodule.Quotient.induction_on with | _ c₂ =>
      rw [inducedCohomology_succ_mk, inducedCohomology_succ_mk] at h
      dsimp only [Cohomology] at h ⊢
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at h
      rcases h with ⟨β, hβ⟩
      have hkill : ∀ (r : ℕ), r ≤ k' →
          ∀ (β₀ : Tot B k'), D B k' β₀ = ιTot B (k' + 1) (c₁.1 - c₂.1) →
            (∀ p : Fin (k' + 1), p.1 < k' - r → β₀ p = 0) →
            ∃ η : B.Cech k', B.δC k' η = c₁.1 - c₂.1 := by
        intro r
        induction r with
        | zero =>
          intro _ β₀ hDβ hzero
          have hd0 : B.d k' 0 (cCast B rfl (by omega : k' - k' = 0)
              (β₀ ⟨k', Nat.lt_succ_self k'⟩)) = 0 := by
            have hDk := congrArg (fun z => z ⟨k', by omega⟩) hDβ
            have hne : (⟨k', by omega⟩ : Fin (k' + 2)) ≠ ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ :=
              fun h => absurd (congrArg Fin.val h) (by dsimp; omega)
            dsimp only [ιTot, LinearMap.coe_mk, AddHom.coe_mk] at hDk
            rw [singleTot_ne B hne] at hDk
            change Dδ B k' β₀ ⟨k', by omega⟩ + Dd B k' β₀ ⟨k', by omega⟩ = 0 at hDk
            have hDδ0 : Dδ B k' β₀ ⟨k', by omega⟩ = 0 := by
              dsimp only [Dδ]
              by_cases hp0 : k' = 0
              · simp [hp0]
              · simp only [hp0, ↓reduceDIte]
                rw [hzero ⟨k' - 1, by omega⟩ (by dsimp; omega), map_zero, cCast_zero]
            rw [hDδ0, zero_add] at hDk
            dsimp only [Dd] at hDk
            have hpk : k' ≠ k' + 1 := by omega
            simp only [hpk, ↓reduceDIte] at hDk
            have h0_smul : cCast B rfl (by omega : k' - k' + 1 = k' + 1 - k')
                (B.d k' (k' - k') (β₀ ⟨k', Nat.lt_succ_self k'⟩)) = 0 := by
              have := congrArg (((-1 : ℝ) ^ k') • ·) hDk
              rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero]
                at this
              exact this
            have hd_raw := cCast_inj B _ _ (h0_smul.trans (cCast_zero B rfl _).symm)
            rw [← cCast_d B rfl (by omega : k' - k' = 0), hd_raw, cCast_zero]
          obtain ⟨η, hη⟩ := B.col_exact_zero k' _ hd0
          refine ⟨η, B.ι_inj (k' + 1) ?_⟩
          have hDk1 : D B k' β₀ ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ =
              ιTot B (k' + 1) (c₁.1 - c₂.1) ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ :=
            congrArg (fun z => z ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩) hDβ
          have hDd0 : Dd B k' β₀ ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ = 0 := by simp [Dd]
          change Dδ B k' β₀ ⟨k' + 1, _⟩ + Dd B k' β₀ ⟨k' + 1, _⟩ = _ at hDk1
          rw [hDd0, add_zero] at hDk1
          dsimp only [Dδ, ιTot, LinearMap.coe_mk, AddHom.coe_mk] at hDk1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, singleTot_self]
            at hDk1
          have haux : ∀ (j : ℕ) (hj : j = k'),
              cCast B (by omega : j + 1 = k' + 1) (by omega : k' - j = k' + 1 - (k' + 1))
                (B.δ j (k' - j) (β₀ ⟨j, by omega⟩)) =
              cCast B rfl (by omega : 0 = k' + 1 - (k' + 1)) (B.ι (k' + 1) (c₁.1 - c₂.1)) →
              B.δ k' 0 (cCast B rfl (by omega : k' - k' = 0) (β₀ ⟨k', Nat.lt_succ_self k'⟩)) =
                B.ι (k' + 1) (c₁.1 - c₂.1) := by
            intro j hj h
            subst hj
            have h' := congrArg (cCast B rfl (by omega : j + 1 - (j + 1) = 0)) h
            rw [cCast_trans, cCast_trans, cCast_rfl, cCast_δ B rfl (by omega : j - j = 0)] at h'
            exact h'
          have h1 := haux (k' + 1 - 1) (by omega) hDk1
          have hcomm := LinearMap.congr_fun (B.ι_comm_δ k') η
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm, hη]
          exact h1
        | succ r' ih =>
          intro hr β₀ hDβ hzero
          cases k' with
          | zero => omega
          | succ k'' =>
            let p₀ : ℕ := k'' - r'
            have hp₀_lt : p₀ < k'' + 2 := by omega
            have hDp : D B (k'' + 1) β₀ ⟨p₀, by omega⟩ =
                ιTot B (k'' + 2) (c₁.1 - c₂.1) ⟨p₀, by omega⟩ :=
              congrArg (fun z => z ⟨p₀, by omega⟩) hDβ
            have hne : (⟨p₀, by omega⟩ : Fin (k'' + 3)) ≠ ⟨k'' + 2, Nat.lt_succ_self (k'' + 2)⟩ :=
              fun h => absurd (congrArg Fin.val h) (by dsimp; omega)
            dsimp only [ιTot, LinearMap.coe_mk, AddHom.coe_mk] at hDp
            rw [singleTot_ne B hne] at hDp
            change Dδ B (k'' + 1) β₀ ⟨p₀, by omega⟩ + Dd B (k'' + 1) β₀ ⟨p₀, by omega⟩ = 0 at hDp
            have hDδ0 : Dδ B (k'' + 1) β₀ ⟨p₀, by omega⟩ = 0 := by
              dsimp only [Dδ]
              by_cases hp0 : p₀ = 0
              · simp [hp0]
              · simp only [hp0, ↓reduceDIte]
                rw [hzero ⟨p₀ - 1, by omega⟩ (by simp; omega), map_zero, cCast_zero]
            rw [hDδ0, zero_add] at hDp
            dsimp only [Dd] at hDp
            have hpk : p₀ ≠ k'' + 2 := by omega
            simp only [hpk, ↓reduceDIte] at hDp
            have h0_smul : cCast B rfl (by omega : k'' + 1 - p₀ + 1 = k'' + 2 - p₀)
                (B.d p₀ (k'' + 1 - p₀) (β₀ ⟨p₀, hp₀_lt⟩)) = 0 := by
              have := congrArg (((-1 : ℝ) ^ p₀) • ·) hDp
              rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero]
                at this
              exact this
            have hd0 : B.d p₀ (k'' + 1 - p₀) (β₀ ⟨p₀, hp₀_lt⟩) = 0 := by
              have h' : cCast B rfl (by omega : k'' + 1 - p₀ + 1 = k'' + 2 - p₀)
                  (B.d p₀ (k'' + 1 - p₀) (β₀ ⟨p₀, hp₀_lt⟩)) =
                  cCast B rfl (by omega : k'' + 1 - p₀ + 1 = k'' + 2 - p₀) 0 := by
                rw [h0_smul, cCast_zero]
              exact cCast_inj B _ _ h'
            have hq_eq : k'' + 1 - p₀ = (k'' - p₀) + 1 := by omega
            have hd0' : B.d p₀ ((k'' - p₀) + 1)
                (cCast B rfl hq_eq (β₀ ⟨p₀, hp₀_lt⟩)) = 0 := by
              rw [← cCast_d B rfl hq_eq, hd0, cCast_zero]
            obtain ⟨y, hy⟩ := B.col_exact_succ p₀ (k'' - p₀) _ hd0'
            let γ : Tot B k'' := singleTot B ⟨p₀, by omega⟩ ((-1 : ℝ) ^ p₀ • y)
            let β₁ : Tot B (k'' + 1) := β₀ - D B k'' γ
            have hDβ₁ : D B (k'' + 1) β₁ = ιTot B (k'' + 2) (c₁.1 - c₂.1) := by
              rw [map_sub, hDβ]
              have h0 := LinearMap.congr_fun (D_comp_D B k'') γ
              simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
              rw [h0, sub_zero]
            have hzero₁ : ∀ p : Fin (k'' + 2), p.1 < k'' + 1 - r' → β₁ p = 0 := by
              intro p hp
              simp only [β₁, Pi.sub_apply]
              rcases show p.1 < p₀ ∨ p.1 = p₀ by omega with hp_lt | hp_eq
              · have hβ0p : β₀ p = 0 := hzero p (by omega)
                have hDδγ : Dδ B k'' γ p = 0 := by
                  dsimp only [Dδ]
                  by_cases hp0 : p.1 = 0
                  · simp [hp0]
                  · simp only [hp0, ↓reduceDIte]
                    have hne' : (⟨p.1 - 1, by omega⟩ : Fin (k'' + 1)) ≠ ⟨p₀, by omega⟩ :=
                      fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [γ]
                    rw [singleTot_ne B hne', map_zero, cCast_zero]
                have hDdγ : Dd B k'' γ p = 0 := by
                  dsimp only [Dd]
                  by_cases hpk' : p.1 = k'' + 1
                  · simp [hpk']
                  · simp only [hpk', ↓reduceDIte]
                    have hne' : (⟨p.1, by omega⟩ : Fin (k'' + 1)) ≠ ⟨p₀, by omega⟩ :=
                      fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [γ]
                    rw [singleTot_ne B hne', map_zero, cCast_zero, smul_zero]
                change β₀ p - (Dδ B k'' γ p + Dd B k'' γ p) = 0
                rw [hβ0p, hDδγ, hDdγ, add_zero, sub_zero]
              · have hp_fin : p = ⟨p₀, by omega⟩ := by ext; exact hp_eq
                rw [hp_fin]
                have hDδγ : Dδ B k'' γ ⟨p₀, by omega⟩ = 0 := by
                  dsimp only [Dδ]
                  by_cases hp0 : p₀ = 0
                  · simp [hp0]
                  · simp only [hp0, ↓reduceDIte]
                    have hne' : (⟨p₀ - 1, by omega⟩ : Fin (k'' + 1)) ≠ ⟨p₀, by omega⟩ :=
                      fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [γ]
                    rw [singleTot_ne B hne', map_zero, cCast_zero]
                have hDdγ : Dd B k'' γ ⟨p₀, by omega⟩ = β₀ ⟨p₀, hp₀_lt⟩ := by
                  dsimp only [Dd]
                  have hpk' : p₀ ≠ k'' + 1 := by omega
                  simp only [hpk', ↓reduceDIte]
                  dsimp only [γ]
                  rw [singleTot_self, map_smul, cCast_smul, smul_smul, ← pow_add, ← two_mul,
                    pow_mul, neg_one_sq, one_pow, one_smul, hy, cCast_trans, cCast_rfl]
                change β₀ ⟨p₀, _⟩ - (Dδ B k'' γ ⟨p₀, _⟩ + Dd B k'' γ ⟨p₀, _⟩) = 0
                rw [hDδγ, zero_add, hDdγ, sub_self]
            exact ih (by omega) β₁ hDβ₁ hzero₁
      have hβ' : D B k' β = ιTot B (k' + 1) (c₁.1 - c₂.1) := by simpa [map_sub] using hβ
      obtain ⟨η, hη⟩ := hkill k' le_rfl β hβ' (fun p hp => by omega)
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      exact ⟨η, by simp [hη]⟩
  · intro y
    cases k with
    | zero =>
      dsimp only [Cohomology] at y
      have hd0 : B.d 0 0 (cCast B rfl (by omega : 0 - 0 = 0) (y.1 ⟨0, Nat.succ_pos 0⟩)) = 0 := by
        have hD : Dδ B 0 y.1 ⟨0, Nat.succ_pos 1⟩ + Dd B 0 y.1 ⟨0, Nat.succ_pos 1⟩ = 0 :=
          congrArg (fun z => z ⟨0, Nat.succ_pos 1⟩) (LinearMap.mem_ker.mp y.2)
        dsimp only [Dδ] at hD
        simp only [↓reduceDIte, zero_add] at hD
        dsimp only [Dd] at hD
        simp only [Nat.zero_ne_add_one, ↓reduceDIte, pow_zero, one_smul] at hD
        have h' : cCast B rfl (by omega : 0 - 0 + 1 = 0 + 1 - 0)
            (B.d 0 (0 - 0) (y.1 ⟨0, Nat.succ_pos 0⟩)) = 0 := hD
        have h'' := cCast_inj B _ _ (h'.trans (cCast_zero B rfl _).symm)
        rw [← cCast_d B rfl (by omega : 0 - 0 = 0), h'', cCast_zero]
      obtain ⟨c, hc⟩ := B.col_exact_zero 0 _ hd0
      have hδc : B.δC 0 c = 0 := by
        apply B.ι_inj 1
        have hcomm := LinearMap.congr_fun (B.ι_comm_δ 0) c
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hc]
        have hD := congrArg (fun z => z ⟨1, by omega⟩) (LinearMap.mem_ker.mp y.2)
        change Dδ B 0 y.1 ⟨1, by omega⟩ + Dd B 0 y.1 ⟨1, by omega⟩ = 0 at hD
        have hDd0 : Dd B 0 y.1 ⟨1, by omega⟩ = 0 := by simp [Dd]
        rw [hDd0, add_zero] at hD
        dsimp only [Dδ] at hD
        simp only [one_ne_zero, ↓reduceDIte] at hD
        have h' : cCast B (by omega : 1 - 1 + 1 = 1) (by omega : 0 - (1 - 1) = 0 + 1 - 1)
            (B.δ (1 - 1) (0 - (1 - 1)) (y.1 ⟨1 - 1, by omega⟩)) =
            cCast B (by omega : 1 - 1 + 1 = 1) (by omega : 0 - (1 - 1) = 0 + 1 - 1) 0 := by
          rw [hD, cCast_zero]
        simpa using cCast_inj B _ _ h'
      refine ⟨⟨c, hδc⟩, ?_⟩
      apply Subtype.ext
      funext p
      have hp0 : p = ⟨0, Nat.succ_pos 0⟩ := Fin.eq_zero p
      subst hp0
      change singleTot B ⟨0, Nat.succ_pos 0⟩ (cCast B rfl (by omega : 0 = 0 - 0) (B.ι 0 c))
          ⟨0, Nat.succ_pos 0⟩ = y.1 ⟨0, Nat.succ_pos 0⟩
      rw [singleTot_self, hc, cCast_trans, cCast_rfl]
    | succ k' =>
      induction y using Submodule.Quotient.induction_on with | _ α =>
      obtain ⟨α', hD', hzero', β, hβ⟩ :=
        col_kill_below B (k' + 1) 0 (Nat.zero_le _) α.1 (LinearMap.mem_ker.mp α.2)
          (fun p hp => by omega)
      have hd0 : B.d (k' + 1) 0 (cCast B rfl (by omega : k' + 1 - (k' + 1) = 0)
          (α' ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩)) = 0 := by
        have hDk := congrArg (fun z => z ⟨k' + 1, by omega⟩) hD'
        change Dδ B (k' + 1) α' ⟨k' + 1, by omega⟩ + Dd B (k' + 1) α' ⟨k' + 1, by omega⟩ = 0 at hDk
        have hDδ0 : Dδ B (k' + 1) α' ⟨k' + 1, by omega⟩ = 0 := by
          dsimp only [Dδ]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          rw [hzero' ⟨k' + 1 - 1, by omega⟩ (by dsimp; omega), map_zero, cCast_zero]
        rw [hDδ0, zero_add] at hDk
        dsimp only [Dd] at hDk
        have hpk : k' + 1 ≠ k' + 2 := by omega
        simp only [hpk, ↓reduceDIte] at hDk
        have h0_smul : cCast B rfl (by omega : k' + 1 - (k' + 1) + 1 = k' + 2 - (k' + 1))
            (B.d (k' + 1) (k' + 1 - (k' + 1)) (α' ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩)) = 0 := by
          have := congrArg (((-1 : ℝ) ^ (k' + 1)) • ·) hDk
          rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_zero]
            at this
          exact this
        have hd_raw := cCast_inj B _ _ (h0_smul.trans (cCast_zero B rfl _).symm)
        rw [← cCast_d B rfl (by omega : k' + 1 - (k' + 1) = 0), hd_raw, cCast_zero]
      obtain ⟨c, hc⟩ := B.col_exact_zero (k' + 1) _ hd0
      have hδc : B.δC (k' + 1) c = 0 := by
        apply B.ι_inj (k' + 2)
        have hcomm := LinearMap.congr_fun (B.ι_comm_δ (k' + 1)) c
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hc]
        have hDk2 := congrArg (fun z => z ⟨k' + 2, Nat.lt_succ_self (k' + 2)⟩) hD'
        change Dδ B (k' + 1) α' ⟨k' + 2, _⟩ + Dd B (k' + 1) α' ⟨k' + 2, _⟩ = 0 at hDk2
        have hDd0 : Dd B (k' + 1) α' ⟨k' + 2, Nat.lt_succ_self (k' + 2)⟩ = 0 := by simp [Dd]
        rw [hDd0, add_zero] at hDk2
        dsimp only [Dδ] at hDk2
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte] at hDk2
        have hδ_raw := cCast_inj B _ _ (hDk2.trans (cCast_zero B _ _).symm)
        have haux : ∀ (j : ℕ) (hj : j = k' + 1),
            B.δ j (k' + 1 - j) (α' ⟨j, by omega⟩) = 0 →
            B.δ (k' + 1) (k' + 1 - (k' + 1)) (α' ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩) = 0 := by
          intro j hj h; subst hj; exact h
        have hδ_raw' := haux (k' + 2 - 1) (by omega) hδ_raw
        rw [← cCast_δ B rfl (by omega : k' + 1 - (k' + 1) = 0), hδ_raw', cCast_zero, map_zero]
      refine ⟨Submodule.Quotient.mk (⟨c, hδc⟩ : LinearMap.ker (B.δC (k' + 1))), ?_⟩
      rw [inducedCohomology_succ_mk]
      dsimp only [Cohomology]
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨-β, ?_⟩
      rw [map_neg]
      change -(D B k' β) = ιTot B (k' + 1) c - α.1
      funext p
      by_cases hpk : p.1 = k' + 1
      · have hp_fin : p = ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := by ext; exact hpk
        subst hp_fin
        have hα' : ιTot B (k' + 1) c ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ =
            α' ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := by
          dsimp only [ιTot, LinearMap.coe_mk, AddHom.coe_mk]
          rw [singleTot_self, hc, cCast_trans, cCast_rfl]
        have hβk := congrArg (fun z => z ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩) hβ
        simp only [Pi.sub_apply] at hβk
        simp only [Pi.sub_apply, Pi.neg_apply, hα', ← hβk]
        abel
      · have hne : p ≠ ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := fun h => hpk (congrArg Fin.val h)
        have hit0 : ιTot B (k' + 1) c p = 0 := singleTot_ne B hne _
        have hα'0 : α' p = 0 := hzero' p hpk
        have hβp := congrArg (fun z => z p) hβ
        simp only [Pi.sub_apply, hα'0, sub_zero] at hβp
        simp only [Pi.sub_apply, Pi.neg_apply, hit0, zero_sub, ← hβp]

/-- **De Rham's Theorem** (Bott-Tu Čech-de Rham isomorphism):
for any Čech-de Rham bicomplex `B` (arising from a good open cover `𝒰` on `M` with partition of
unity and Poincaré lemma on finite intersections), de Rham cohomology is linearly isomorphic to
Čech cohomology: `H^k_{dR}(M) ≃ₗ[ℝ] H^k_{Čech}(𝒰, ℝ)`. -/
noncomputable def de_rham_theorem (k : ℕ) :
    Cohomology B.Ω B.dΩ k ≃ₗ[ℝ] Cohomology B.Cech B.δC k :=
  (deRham_iso_tot B k).trans (cech_iso_tot B k).symm

end TotalComplex

end Bicomplex

end DeRhamTheorem
