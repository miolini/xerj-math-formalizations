module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring

/-!
# Grothendieck-Hirzebruch-Riemann-Roch Theorem (Functoriality Reduction)

We formalize Grothendieck's functoriality reduction for the
Grothendieck-Riemann-Roch (GRR) theorem:
1. Given a category `C` with Grothendieck rings `K₀ X`, cohomology rings `H X`,
   Chern character `ch : K₀ X →+* H X`, Todd classes `Td_T X : H X`, pullbacks,
   and pushforwards `kPush`, `hPush` satisfying functoriality and the projection
   formula `hPush f (α * hPull f β) = hPush f α * β`:
   - `grr_id`: GRR holds for identity morphisms `𝟙 X`.
   - `grr_comp`: GRR is closed under composition `f ≫ g`.
   - `grr_of_factorization`: GRR for `f = i ≫ p` reduces to `i` and `p`
     (closed immersions and projections).
   - `grr_of_relative`: the relative GRR identity `ch (f_! E) = f_* (ch E * Td_rel)`
     implies `HoldsGRR f` whenever `Td_T X = Td_rel * f^* Td_T Y`.
   - `grr_finite_cover`: GRR holds for étale / finite covers where `T_{X/Y} = 0`
     (`Td_T X = f^* Td_T Y`) and `ch (f_! E) = f_* (ch E)`.
2. Concrete verification `grr_projLine_to_pt` for `ℙ¹ → pt` and all line bundles
   `𝒪(k)` (`k : ℤ`), recovering `χ(ℙ¹, 𝒪(k)) = k + 1 = ∫ ch(𝒪(k)) Td(T_{ℙ¹})`.
-/

@[expose] public section

namespace GrothendieckRiemannRoch

open CategoryTheory

/-- Functorial data for Grothendieck-Riemann-Roch on a category `C`:
Grothendieck rings `K₀`, cohomology rings `H`, Chern character `ch`, Todd class `Td_T`,
pullbacks, and pushforwards satisfying functoriality and the projection formula. -/
structure GRRData (C : Type*) [Category C] where
  K₀ : C → Type*
  H : C → Type*
  [instK₀ : ∀ X, CommRing (K₀ X)]
  [instH : ∀ X, CommRing (H X)]
  ch : ∀ {X : C}, K₀ X →+* H X
  Td_T : ∀ X : C, H X
  hPull : ∀ {X Y : C}, (X ⟶ Y) → H Y →+* H X
  kPush : ∀ {X Y : C}, (X ⟶ Y) → K₀ X →+ K₀ Y
  hPush : ∀ {X Y : C}, (X ⟶ Y) → H X →+ H Y
  kPush_id : ∀ {X : C} (E : K₀ X), kPush (𝟙 X) E = E
  hPush_id : ∀ {X : C} (α : H X), hPush (𝟙 X) α = α
  kPush_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (E : K₀ X),
    kPush (f ≫ g) E = kPush g (kPush f E)
  hPush_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (α : H X),
    hPush (f ≫ g) α = hPush g (hPush f α)
  proj_formula : ∀ {X Y : C} (f : X ⟶ Y) (α : H X) (β : H Y),
    hPush f (α * hPull f β) = hPush f α * β

attribute [instance] GRRData.instK₀ GRRData.instH

/-- The Grothendieck-Riemann-Roch identity for a morphism `f : X ⟶ Y`:
`ch (f_! E) * Td(T_Y) = f_* (ch E * Td(T_X))` for all `E : K₀ X`. -/
def HoldsGRR {C : Type*} [Category C] (D : GRRData C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ E : D.K₀ X, D.ch (D.kPush f E) * D.Td_T Y = D.hPush f (D.ch E * D.Td_T X)

/-- GRR holds for every identity morphism `𝟙 X`. -/
theorem grr_id {C : Type*} [Category C] (D : GRRData C) (X : C) :
    HoldsGRR D (𝟙 X) := by
  intro E
  rw [D.kPush_id, D.hPush_id]

/-- **Composition closure of GRR**:
if `HoldsGRR D f` and `HoldsGRR D g`, then `HoldsGRR D (f ≫ g)`. -/
theorem grr_comp {C : Type*} [Category C] (D : GRRData C)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HoldsGRR D f) (hg : HoldsGRR D g) :
    HoldsGRR D (f ≫ g) := by
  intro E
  calc D.ch (D.kPush (f ≫ g) E) * D.Td_T Z
      = D.ch (D.kPush g (D.kPush f E)) * D.Td_T Z := by rw [D.kPush_comp]
    _ = D.hPush g (D.ch (D.kPush f E) * D.Td_T Y) := hg (D.kPush f E)
    _ = D.hPush g (D.hPush f (D.ch E * D.Td_T X)) := by rw [hf E]
    _ = D.hPush (f ≫ g) (D.ch E * D.Td_T X) := (D.hPush_comp f g _).symm

/-- **Grothendieck's factorization reduction**:
if `f : X ⟶ Y` factors as `f = i ≫ p` (for instance, a closed immersion `i : X ⟶ P`
followed by a projection `p : P ⟶ Y`) and GRR holds for `i` and `p`, then GRR holds for `f`. -/
theorem grr_of_factorization {C : Type*} [Category C] (D : GRRData C)
    {X P Y : C} {f : X ⟶ Y} (i : X ⟶ P) (p : P ⟶ Y) (hfac : f = i ≫ p)
    (hi : HoldsGRR D i) (hp : HoldsGRR D p) :
    HoldsGRR D f := by
  rw [hfac]
  exact grr_comp D hi hp

/-- **Relative tangent sequence form of GRR**:
if `Td(T_X) = Td_rel * f^* Td(T_Y)` and the relative GRR identity
`ch (f_! E) = f_* (ch E * Td_rel)` holds, then `HoldsGRR D f` follows from
the projection formula. -/
theorem grr_of_relative {C : Type*} [Category C] (D : GRRData C)
    {X Y : C} (f : X ⟶ Y) (Td_rel : D.H X)
    (hTd : D.Td_T X = Td_rel * D.hPull f (D.Td_T Y))
    (hrel : ∀ E : D.K₀ X, D.ch (D.kPush f E) = D.hPush f (D.ch E * Td_rel)) :
    HoldsGRR D f := by
  intro E
  rw [hrel E, hTd, ← D.proj_formula, mul_assoc]

/-- **GRR for finite-degree étale covers**:
when `T_{X/Y} = 0` (`Td_T X = f^* Td_T Y`) and `ch (f_! E) = f_* (ch E)`,
`HoldsGRR D f` holds by the projection formula. -/
theorem grr_finite_cover {C : Type*} [Category C] (D : GRRData C)
    {X Y : C} (f : X ⟶ Y)
    (hTd : D.Td_T X = D.hPull f (D.Td_T Y))
    (hch : ∀ E : D.K₀ X, D.ch (D.kPush f E) = D.hPush f (D.ch E)) :
    HoldsGRR D f := by
  refine grr_of_relative D f 1 (by rw [hTd, one_mul]) ?_
  intro E
  rw [mul_one, hch E]

section ProjLine

/-- Truncated cohomology ring `ℚ[h] / (h²)` of `ℙ¹`, represented as pairs `(a, b) : ℚ × ℚ`
standing for `a + b · h` with `h² = 0`. -/
def hProjLineMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- Chern character of `𝒪(k)` on `ℙ¹` in `ℚ[h] / (h²)`: `ch(𝒪(k)) = 1 + k · h`. -/
def chLineBundle (k : ℤ) : ℚ × ℚ :=
  (1, (k : ℚ))

/-- Todd class of the tangent bundle `T_{ℙ¹}` in `ℚ[h] / (h²)`: `Td(T_{ℙ¹}) = 1 + h`. -/
def tdProjLine : ℚ × ℚ :=
  (1, 1)

/-- Cohomology pushforward `∫_{ℙ¹} : H^*(ℙ¹) → ℚ` extracts the degree-1 coefficient `b`
of `a + b · h`. -/
def pushProjLine (x : ℚ × ℚ) : ℚ :=
  x.2

/-- **GRR for `ℙ¹ → pt`** on every line bundle `𝒪(k)` (`k : ℤ`):
`∫_{ℙ¹} ch(𝒪(k)) · Td(T_{ℙ¹}) = (k + 1) = χ(ℙ¹, 𝒪(k))`. -/
theorem grr_projLine_to_pt (k : ℤ) :
    pushProjLine (hProjLineMul (chLineBundle k) tdProjLine) = (k : ℚ) + 1 := by
  simp [pushProjLine, hProjLineMul, chLineBundle, tdProjLine]
  ring

end ProjLine

end GrothendieckRiemannRoch
