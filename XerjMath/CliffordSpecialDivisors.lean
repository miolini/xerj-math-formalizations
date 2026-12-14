module

public import Mathlib

/-!
# Clifford's Theorem on Special Divisors

This file formalizes Clifford's theorem on special divisors on a smooth projective algebraic
curve of genus `g` (Wikidata `Q5132840`).

Given a divisor group with a degree homomorphism `deg`, a canonical divisor `K` of degree
`2g - 2`, and linear system dimensions `ℓ(D)` satisfying vanishing in negative degree,
`ℓ(0) = 1`, the Riemann-Roch theorem, and the Hopf / base-point-free bilinear multiplication
bound `ℓ(D) + ℓ(K - D) ≤ ℓ(K) + 1` for effective special divisors, we prove:
- `ell_K`: `ℓ(K) = g`
- `clifford_inequality`: `2 * (ℓ(D) - 1) ≤ deg D` for any effective special divisor `D`
- `deg_le_two_g_sub_two_of_special`: `deg D ≤ 2g - 2` for any special divisor `D`
- Boundary and low-genus cases (`clifford_deg_zero`, `clifford_canonical`,
  `clifford_equality_tight`, `clifford_genus_zero`, `clifford_genus_one`,
  `clifford_deg_two`).
-/

public section

namespace CliffordSpecialDivisors

/-- Data of divisors, degrees, canonical divisor, and Riemann-Roch dimensions on a smooth
projective algebraic curve of genus `g`. -/
structure CurveDivisorData (Div : Type*) [AddCommGroup Div] where
  /-- The genus of the curve. -/
  g : ℕ
  /-- The degree homomorphism on divisors. -/
  deg : Div →+ ℤ
  /-- A canonical divisor. -/
  K : Div
  /-- Degree of the canonical divisor is `2g - 2`. -/
  deg_K : deg K = 2 * (g : ℤ) - 2
  /-- Dimension `ℓ(D) = dim H⁰(C, 𝒪(D))` of the Riemann-Roch space. -/
  ell : Div → ℕ
  /-- Constants are the only global sections of `𝒪_C`. -/
  ell_zero : ell 0 = 1
  /-- Negative-degree divisors have no nonzero global sections. -/
  ell_eq_zero_of_deg_neg : ∀ D : Div, deg D < 0 → ell D = 0
  /-- The Riemann-Roch theorem: `ℓ(D) - ℓ(K - D) = deg D + 1 - g`. -/
  riemann_roch : ∀ D : Div, (ell D : ℤ) - (ell (K - D) : ℤ) = deg D + 1 - (g : ℤ)
  /-- Hopf / base-point-free bilinear multiplication bound for effective special divisors:
  `ℓ(D) + ℓ(K - D) ≤ ℓ(K) + 1` whenever `ℓ(D) ≥ 1` and `ℓ(K - D) ≥ 1`. -/
  hopf_bound : ∀ D : Div, 1 ≤ ell D → 1 ≤ ell (K - D) → ell D + ell (K - D) ≤ ell K + 1

variable {Div : Type*} [AddCommGroup Div] (C : CurveDivisorData Div)

/-- A divisor `D` is effective (in linear equivalence) when `ℓ(D) ≥ 1`. -/
def IsEffective (D : Div) : Prop := 1 ≤ C.ell D

/-- A divisor `D` is special when `ℓ(K - D) ≥ 1`. -/
def IsSpecial (D : Div) : Prop := 1 ≤ C.ell (C.K - D)

/-- The dimension of the canonical linear system is the genus: `ℓ(K) = g`. -/
theorem ell_K : C.ell C.K = C.g := by
  have hrr := C.riemann_roch C.K
  rw [sub_self, C.ell_zero, C.deg_K] at hrr
  omega

/-- If `deg D ≥ 0` holds whenever `ℓ(D) ≥ 1`. -/
theorem deg_nonneg_of_isEffective {D : Div} (hD : IsEffective C D) : 0 ≤ C.deg D := by
  by_contra hlt
  have h0 : C.ell D = 0 := C.ell_eq_zero_of_deg_neg D (not_le.mp hlt)
  have h1 : 1 ≤ C.ell D := hD
  omega

/-- Any special divisor satisfies `deg D ≤ 2g - 2`. -/
theorem deg_le_two_g_sub_two_of_special {D : Div} (hspec : IsSpecial C D) :
    C.deg D ≤ 2 * (C.g : ℤ) - 2 := by
  by_contra hgt
  have hneg : C.deg (C.K - D) < 0 := by
    rw [map_sub, C.deg_K]
    omega
  have h0 : C.ell (C.K - D) = 0 := C.ell_eq_zero_of_deg_neg (C.K - D) hneg
  have h1 : 1 ≤ C.ell (C.K - D) := hspec
  omega

/-- Riemann-Roch for non-special divisors of degree `> 2g - 2`:
`ℓ(D) = deg D + 1 - g`. -/
theorem ell_of_deg_gt_two_g_sub_two {D : Div} (hgt : 2 * (C.g : ℤ) - 2 < C.deg D) :
    (C.ell D : ℤ) = C.deg D + 1 - (C.g : ℤ) := by
  have hneg : C.deg (C.K - D) < 0 := by
    rw [map_sub, C.deg_K]
    omega
  have h0 : C.ell (C.K - D) = 0 := C.ell_eq_zero_of_deg_neg (C.K - D) hneg
  have hrr := C.riemann_roch D
  rw [h0] at hrr
  omega

/-- **Clifford's theorem on special divisors**: for any effective special divisor `D`
(`ℓ(D) ≥ 1` and `ℓ(K - D) ≥ 1`),
`2 * (ℓ(D) - 1) ≤ deg D`. -/
theorem clifford_inequality {D : Div} (heff : IsEffective C D) (hspec : IsSpecial C D) :
    2 * ((C.ell D : ℤ) - 1) ≤ C.deg D := by
  have hrr := C.riemann_roch D
  have hhopf := C.hopf_bound D heff hspec
  have hK := ell_K C
  omega

/-- Natural-number version of Clifford's inequality for an effective special divisor `D`:
`2 * (ℓ(D) - 1) ≤ (deg D).toNat`. -/
theorem clifford_inequality_nat {D : Div} (heff : IsEffective C D) (hspec : IsSpecial C D) :
    2 * (C.ell D - 1) ≤ (C.deg D).toNat := by
  have h1 := clifford_inequality C heff hspec
  have h2 := deg_nonneg_of_isEffective C heff
  have h3 : 1 ≤ C.ell D := heff
  omega

/-- Dual Clifford inequality for `K - D` when `D` is effective and special:
`2 * (ℓ(K - D) - 1) ≤ 2g - 2 - deg D`. -/
theorem clifford_inequality_dual {D : Div} (heff : IsEffective C D) (hspec : IsSpecial C D) :
    2 * ((C.ell (C.K - D) : ℤ) - 1) ≤ 2 * (C.g : ℤ) - 2 - C.deg D := by
  have hrr := C.riemann_roch D
  have hhopf := C.hopf_bound D heff hspec
  have hK := ell_K C
  omega

/-- Boundary case `deg D = 0`: an effective special divisor of degree `0` has `ℓ(D) = 1`. -/
theorem clifford_deg_zero {D : Div} (heff : IsEffective C D) (hspec : IsSpecial C D)
    (hdeg : C.deg D = 0) : C.ell D = 1 := by
  have h := clifford_inequality C heff hspec
  have h1 : 1 ≤ C.ell D := heff
  omega

/-- Boundary case `D = K`: for `g ≥ 1`, the canonical divisor `K` is effective and special,
has `deg K = 2g - 2`, and achieves equality `2 * (ℓ(K) - 1) = deg K`. -/
theorem clifford_canonical (hg : 1 ≤ C.g) :
    IsEffective C C.K ∧ IsSpecial C C.K ∧ 2 * ((C.ell C.K : ℤ) - 1) = C.deg C.K := by
  have hK := ell_K C
  have hKeff : IsEffective C C.K := by
    change 1 ≤ C.ell C.K
    omega
  have hKspec : IsSpecial C C.K := by
    change 1 ≤ C.ell (C.K - C.K)
    rw [sub_self, C.ell_zero]
  refine ⟨hKeff, hKspec, ?_⟩
  rw [hK, C.deg_K]
  omega

/-- When equality holds in Clifford's theorem (`2 * (ℓ(D) - 1) = deg D`), the Hopf bound
is tight (`ℓ(D) + ℓ(K - D) = g + 1`) and `0 ≤ deg D ≤ 2g - 2`. -/
theorem clifford_equality_tight {D : Div} (heff : IsEffective C D) (hspec : IsSpecial C D)
    (heq : 2 * ((C.ell D : ℤ) - 1) = C.deg D) :
    C.ell D + C.ell (C.K - D) = C.g + 1 ∧ 0 ≤ C.deg D ∧ C.deg D ≤ 2 * (C.g : ℤ) - 2 := by
  have hrr := C.riemann_roch D
  have hhopf := C.hopf_bound D heff hspec
  have hK := ell_K C
  have h0 := deg_nonneg_of_isEffective C heff
  have h2g := deg_le_two_g_sub_two_of_special C hspec
  refine ⟨by omega, h0, h2g⟩

/-- Genus `0` boundary case: no divisor on a genus-`0` curve is both effective and special. -/
theorem clifford_genus_zero (hg : C.g = 0) (D : Div) :
    ¬ (IsEffective C D ∧ IsSpecial C D) := by
  rintro ⟨heff, hspec⟩
  have h0 := deg_nonneg_of_isEffective C heff
  have h2g := deg_le_two_g_sub_two_of_special C hspec
  omega

/-- Genus `1` boundary case: any effective special divisor on an elliptic curve (`g = 1`)
has `deg D = 0` and `ℓ(D) = 1`. -/
theorem clifford_genus_one (hg : C.g = 1) {D : Div} (heff : IsEffective C D)
    (hspec : IsSpecial C D) : C.deg D = 0 ∧ C.ell D = 1 := by
  have h0 := deg_nonneg_of_isEffective C heff
  have h2g := deg_le_two_g_sub_two_of_special C hspec
  have hdeg : C.deg D = 0 := by omega
  exact ⟨hdeg, clifford_deg_zero C heff hspec hdeg⟩

/-- Degree `2` special divisor bound (hyperelliptic case): if `D` is effective and special
with `deg D = 2`, then `ℓ(D) ≤ 2` and `2 ≤ C.g`. -/
theorem clifford_deg_two {D : Div} (heff : IsEffective C D) (hspec : IsSpecial C D)
    (hdeg : C.deg D = 2) : C.ell D ≤ 2 ∧ 2 ≤ C.g := by
  have h := clifford_inequality C heff hspec
  have h2g := deg_le_two_g_sub_two_of_special C hspec
  omega

end CliffordSpecialDivisors

end
