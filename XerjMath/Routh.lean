module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Routh's Theorem

This file formalizes **Routh's theorem** on the area of the triangle formed by three cevians
dividing the sides of a triangle `A B C` in ratios `x, y, z`, over any field `K` (signed area)
and in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` (unsigned area), together with **Ceva's
theorem** (concurrency when `x * y * z = 1`) and the **one-seventh area triangle**
(`x = y = z = 2`):

* `Routh.signedArea2`: twice the signed area `(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)`.
* `Routh.triangleArea`: the Euclidean area `|signedArea2 A B C| / 2` in `EuclideanSpace ℝ (Fin 2)`.
* `Routh.cevian_inter_eq`: uniqueness and explicit barycentric formula for the intersection
  `P = line(AD) ∩ line(BE)`.
* `Routh.routh_signedArea2`: Routh's theorem over any field `K`:
  `signedArea2 P Q R = ((x * y * z - 1) ^ 2 / ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * signedArea2 A B C`.
* `Routh.ceva_concurrent`: Ceva's theorem over any field `K` (`x * y * z = 1 → P = Q ∧ Q = R`).
* `Routh.routh_euclidean2`: Routh's theorem in `EuclideanSpace ℝ (Fin 2)` for `x, y, z > 0`.
* `Routh.one_seventh_area_triangle`: Feynman's / one-seventh area triangle (`x = y = z = 2`).
* `Routh.ceva_euclidean2`: Ceva's theorem in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Routh

public section

/-- Twice the signed area of the triangle `A B C` in `Fin 2 → K`. -/
def signedArea2 {K : Type*} [CommRing K] (A B C : Fin 2 → K) : K :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- The Euclidean area of the triangle `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def triangleArea (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |signedArea2 A.ofLp B.ofLp C.ofLp| / 2

end

private lemma mem_affineSpan_pair_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A D P : V) : P ∈ affineSpan K ({A, D} : Set V) ↔ ∃ t : K, P = A + t • (D - A) := by
  have h := vadd_left_mem_affineSpan_pair (k := K) (p₁ := A) (p₂ := D) (v := P - A)
  simp only [vadd_eq_add, sub_add_cancel, vsub_eq_sub] at h
  rw [h]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; abel⟩

private lemma lin_indep_of_signedArea2_ne_zero {K : Type*} [Field K] {A B C : Fin 2 → K}
    (hABC : signedArea2 A B C ≠ 0) {u v : K}
    (h : u • (B - A) + v • (C - A) = 0) : u = 0 ∧ v = 0 := by
  have h0 : u * (B 0 - A 0) + v * (C 0 - A 0) = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using congrFun h 0
  have h1 : u * (B 1 - A 1) + v * (C 1 - A 1) = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using congrFun h 1
  have hu : u * signedArea2 A B C = 0 := by
    unfold signedArea2
    linear_combination (C 1 - A 1) * h0 - (C 0 - A 0) * h1
  have hv : v * signedArea2 A B C = 0 := by
    unfold signedArea2
    linear_combination -(B 1 - A 1) * h0 + (B 0 - A 0) * h1
  exact ⟨(mul_eq_zero.mp hu).resolve_right hABC, (mul_eq_zero.mp hv).resolve_right hABC⟩

private lemma signedArea2_barycentric {K : Type*} [CommRing K] (A B C : Fin 2 → K)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : K}
    (h₁ : a₁ + b₁ + c₁ = 1) (h₂ : a₂ + b₂ + c₂ = 1) (h₃ : a₃ + b₃ + c₃ = 1) :
    signedArea2 (a₁ • A + b₁ • B + c₁ • C) (a₂ • A + b₂ • B + c₂ • C) (a₃ • A + b₃ • B + c₃ • C) =
      (a₁ * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) + c₁ * (a₂ * b₃ - b₂ * a₃)) *
        signedArea2 A B C := by
  have ha₁ : a₁ = 1 - b₁ - c₁ := by linear_combination h₁
  have ha₂ : a₂ = 1 - b₂ - c₂ := by linear_combination h₂
  have ha₃ : a₃ = 1 - b₃ - c₃ := by linear_combination h₃
  subst ha₁; subst ha₂; subst ha₃
  unfold signedArea2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

public section

/-- **Cevian intersection formula**:
For a non-degenerate triangle `A B C` in `Fin 2 → K`, let `D = (1 + x)⁻¹ • (B + x • C)` and
`E = (1 + y)⁻¹ • (C + y • A)`. Any point `P` lying on both lines `AD` and `BE` equals
`(x * y + x + 1)⁻¹ • ((x * y) • A + B + x • C)`. -/
theorem cevian_inter_eq {K : Type*} [Field K] {A B C P : Fin 2 → K} {x y : K}
    (hABC : signedArea2 A B C ≠ 0)
    (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) (hxy : x * y + x + 1 ≠ 0)
    (hP_AD : P ∈ affineSpan K ({A, (1 + x)⁻¹ • (B + x • C)} : Set (Fin 2 → K)))
    (hP_BE : P ∈ affineSpan K ({B, (1 + y)⁻¹ • (C + y • A)} : Set (Fin 2 → K))) :
    P = (x * y + x + 1)⁻¹ • ((x * y) • A + B + x • C) := by
  obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff A ((1 + x)⁻¹ • (B + x • C)) P).mp hP_AD
  obtain ⟨s, hs⟩ := (mem_affineSpan_pair_iff B ((1 + y)⁻¹ • (C + y • A)) P).mp hP_BE
  have hdiff : (t * (1 + x)⁻¹ - (1 - s)) • (B - A) +
      (t * x * (1 + x)⁻¹ - s * (1 + y)⁻¹) • (C - A) = 0 := by
    ext i
    have hti := congrFun ht i
    have hsi := congrFun hs i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hti hsi ⊢
    have hEq : A i + t * ((1 + x)⁻¹ * (B i + x * C i) - A i) =
        B i + s * ((1 + y)⁻¹ * (C i + y * A i) - B i) := by rw [← hti, hsi]
    field_simp [hx, hy] at hEq ⊢
    linear_combination hEq
  obtain ⟨h1, h2⟩ := lin_indep_of_signedArea2_ne_zero hABC hdiff
  have ht_val : t = (1 + x) / (x * y + x + 1) := by
    rw [eq_div_iff hxy]
    field_simp [hx, hy] at h1 h2
    linear_combination h1 + h2
  ext i
  have hti := congrFun ht i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hti ⊢
  rw [hti, ht_val]
  set d := x * y + x + 1
  have hd : d ≠ 0 := hxy
  field_simp [hx, hd]
  dsimp [d]
  ring

/-- The barycentric intersection point `(x * y + x + 1)⁻¹ • ((x * y) • A + B + x • C)` lies on
both cevian lines `AD` and `BE`. -/
theorem cevian_inter_mem {K : Type*} [Field K] (A B C : Fin 2 → K) {x y : K}
    (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) (hxy : x * y + x + 1 ≠ 0) :
    let P := (x * y + x + 1)⁻¹ • ((x * y) • A + B + x • C)
    P ∈ affineSpan K ({A, (1 + x)⁻¹ • (B + x • C)} : Set (Fin 2 → K)) ∧
      P ∈ affineSpan K ({B, (1 + y)⁻¹ • (C + y • A)} : Set (Fin 2 → K)) := by
  dsimp only
  constructor
  · rw [mem_affineSpan_pair_iff]
    refine ⟨(1 + x) / (x * y + x + 1), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    set d := x * y + x + 1
    have hd : d ≠ 0 := hxy
    field_simp [hx, hd]
    dsimp [d]
    ring
  · rw [mem_affineSpan_pair_iff]
    refine ⟨x * (1 + y) / (x * y + x + 1), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    set d := x * y + x + 1
    have hd : d ≠ 0 := hxy
    field_simp [hy, hd]
    dsimp [d]
    ring

/-- **Routh's theorem (general field `K`, signed area form)**:
Given a non-degenerate triangle `A B C` in `Fin 2 → K` and points `D, E, F` dividing sides
`BC, CA, AB` in ratios `x, y, z` (`D = (1 + x)⁻¹ • (B + x • C)`, `E = (1 + y)⁻¹ • (C + y • A)`,
`F = (1 + z)⁻¹ • (A + z • B)`), let `P = AD ∩ BE`, `Q = BE ∩ CF`, `R = CF ∩ AD`. Then
`signedArea2 P Q R = ((x * y * z - 1) ^ 2 / ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * signedArea2 A B C`. -/
theorem routh_signedArea2 {K : Type*} [Field K] {A B C P Q R : Fin 2 → K} {x y z : K}
    (hABC : signedArea2 A B C ≠ 0)
    (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) (hz : 1 + z ≠ 0)
    (hxy : x * y + x + 1 ≠ 0) (hyz : y * z + y + 1 ≠ 0) (hzx : z * x + z + 1 ≠ 0)
    (hP_AD : P ∈ affineSpan K ({A, (1 + x)⁻¹ • (B + x • C)} : Set (Fin 2 → K)))
    (hP_BE : P ∈ affineSpan K ({B, (1 + y)⁻¹ • (C + y • A)} : Set (Fin 2 → K)))
    (hQ_BE : Q ∈ affineSpan K ({B, (1 + y)⁻¹ • (C + y • A)} : Set (Fin 2 → K)))
    (hQ_CF : Q ∈ affineSpan K ({C, (1 + z)⁻¹ • (A + z • B)} : Set (Fin 2 → K)))
    (hR_CF : R ∈ affineSpan K ({C, (1 + z)⁻¹ • (A + z • B)} : Set (Fin 2 → K)))
    (hR_AD : R ∈ affineSpan K ({A, (1 + x)⁻¹ • (B + x • C)} : Set (Fin 2 → K))) :
    signedArea2 P Q R =
      ((x * y * z - 1) ^ 2 /
        ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * signedArea2 A B C := by
  have hBCA : signedArea2 B C A ≠ 0 := by
    have : signedArea2 B C A = signedArea2 A B C := by unfold signedArea2; ring
    rwa [this]
  have hCAB : signedArea2 C A B ≠ 0 := by
    have : signedArea2 C A B = signedArea2 A B C := by unfold signedArea2; ring
    rwa [this]
  have hP := cevian_inter_eq hABC hx hy hxy hP_AD hP_BE
  have hQ := cevian_inter_eq hBCA hy hz hyz hQ_BE hQ_CF
  have hR := cevian_inter_eq hCAB hz hx hzx hR_CF hR_AD
  set d₁ := x * y + x + 1
  set d₂ := y * z + y + 1
  set d₃ := z * x + z + 1
  have hP' : P = (x * y / d₁) • A + (1 / d₁) • B + (x / d₁) • C := by
    rw [hP]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hQ' : Q = (y / d₂) • A + (y * z / d₂) • B + (1 / d₂) • C := by
    rw [hQ]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hR' : R = (1 / d₃) • A + (z / d₃) • B + (z * x / d₃) • C := by
    rw [hR]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hP', hQ', hR',
    signedArea2_barycentric A B C
      (by field_simp [d₁, hxy]; ring)
      (by field_simp [d₂, hyz]; ring)
      (by field_simp [d₃, hzx]; ring)]
  congr 1
  field_simp [d₁, d₂, d₃, hxy, hyz, hzx]
  ring

/-- **Ceva's theorem (concurrency corollary of Routh's theorem)** over any field `K`:
if `x * y * z = 1`, then the three cevians `AD`, `BE`, `CF` concur (`P = Q ∧ Q = R`). -/
theorem ceva_concurrent {K : Type*} [Field K] {A B C P Q R : Fin 2 → K} {x y z : K}
    (hABC : signedArea2 A B C ≠ 0)
    (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) (hz : 1 + z ≠ 0)
    (hxy : x * y + x + 1 ≠ 0) (hyz : y * z + y + 1 ≠ 0) (hzx : z * x + z + 1 ≠ 0)
    (hP_AD : P ∈ affineSpan K ({A, (1 + x)⁻¹ • (B + x • C)} : Set (Fin 2 → K)))
    (hP_BE : P ∈ affineSpan K ({B, (1 + y)⁻¹ • (C + y • A)} : Set (Fin 2 → K)))
    (hQ_BE : Q ∈ affineSpan K ({B, (1 + y)⁻¹ • (C + y • A)} : Set (Fin 2 → K)))
    (hQ_CF : Q ∈ affineSpan K ({C, (1 + z)⁻¹ • (A + z • B)} : Set (Fin 2 → K)))
    (hR_CF : R ∈ affineSpan K ({C, (1 + z)⁻¹ • (A + z • B)} : Set (Fin 2 → K)))
    (hR_AD : R ∈ affineSpan K ({A, (1 + x)⁻¹ • (B + x • C)} : Set (Fin 2 → K)))
    (hceva : x * y * z = 1) :
    P = Q ∧ Q = R := by
  have hBCA : signedArea2 B C A ≠ 0 := by
    have : signedArea2 B C A = signedArea2 A B C := by unfold signedArea2; ring
    rwa [this]
  have hCAB : signedArea2 C A B ≠ 0 := by
    have : signedArea2 C A B = signedArea2 A B C := by unfold signedArea2; ring
    rwa [this]
  have hP := cevian_inter_eq hABC hx hy hxy hP_AD hP_BE
  have hQ := cevian_inter_eq hBCA hy hz hyz hQ_BE hQ_CF
  have hR := cevian_inter_eq hCAB hz hx hzx hR_CF hR_AD
  constructor
  · rw [hP, hQ]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hxy hyz]
    linear_combination (A i * y - B i * (y + 1) + C i) * hceva
  · rw [hQ, hR]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hyz hzx]
    linear_combination (A i + B i * z - C i * (z + 1)) * hceva

private lemma ofLp_mem_affineSpan_pair {A D P : EuclideanSpace ℝ (Fin 2)}
    (h : P ∈ affineSpan ℝ ({A, D} : Set (EuclideanSpace ℝ (Fin 2)))) :
    P.ofLp ∈ affineSpan ℝ ({A.ofLp, D.ofLp} : Set (Fin 2 → ℝ)) := by
  obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff A D P).mp h
  rw [mem_affineSpan_pair_iff]
  exact ⟨t, by rw [ht]; rfl⟩

/-- **Routh's theorem in `EuclideanSpace ℝ (Fin 2)` (area form)**:
For a non-degenerate triangle `A B C` and positive ratios `x, y, z > 0`, let
`D = (1 + x)⁻¹ • (B + x • C)`, `E = (1 + y)⁻¹ • (C + y • A)`, `F = (1 + z)⁻¹ • (A + z • B)`,
and let `P = AD ∩ BE`, `Q = BE ∩ CF`, `R = CF ∩ AD`. Then
`triangleArea P Q R = ((x * y * z - 1) ^ 2 / ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * triangleArea A B C`. -/
theorem routh_euclidean2 {A B C P Q R : EuclideanSpace ℝ (Fin 2)} {x y z : ℝ}
    (hABC : 0 < triangleArea A B C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hP_AD : P ∈ affineSpan ℝ ({A, (1 + x)⁻¹ • (B + x • C)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hP_BE : P ∈ affineSpan ℝ ({B, (1 + y)⁻¹ • (C + y • A)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ_BE : Q ∈ affineSpan ℝ ({B, (1 + y)⁻¹ • (C + y • A)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ_CF : Q ∈ affineSpan ℝ ({C, (1 + z)⁻¹ • (A + z • B)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hR_CF : R ∈ affineSpan ℝ ({C, (1 + z)⁻¹ • (A + z • B)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hR_AD : R ∈ affineSpan ℝ ({A, (1 + x)⁻¹ • (B + x • C)} : Set (EuclideanSpace ℝ (Fin 2)))) :
    triangleArea P Q R =
      ((x * y * z - 1) ^ 2 /
        ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * triangleArea A B C := by
  have hS : signedArea2 A.ofLp B.ofLp C.ofLp ≠ 0 := by
    intro h0; simp [triangleArea, h0] at hABC
  have hrouth := routh_signedArea2 (K := ℝ) hS
    (by linarith) (by linarith) (by linarith)
    (by positivity) (by positivity) (by positivity)
    (ofLp_mem_affineSpan_pair hP_AD) (ofLp_mem_affineSpan_pair hP_BE)
    (ofLp_mem_affineSpan_pair hQ_BE) (ofLp_mem_affineSpan_pair hQ_CF)
    (ofLp_mem_affineSpan_pair hR_CF) (ofLp_mem_affineSpan_pair hR_AD)
  have hnonneg : 0 ≤ (x * y * z - 1) ^ 2 /
      ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1)) := by positivity
  unfold triangleArea
  rw [hrouth, abs_mul, abs_of_nonneg hnonneg, mul_div_assoc]

/-- **One-seventh area triangle** (Routh's theorem for `x = y = z = 2`):
Connecting each vertex of `A B C` to the point dividing the opposite side in ratio `2 : 1`
forms a central triangle `P Q R` whose area is `(1 / 7) * triangleArea A B C`. -/
theorem one_seventh_area_triangle {A B C P Q R : EuclideanSpace ℝ (Fin 2)}
    (hABC : 0 < triangleArea A B C)
    (hP_AD : P ∈ affineSpan ℝ ({A, (1 + (2 : ℝ))⁻¹ • (B + (2 : ℝ) • C)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hP_BE : P ∈ affineSpan ℝ ({B, (1 + (2 : ℝ))⁻¹ • (C + (2 : ℝ) • A)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQ_BE : Q ∈ affineSpan ℝ ({B, (1 + (2 : ℝ))⁻¹ • (C + (2 : ℝ) • A)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQ_CF : Q ∈ affineSpan ℝ ({C, (1 + (2 : ℝ))⁻¹ • (A + (2 : ℝ) • B)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hR_CF : R ∈ affineSpan ℝ ({C, (1 + (2 : ℝ))⁻¹ • (A + (2 : ℝ) • B)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hR_AD : R ∈ affineSpan ℝ ({A, (1 + (2 : ℝ))⁻¹ • (B + (2 : ℝ) • C)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    triangleArea P Q R = (1 / 7) * triangleArea A B C := by
  have h := routh_euclidean2 hABC (by norm_num) (by norm_num) (by norm_num)
    hP_AD hP_BE hQ_BE hQ_CF hR_CF hR_AD
  norm_num at h
  exact h

/-- **Ceva's theorem in `EuclideanSpace ℝ (Fin 2)`**:
For a non-degenerate triangle `A B C` and positive ratios `x, y, z > 0` with `x * y * z = 1`,
the three cevians `AD`, `BE`, `CF` are concurrent (`P = Q ∧ Q = R`). -/
theorem ceva_euclidean2 {A B C P Q R : EuclideanSpace ℝ (Fin 2)} {x y z : ℝ}
    (hABC : 0 < triangleArea A B C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hP_AD : P ∈ affineSpan ℝ ({A, (1 + x)⁻¹ • (B + x • C)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hP_BE : P ∈ affineSpan ℝ ({B, (1 + y)⁻¹ • (C + y • A)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ_BE : Q ∈ affineSpan ℝ ({B, (1 + y)⁻¹ • (C + y • A)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ_CF : Q ∈ affineSpan ℝ ({C, (1 + z)⁻¹ • (A + z • B)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hR_CF : R ∈ affineSpan ℝ ({C, (1 + z)⁻¹ • (A + z • B)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hR_AD : R ∈ affineSpan ℝ ({A, (1 + x)⁻¹ • (B + x • C)} : Set (EuclideanSpace ℝ (Fin 2))))
    (hceva : x * y * z = 1) :
    P = Q ∧ Q = R := by
  have hS : signedArea2 A.ofLp B.ofLp C.ofLp ≠ 0 := by
    intro h0; simp [triangleArea, h0] at hABC
  have ⟨hPQ, hQR⟩ := ceva_concurrent (K := ℝ) hS
    (by linarith) (by linarith) (by linarith)
    (by positivity) (by positivity) (by positivity)
    (ofLp_mem_affineSpan_pair hP_AD) (ofLp_mem_affineSpan_pair hP_BE)
    (ofLp_mem_affineSpan_pair hQ_BE) (ofLp_mem_affineSpan_pair hQ_CF)
    (ofLp_mem_affineSpan_pair hR_CF) (ofLp_mem_affineSpan_pair hR_AD)
    hceva
  exact ⟨WithLp.ofLp_injective 2 hPQ, WithLp.ofLp_injective 2 hQR⟩

end

end Routh
