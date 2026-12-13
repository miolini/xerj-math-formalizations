module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RouthTheorem

/-- Twice the signed area of triangle `A B C` in `ℝ × ℝ`. -/
def signedArea2 (A B C : ℝ × ℝ) : ℝ :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- The unsigned area of triangle `A B C` in `ℝ × ℝ`. -/
noncomputable def triangleArea (A B C : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * |signedArea2 A B C|

/-- Three points `A, B, C` in `ℝ × ℝ` are collinear iff `signedArea2 A B C = 0`. -/
def Collinear2D (A B C : ℝ × ℝ) : Prop :=
  signedArea2 A B C = 0

/-- Weighted affine combination `(α • A + β • B + γ • C)` in `ℝ × ℝ` (with `α + β + γ = 1`). -/
def baryPoint (A B C : ℝ × ℝ) (α β γ : ℝ) : ℝ × ℝ :=
  (α * A.1 + β * B.1 + γ * C.1, α * A.2 + β * B.2 + γ * C.2)

/-- Point dividing segment `U V` in ratio `U D / D V = r` (for `r ≠ -1`), namely `(U + r V) / (1 + r)`. -/
noncomputable def divPoint (U V : ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  ((U.1 + r * V.1) / (1 + r), (U.2 + r * V.2) / (1 + r))

/-- Cevian intersection `P = BE ∩ CF` in barycentric coordinates `(y, y*z, 1) / (y*z + y + 1)`. -/
noncomputable def ceviansP (A B C : ℝ × ℝ) (y z : ℝ) : ℝ × ℝ :=
  let d := y * z + y + 1
  baryPoint A B C (y / d) (y * z / d) (1 / d)

/-- Cevian intersection `Q = CF ∩ AD` in barycentric coordinates `(1, z, z*x) / (z*x + z + 1)`. -/
noncomputable def ceviansQ (A B C : ℝ × ℝ) (z x : ℝ) : ℝ × ℝ :=
  let d := z * x + z + 1
  baryPoint A B C (1 / d) (z / d) (z * x / d)

/-- Cevian intersection `R = AD ∩ BE` in barycentric coordinates `(x*y, 1, x) / (x*y + x + 1)`. -/
noncomputable def ceviansR (A B C : ℝ × ℝ) (x y : ℝ) : ℝ × ℝ :=
  let d := x * y + x + 1
  baryPoint A B C (x * y / d) (1 / d) (x / d)

lemma divPoint_ratio {U V : ℝ × ℝ} {r : ℝ} (hr : 1 + r ≠ 0) :
    let D := divPoint U V r
    (D.1 - U.1 = r * (V.1 - D.1)) ∧ (D.2 - U.2 = r * (V.2 - D.2)) := by
  dsimp only [divPoint]
  constructor <;> · field_simp; ring

lemma ceviansP_collinear_BE {A B C : ℝ × ℝ} {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    let E := divPoint C A y
    let P := ceviansP A B C y z
    Collinear2D B E P := by
  dsimp only [Collinear2D, signedArea2, ceviansP, baryPoint, divPoint]
  have hy1 : 1 + y ≠ 0 := by linarith
  have hd : y * z + y + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma ceviansP_collinear_CF {A B C : ℝ × ℝ} {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    let F := divPoint A B z
    let P := ceviansP A B C y z
    Collinear2D C F P := by
  dsimp only [Collinear2D, signedArea2, ceviansP, baryPoint, divPoint]
  have hz1 : 1 + z ≠ 0 := by linarith
  have hd : y * z + y + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma ceviansQ_collinear_CF {A B C : ℝ × ℝ} {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    let F := divPoint A B z
    let Q := ceviansQ A B C z x
    Collinear2D C F Q := by
  dsimp only [Collinear2D, signedArea2, ceviansQ, baryPoint, divPoint]
  have hz1 : 1 + z ≠ 0 := by linarith
  have hd : z * x + z + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma ceviansQ_collinear_AD {A B C : ℝ × ℝ} {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    let D := divPoint B C x
    let Q := ceviansQ A B C z x
    Collinear2D A D Q := by
  dsimp only [Collinear2D, signedArea2, ceviansQ, baryPoint, divPoint]
  have hx1 : 1 + x ≠ 0 := by linarith
  have hd : z * x + z + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma ceviansR_collinear_AD {A B C : ℝ × ℝ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let D := divPoint B C x
    let R := ceviansR A B C x y
    Collinear2D A D R := by
  dsimp only [Collinear2D, signedArea2, ceviansR, baryPoint, divPoint]
  have hx1 : 1 + x ≠ 0 := by linarith
  have hd : x * y + x + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma ceviansR_collinear_BE {A B C : ℝ × ℝ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let E := divPoint C A y
    let R := ceviansR A B C x y
    Collinear2D B E R := by
  dsimp only [Collinear2D, signedArea2, ceviansR, baryPoint, divPoint]
  have hy1 : 1 + y ≠ 0 := by linarith
  have hd : x * y + x + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma signedArea2_baryPoint (A B C : ℝ × ℝ)
    (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ)
    (h₁ : α₁ + β₁ + γ₁ = 1) (h₂ : α₂ + β₂ + γ₂ = 1) (h₃ : α₃ + β₃ + γ₃ = 1) :
    signedArea2 (baryPoint A B C α₁ β₁ γ₁) (baryPoint A B C α₂ β₂ γ₂)
        (baryPoint A B C α₃ β₃ γ₃) =
      (α₁ * (β₂ * γ₃ - β₃ * γ₂) - β₁ * (α₂ * γ₃ - α₃ * γ₂) +
        γ₁ * (α₂ * β₃ - α₃ * β₂)) * signedArea2 A B C := by
  have h1' : α₁ = 1 - β₁ - γ₁ := by linarith
  have h2' : α₂ = 1 - β₂ - γ₂ := by linarith
  have h3' : α₃ = 1 - β₃ - γ₃ := by linarith
  subst h1' h2' h3'
  dsimp only [signedArea2, baryPoint]
  ring

/-- **Routh's theorem**: for a triangle `A B C` and cevian ratios `x = BD/DC`, `y = CE/EA`,
`z = AF/FB` (all positive), the inner triangle `P Q R` formed by `BE ∩ CF`, `CF ∩ AD`, `AD ∩ BE`
has area `((x * y * z - 1)^2 / ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * area(A, B, C)`. -/
theorem routh_theorem (A B C : ℝ × ℝ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    triangleArea (ceviansP A B C y z) (ceviansQ A B C z x) (ceviansR A B C x y) =
      ((x * y * z - 1) ^ 2 /
        ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * triangleArea A B C := by
  have hdP : y * z + y + 1 ≠ 0 := by positivity
  have hdQ : z * x + z + 1 ≠ 0 := by positivity
  have hdR : x * y + x + 1 ≠ 0 := by positivity
  have h_sum_P : y / (y * z + y + 1) + y * z / (y * z + y + 1) + 1 / (y * z + y + 1) = 1 := by
    field_simp; ring
  have h_sum_Q : 1 / (z * x + z + 1) + z / (z * x + z + 1) + z * x / (z * x + z + 1) = 1 := by
    field_simp; ring
  have h_sum_R : x * y / (x * y + x + 1) + 1 / (x * y + x + 1) + x / (x * y + x + 1) = 1 := by
    field_simp; ring
  have h_signed :
      signedArea2 (ceviansP A B C y z) (ceviansQ A B C z x) (ceviansR A B C x y) =
        ((x * y * z - 1) ^ 2 /
          ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1))) * signedArea2 A B C := by
    dsimp only [ceviansP, ceviansQ, ceviansR]
    rw [signedArea2_baryPoint A B C _ _ _ _ _ _ _ _ _ h_sum_P h_sum_Q h_sum_R]
    congr 1
    field_simp
    ring
  have h_nonneg :
      0 ≤ (x * y * z - 1) ^ 2 / ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1)) := by
    positivity
  dsimp only [triangleArea]
  rw [h_signed, abs_mul, abs_of_nonneg h_nonneg]
  ring

/-- **Ceva's concurrency corollary**: the three cevian intersections `P, Q, R` coincide
if and only if `x * y * z = 1` (for a non-degenerate triangle `A B C`). -/
theorem ceva_iff {A B C : ℝ × ℝ} (h_nondeg : signedArea2 A B C ≠ 0)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (ceviansP A B C y z = ceviansQ A B C z x ∧ ceviansQ A B C z x = ceviansR A B C x y) ↔
      x * y * z = 1 := by
  constructor
  · rintro ⟨hPQ, _⟩
    have h_area0 : triangleArea (ceviansP A B C y z) (ceviansQ A B C z x)
        (ceviansR A B C x y) = 0 := by
      dsimp only [triangleArea, signedArea2]
      rw [hPQ]
      simp
    rw [routh_theorem A B C hx hy hz] at h_area0
    have h_area_pos : 0 < triangleArea A B C := by
      dsimp only [triangleArea]
      have : 0 < |signedArea2 A B C| := abs_pos.mpr h_nondeg
      positivity
    have h_fac0 : (x * y * z - 1) ^ 2 /
        ((x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1)) = 0 :=
      (mul_eq_zero.mp h_area0).resolve_right h_area_pos.ne'
    have h_den_pos : 0 < (x * y + x + 1) * (y * z + y + 1) * (z * x + z + 1) := by positivity
    rw [div_eq_zero_iff] at h_fac0
    have h_sq0 : (x * y * z - 1) ^ 2 = 0 := h_fac0.resolve_right h_den_pos.ne'
    linarith [sq_eq_zero_iff.mp h_sq0]
  · intro hxyz
    have hdP : y * z + y + 1 ≠ 0 := by positivity
    have hdQ : z * x + z + 1 ≠ 0 := by positivity
    have hdR : x * y + x + 1 ≠ 0 := by positivity
    have hPQ_1 : y / (y * z + y + 1) = 1 / (z * x + z + 1) := by
      rw [div_eq_div_iff hdP hdQ]; nlinarith
    have hPQ_2 : y * z / (y * z + y + 1) = z / (z * x + z + 1) := by
      rw [div_eq_div_iff hdP hdQ]; nlinarith
    have hPQ_3 : 1 / (y * z + y + 1) = z * x / (z * x + z + 1) := by
      rw [div_eq_div_iff hdP hdQ]; nlinarith
    have hQR_1 : 1 / (z * x + z + 1) = x * y / (x * y + x + 1) := by
      rw [div_eq_div_iff hdQ hdR]; nlinarith
    have hQR_2 : z / (z * x + z + 1) = 1 / (x * y + x + 1) := by
      rw [div_eq_div_iff hdQ hdR]; nlinarith
    have hQR_3 : z * x / (z * x + z + 1) = x / (x * y + x + 1) := by
      rw [div_eq_div_iff hdQ hdR]; nlinarith
    dsimp only [ceviansP, ceviansQ, ceviansR, baryPoint]
    refine ⟨?_, ?_⟩ <;> ext <;> simp only [hPQ_1, hPQ_2, hPQ_3, hQR_1, hQR_2, hQR_3]

/-- **One-seventh area triangle**: when `x = y = z = 2`, the inner cevian triangle `P Q R`
has area `(1 / 7) * area(A, B, C)`. -/
theorem routh_one_seventh (A B C : ℝ × ℝ) :
    triangleArea (ceviansP A B C 2 2) (ceviansQ A B C 2 2) (ceviansR A B C 2 2) =
      (1 / 7 : ℝ) * triangleArea A B C := by
  rw [routh_theorem A B C (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end RouthTheorem
