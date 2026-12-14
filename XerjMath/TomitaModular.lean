module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tomita-Takesaki Modular Theory (Tomita's Theorem)

Formalization of Tomita's theorem for a finite-dimensional von Neumann algebra `M = M_k(ℂ)`
acting on the Hilbert-Schmidt space `H = M_k(ℂ)` with faithful state `ρ > 0` (`hρ : ρ.PosDef`)
and cyclic separating vector `Ω = ρ^{1/2}`:

1. **Hilbert-Schmidt inner product** (`hsInner`) and **spectral powers** (`mpow hρ z = ρ^z`).
2. **Cyclic & separating vector** (`omega_cyclic`, `omega_separating`): `Ω = ρ^{1/2}`.
3. **Modular conjugation** `J(X) = Xᴴ` (`J_involutive`, `J_antiunitary`).
4. **Modular operator** `Δ(X) = ρ X ρ⁻¹`, `Δ^{1/2}`, and modular group `Δ^{it}`
   (`deltaIt_group`, `deltaIt_unitary`, `J_delta_J`).
5. **Tomita involution** `S(a Ω) = aᴴ Ω` (`tomitaS_apply_omega`, `tomitaS_eq_J_comp_deltaSqrt`).
6. **Tomita's main theorems**:
   - `tomita_J_M_J_eq_commutant`: `J M J = M'`.
   - `tomita_modular_automorphism`: `Δ^{it} M Δ^{-it} = M` for all `t ∈ ℝ`.
-/

noncomputable section

open Matrix Complex
open scoped ComplexOrder

public section

namespace TomitaModular

section HilbertSchmidt

/-- Hilbert-Schmidt inner product on `M_k(ℂ)`: `⟨X, Y⟩_{HS} = tr(Xᴴ Y)`. -/
def hsInner {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  (Xᴴ * Y).trace

lemma hsInner_conj_symm {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) :
    star (hsInner X Y) = hsInner Y X := by
  unfold hsInner
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

end HilbertSchmidt

section SpectralPowers

/-- Complex power `ρ^z` of a positive definite matrix `ρ : M_k(ℂ)` via its spectral decomposition. -/
def mpow {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) (z : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  hρ.1.eigenvectorUnitary.1 *
    diagonal (fun i => ((hρ.1.eigenvalues i : ℂ) ^ z)) *
    (star hρ.1.eigenvectorUnitary).1

private lemma unitary_mul_star {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    hρ.1.eigenvectorUnitary.1 * (star hρ.1.eigenvectorUnitary).1 = 1 := by
  have h := hρ.1.eigenvectorUnitary.2.2
  simp only [Unitary.coe_star] at h ⊢
  exact h

private lemma star_mul_unitary {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    (star hρ.1.eigenvectorUnitary).1 * hρ.1.eigenvectorUnitary.1 = 1 := by
  have h := hρ.1.eigenvectorUnitary.2.1
  simp only [Unitary.coe_star] at h ⊢
  exact h

lemma mpow_zero {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    mpow hρ 0 = 1 := by
  unfold mpow
  simp [Complex.cpow_zero]

lemma mpow_one {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    mpow hρ 1 = ρ := by
  unfold mpow
  have hspec := hρ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_rhs => rw [hspec]
  simp [Complex.cpow_one]
  rfl

lemma mpow_add {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) (z₁ z₂ : ℂ) :
    mpow hρ (z₁ + z₂) = mpow hρ z₁ * mpow hρ z₂ := by
  unfold mpow
  have h_cpow : diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ (z₁ + z₂)) =
      diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₁) *
        diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₂) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    have hpos : (hρ.1.eigenvalues i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hρ.eigenvalues_pos i).ne'
    exact Complex.cpow_add z₁ z₂ hpos
  rw [h_cpow]
  calc hρ.1.eigenvectorUnitary.1 *
        (diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₁) *
          diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₂)) *
        (star hρ.1.eigenvectorUnitary).1
      = hρ.1.eigenvectorUnitary.1 *
          diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₁) *
          ((star hρ.1.eigenvectorUnitary).1 * hρ.1.eigenvectorUnitary.1) *
          diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₂) *
          (star hρ.1.eigenvectorUnitary).1 := by
        rw [star_mul_unitary hρ, mul_one]
        simp only [mul_assoc]
    _ = (hρ.1.eigenvectorUnitary.1 *
          diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₁) *
          (star hρ.1.eigenvectorUnitary).1) *
        (hρ.1.eigenvectorUnitary.1 *
          diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z₂) *
          (star hρ.1.eigenvectorUnitary).1) := by
        simp only [mul_assoc]

lemma mpow_mul_neg {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) (z : ℂ) :
    mpow hρ z * mpow hρ (-z) = 1 := by
  rw [← mpow_add hρ z (-z), add_neg_cancel, mpow_zero hρ]

lemma mpow_neg_mul {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) (z : ℂ) :
    mpow hρ (-z) * mpow hρ z = 1 := by
  rw [← mpow_add hρ (-z) z, neg_add_cancel, mpow_zero hρ]

lemma mpow_neg_one {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    mpow hρ (-1) = ρ⁻¹ := by
  have h1 : ρ * mpow hρ (-1) = 1 := by
    have h := mpow_mul_neg hρ 1
    rwa [mpow_one hρ] at h
  exact (inv_eq_right_inv h1).symm

lemma mpow_conjTranspose {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) (z : ℂ) :
    (mpow hρ z)ᴴ = mpow hρ (star z) := by
  unfold mpow
  change star (hρ.1.eigenvectorUnitary.1 *
    diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z) *
    (star hρ.1.eigenvectorUnitary).1) = _
  rw [star_mul, star_mul, Unitary.coe_star, star_star, ← mul_assoc]
  congr 2
  change (diagonal (fun i => (hρ.1.eigenvalues i : ℂ) ^ z))ᴴ = _
  rw [diagonal_conjTranspose]
  congr 1
  ext i
  have harg : ((hρ.1.eigenvalues i : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (hρ.eigenvalues_pos i).le]
    exact Real.pi_ne_zero.symm
  have h_cpow := Complex.cpow_conj (hρ.1.eigenvalues i : ℂ) z harg
  rw [Complex.conj_ofReal] at h_cpow
  exact h_cpow.symm

end SpectralPowers

section CyclicSeparating

/-- Cyclic and separating vector `Ω = ρ^{1/2}` in `M_k(ℂ)`. -/
def omega {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    Matrix (Fin k) (Fin k) ℂ :=
  mpow hρ (1 / 2)

lemma omega_conjTranspose {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    (omega hρ)ᴴ = omega hρ := by
  unfold omega
  rw [mpow_conjTranspose]
  congr 1
  simp

lemma omega_mul_omega {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) :
    omega hρ * omega hρ = ρ := by
  unfold omega
  rw [← mpow_add hρ]
  norm_num
  exact mpow_one hρ

lemma omega_cyclic {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    ∃ a : Matrix (Fin k) (Fin k) ℂ, a * omega hρ = X := by
  refine ⟨X * mpow hρ (-(1 / 2)), ?_⟩
  unfold omega
  rw [mul_assoc, mpow_neg_mul hρ (1 / 2), mul_one]

lemma omega_separating {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    {a : Matrix (Fin k) (Fin k) ℂ} (ha : a * omega hρ = 0) : a = 0 := by
  calc a = a * (omega hρ * mpow hρ (-(1 / 2))) := by
        unfold omega; rw [mpow_mul_neg hρ (1 / 2), mul_one]
    _ = (a * omega hρ) * mpow hρ (-(1 / 2)) := (mul_assoc _ _ _).symm
    _ = 0 := by rw [ha, zero_mul]

end CyclicSeparating

section ModularOperators

/-- Modular conjugation `J(X) = Xᴴ`. -/
def J {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Xᴴ

lemma J_add {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) :
    J (X + Y) = J X + J Y :=
  conjTranspose_add X Y

lemma J_smul {k : ℕ} (c : ℂ) (X : Matrix (Fin k) (Fin k) ℂ) :
    J (c • X) = star c • J X :=
  conjTranspose_smul c X

lemma J_involutive {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) :
    J (J X) = X :=
  conjTranspose_conjTranspose X

lemma J_antiunitary {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) :
    hsInner (J X) (J Y) = star (hsInner X Y) := by
  rw [hsInner_conj_symm]
  unfold hsInner J
  rw [conjTranspose_conjTranspose, trace_mul_comm]

/-- Modular operator `Δ(X) = ρ X ρ⁻¹`. -/
def delta {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (_hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ρ * X * ρ⁻¹

/-- Inverse modular operator `Δ⁻¹(X) = ρ⁻¹ X ρ`. -/
def deltaInv {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (_hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ρ⁻¹ * X * ρ

/-- Square root of the modular operator `Δ^{1/2}(X) = ρ^{1/2} X ρ^{-1/2}`. -/
def deltaSqrt {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  mpow hρ (1 / 2) * X * mpow hρ (-(1 / 2))

/-- Modular automorphism group operator `Δ^{it}(X) = ρ^{it} X ρ^{-it}` for `t ∈ ℝ`. -/
def deltaIt {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef) (t : ℝ)
    (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  mpow hρ (Complex.I * t) * X * mpow hρ (-(Complex.I * t))

lemma delta_mul_deltaInv {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    delta hρ (deltaInv hρ X) = X := by
  unfold delta deltaInv
  have h1 : ρ * ρ⁻¹ = 1 := by
    have h := mpow_mul_neg hρ 1
    rwa [mpow_one hρ, mpow_neg_one hρ] at h
  calc ρ * (ρ⁻¹ * X * ρ) * ρ⁻¹ = (ρ * ρ⁻¹) * X * (ρ * ρ⁻¹) := by simp only [mul_assoc]
    _ = X := by rw [h1, one_mul, mul_one]

lemma deltaInv_mul_delta {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    deltaInv hρ (delta hρ X) = X := by
  unfold delta deltaInv
  have h2 : ρ⁻¹ * ρ = 1 := by
    have h := mpow_neg_mul hρ 1
    rwa [mpow_one hρ, mpow_neg_one hρ] at h
  calc ρ⁻¹ * (ρ * X * ρ⁻¹) * ρ = (ρ⁻¹ * ρ) * X * (ρ⁻¹ * ρ) := by simp only [mul_assoc]
    _ = X := by rw [h2, one_mul, mul_one]

lemma deltaSqrt_sq {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    deltaSqrt hρ (deltaSqrt hρ X) = delta hρ X := by
  unfold deltaSqrt delta
  have hpos : mpow hρ (1 / 2) * mpow hρ (1 / 2) = ρ := omega_mul_omega hρ
  have hneg : mpow hρ (-(1 / 2)) * mpow hρ (-(1 / 2)) = ρ⁻¹ := by
    rw [← mpow_add hρ, ← mpow_neg_one hρ]
    congr 1; norm_num
  calc mpow hρ (1 / 2) * (mpow hρ (1 / 2) * X * mpow hρ (-(1 / 2))) * mpow hρ (-(1 / 2))
      = (mpow hρ (1 / 2) * mpow hρ (1 / 2)) * X * (mpow hρ (-(1 / 2)) * mpow hρ (-(1 / 2))) := by
        simp only [mul_assoc]
    _ = ρ * X * ρ⁻¹ := by rw [hpos, hneg]

lemma deltaIt_zero {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    deltaIt hρ 0 X = X := by
  unfold deltaIt
  simp [mpow_zero hρ]

lemma deltaIt_group {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (t s : ℝ) (X : Matrix (Fin k) (Fin k) ℂ) :
    deltaIt hρ t (deltaIt hρ s X) = deltaIt hρ (t + s) X := by
  unfold deltaIt
  have h1 : mpow hρ (Complex.I * t) * mpow hρ (Complex.I * s) = mpow hρ (Complex.I * ↑(t + s)) := by
    rw [← mpow_add hρ]
    congr 1; push_cast; ring
  have h2 : mpow hρ (-(Complex.I * s)) * mpow hρ (-(Complex.I * t)) =
      mpow hρ (-(Complex.I * ↑(t + s))) := by
    rw [← mpow_add hρ]
    congr 1; push_cast; ring
  calc mpow hρ (Complex.I * t) * (mpow hρ (Complex.I * s) * X * mpow hρ (-(Complex.I * s))) *
        mpow hρ (-(Complex.I * t))
      = (mpow hρ (Complex.I * t) * mpow hρ (Complex.I * s)) * X *
          (mpow hρ (-(Complex.I * s)) * mpow hρ (-(Complex.I * t))) := by
        simp only [mul_assoc]
    _ = mpow hρ (Complex.I * ↑(t + s)) * X * mpow hρ (-(Complex.I * ↑(t + s))) := by
        rw [h1, h2]

private lemma deltaIt_unitary_aux {k : ℕ} (u u_inv X Y : Matrix (Fin k) (Fin k) ℂ)
    (hu_mul : u_inv * u = 1) (huH : uᴴ = u_inv) (huinvH : u_invᴴ = u) :
    hsInner (u * X * u_inv) (u * Y * u_inv) = hsInner X Y := by
  unfold hsInner
  rw [conjTranspose_mul, conjTranspose_mul, huH, huinvH]
  calc (u * (Xᴴ * u_inv) * (u * Y * u_inv)).trace
      = (u * (Xᴴ * (u_inv * u) * Y) * u_inv).trace := by simp only [mul_assoc]
    _ = (u * (Xᴴ * Y) * u_inv).trace := by rw [hu_mul, mul_one]
    _ = (Xᴴ * Y).trace := by rw [trace_mul_cycle, hu_mul, one_mul]

lemma deltaIt_unitary {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (t : ℝ) (X Y : Matrix (Fin k) (Fin k) ℂ) :
    hsInner (deltaIt hρ t X) (deltaIt hρ t Y) = hsInner X Y := by
  refine deltaIt_unitary_aux (mpow hρ (Complex.I * t)) (mpow hρ (-(Complex.I * t))) X Y
    (mpow_neg_mul hρ (Complex.I * t)) ?_ ?_
  · rw [mpow_conjTranspose]; congr 1; simp
  · rw [mpow_conjTranspose]; congr 1; simp

/-- `J Δ J = Δ⁻¹`. -/
theorem J_delta_J {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    J (delta hρ (J X)) = deltaInv hρ X := by
  unfold J delta deltaInv
  have hρH : ρᴴ = ρ := hρ.1.eq
  have hρinvH : (ρ⁻¹)ᴴ = ρ⁻¹ := by
    rw [← mpow_neg_one hρ, mpow_conjTranspose]
    congr 1; simp
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρH, hρinvH, mul_assoc]

/-- Tomita's antilinear involution `S(a Ω) = aᴴ Ω`, defined on `M_k(ℂ)` by
`S(X) = ρ^{-1/2} Xᴴ ρ^{1/2}`. -/
def tomitaS {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  mpow hρ (-(1 / 2)) * Xᴴ * mpow hρ (1 / 2)

lemma tomitaS_apply_omega {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (a : Matrix (Fin k) (Fin k) ℂ) :
    tomitaS hρ (a * omega hρ) = aᴴ * omega hρ := by
  unfold tomitaS
  rw [conjTranspose_mul, omega_conjTranspose]
  unfold omega
  rw [← mul_assoc, mpow_neg_mul hρ (1 / 2), one_mul]

/-- Polar decomposition of Tomita's involution: `S = J Δ^{1/2}`. -/
theorem tomitaS_eq_J_comp_deltaSqrt {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    tomitaS hρ X = J (deltaSqrt hρ X) := by
  unfold tomitaS J deltaSqrt
  have h1 : (mpow hρ (1 / 2))ᴴ = mpow hρ (1 / 2) := omega_conjTranspose hρ
  have h2 : (mpow hρ (-(1 / 2)))ᴴ = mpow hρ (-(1 / 2)) := by
    rw [mpow_conjTranspose]; congr 1; simp
  rw [conjTranspose_mul, conjTranspose_mul, h1, h2, mul_assoc]

lemma tomitaS_involutive {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    tomitaS hρ (tomitaS hρ X) = X := by
  obtain ⟨a, rfl⟩ := omega_cyclic hρ X
  rw [tomitaS_apply_omega hρ a, tomitaS_apply_omega hρ aᴴ, conjTranspose_conjTranspose]

lemma tomitaS_antilinear {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (c : ℂ) (X Y : Matrix (Fin k) (Fin k) ℂ) :
    tomitaS hρ (c • X + Y) = star c • tomitaS hρ X + tomitaS hρ Y := by
  rw [tomitaS_eq_J_comp_deltaSqrt, tomitaS_eq_J_comp_deltaSqrt, tomitaS_eq_J_comp_deltaSqrt]
  unfold deltaSqrt J
  simp [conjTranspose_add, conjTranspose_smul, mul_add, add_mul]

end ModularOperators

section TomitaMainTheorems

/-- Left multiplication representation `a ↦ (X ↦ a X)` of `M_k(ℂ)` on `M_k(ℂ)`. -/
def leftMul {k : ℕ} (a : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun X := a * X
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

/-- Right multiplication representation `b ↦ (X ↦ X b)` of `M_k(ℂ)` on `M_k(ℂ)`. -/
def rightMul {k : ℕ} (b : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun X := X * b
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

/-- Membership in the commutant `M'` of `{ leftMul a | a ∈ M_k(ℂ) }`. -/
def inCommutant {k : ℕ}
    (T : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ a : Matrix (Fin k) (Fin k) ℂ, T.comp (leftMul a) = (leftMul a).comp T

lemma commutant_iff_rightMul {k : ℕ}
    (T : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) :
    inCommutant T ↔ ∃ b : Matrix (Fin k) (Fin k) ℂ, T = rightMul b := by
  constructor
  · intro hT
    refine ⟨T 1, ?_⟩
    ext1 X
    have h := LinearMap.congr_fun (hT X) 1
    simpa [leftMul, rightMul] using h
  · rintro ⟨b, rfl⟩ a
    ext1 X
    simp [leftMul, rightMul, mul_assoc]

/-- **Tomita's First Main Theorem (`J M J = M'`)**:
conjugation by `J` maps the von Neumann algebra `M = {leftMul a}` onto its commutant `M'`. -/
theorem tomita_J_M_J_eq_commutant {k : ℕ} :
    (∀ a : Matrix (Fin k) (Fin k) ℂ,
      inCommutant
        { toFun := fun X => J (leftMul a (J X))
          map_add' := fun X Y => by simp [J_add]
          map_smul' := fun c X => by
            simp only [J_smul, map_smul, RingHom.id_apply, star_star] }) ∧
    (∀ T : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
      inCommutant T → ∃ a : Matrix (Fin k) (Fin k) ℂ, ∀ X, J (leftMul a (J X)) = T X) := by
  constructor
  · intro a
    rw [commutant_iff_rightMul]
    refine ⟨aᴴ, ?_⟩
    ext1 X
    simp [J, leftMul, rightMul, conjTranspose_mul]
  · intro T hT
    obtain ⟨b, rfl⟩ := (commutant_iff_rightMul T).mp hT
    refine ⟨bᴴ, fun X => ?_⟩
    simp [J, leftMul, rightMul, conjTranspose_mul]

/-- **Tomita's Second Main Theorem (`Δ^{it} M Δ^{-it} = M`)**:
for every `t ∈ ℝ`, conjugation by `Δ^{it}` leaves the von Neumann algebra `M` invariant. -/
theorem tomita_modular_automorphism {k : ℕ} {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.PosDef)
    (t : ℝ) :
    (∀ a : Matrix (Fin k) (Fin k) ℂ, ∃ b : Matrix (Fin k) (Fin k) ℂ,
      ∀ X, deltaIt hρ t (leftMul a (deltaIt hρ (-t) X)) = leftMul b X) ∧
    (∀ b : Matrix (Fin k) (Fin k) ℂ, ∃ a : Matrix (Fin k) (Fin k) ℂ,
      ∀ X, deltaIt hρ t (leftMul a (deltaIt hρ (-t) X)) = leftMul b X) := by
  have h_conj : ∀ a X, deltaIt hρ t (leftMul a (deltaIt hρ (-t) X)) =
      leftMul (mpow hρ (Complex.I * t) * a * mpow hρ (-(Complex.I * t))) X := by
    intro a X
    unfold deltaIt leftMul
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h_pos : Complex.I * ↑(-t) = -(Complex.I * ↑t) := by push_cast; ring
    rw [h_pos, neg_neg]
    calc mpow hρ (Complex.I * t) *
          (a * (mpow hρ (-(Complex.I * t)) * X * mpow hρ (Complex.I * t))) *
          mpow hρ (-(Complex.I * t))
        = (mpow hρ (Complex.I * t) * a * mpow hρ (-(Complex.I * t))) * X *
            (mpow hρ (Complex.I * t) * mpow hρ (-(Complex.I * t))) := by
          simp only [mul_assoc]
      _ = (mpow hρ (Complex.I * t) * a * mpow hρ (-(Complex.I * t))) * X := by
          rw [mpow_mul_neg hρ (Complex.I * t), mul_one]
  constructor
  · intro a
    exact ⟨mpow hρ (Complex.I * t) * a * mpow hρ (-(Complex.I * t)), h_conj a⟩
  · intro b
    refine ⟨mpow hρ (-(Complex.I * t)) * b * mpow hρ (Complex.I * t), fun X => ?_⟩
    rw [h_conj]
    congr 2
    calc mpow hρ (Complex.I * t) * (mpow hρ (-(Complex.I * t)) * b * mpow hρ (Complex.I * t)) *
          mpow hρ (-(Complex.I * t))
        = (mpow hρ (Complex.I * t) * mpow hρ (-(Complex.I * t))) * b *
            (mpow hρ (Complex.I * t) * mpow hρ (-(Complex.I * t))) := by
          simp only [mul_assoc]
      _ = b := by rw [mpow_mul_neg hρ (Complex.I * t), one_mul, mul_one]

end TomitaMainTheorems

end TomitaModular

end

end