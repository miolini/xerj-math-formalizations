module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No-cloning theorem

This file proves the quantum no-cloning theorem (`Q1751823` in the Xerj Math observatory / Mathlib
1000+ list) in both abstract Hilbert-space form and concrete `EuclideanSpace ℂ (Fin n)` form:

* `NoCloning.inner_eq_zero_or_one_of_clone`: if a linear isometry `U : E →ₗᵢ[ℂ] E` clones two
  states `ψ, φ : H` against a unit blank state `e : H` via a tensor inner-product map
  `t : H →ₗ[ℂ] H →ₗ[ℂ] E`, then `⟪ψ, φ⟫_ℂ = 0 ∨ ⟪ψ, φ⟫_ℂ = 1`.
* `NoCloning.no_cloning_of_orthonormal_pair` and `NoCloning.no_cloning_of_two_le_finrank`:
  no linear isometry `U : E →ₗᵢ[ℂ] E` and unit state `e : H` can clone all unit states of `H`
  whenever `H` contains an orthonormal pair (in particular, whenever `2 ≤ Module.finrank ℂ H`).
* `NoCloning.no_cloning_linear_of_orthonormal_pair`: pure-linearity no-cloning — no linear map
  `U : E →ₗ[ℂ] E` can simultaneously clone `e₀`, `e₁`, and `(1 / √2) • (e₀ + e₁)` for an
  orthonormal pair `e₀, e₁`.
* `NoCloning.kronecker`, `NoCloning.kronecker_inner`, and `NoCloning.no_cloning_euclideanSpace`:
  concrete specialization to `EuclideanSpace ℂ (Fin n)` for `2 ≤ n` with the explicit Kronecker
  product `EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n)`.
-/

open scoped InnerProductSpace

public section

namespace NoCloning

section Abstract

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Pairwise cloning dichotomy**: if a linear isometry `U : E →ₗᵢ[ℂ] E` clones `ψ` and `φ`
against a unit blank state `e` (`‖e‖ = 1`), i.e. `U (t ψ e) = t ψ ψ` and `U (t φ e) = t φ φ`,
then `⟪ψ, φ⟫_ℂ = 0 ∨ ⟪ψ, φ⟫_ℂ = 1`. -/
theorem inner_eq_zero_or_one_of_clone
    (t : H →ₗ[ℂ] H →ₗ[ℂ] E)
    (ht : ∀ u₁ v₁ u₂ v₂ : H, ⟪t u₁ v₁, t u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ)
    (U : E →ₗᵢ[ℂ] E) {e ψ φ : H} (he : ‖e‖ = 1)
    (hψ : U (t ψ e) = t ψ ψ) (hφ : U (t φ e) = t φ φ) :
    ⟪ψ, φ⟫_ℂ = 0 ∨ ⟪ψ, φ⟫_ℂ = 1 := by
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    simp
  have h1 : ⟪ψ, φ⟫_ℂ = ⟪ψ, φ⟫_ℂ * ⟪ψ, φ⟫_ℂ := by
    calc
      ⟪ψ, φ⟫_ℂ = ⟪ψ, φ⟫_ℂ * 1 := (mul_one _).symm
      _ = ⟪ψ, φ⟫_ℂ * ⟪e, e⟫_ℂ := by rw [hee]
      _ = ⟪t ψ e, t φ e⟫_ℂ := (ht ψ e φ e).symm
      _ = ⟪U (t ψ e), U (t φ e)⟫_ℂ := (U.inner_map_map (t ψ e) (t φ e)).symm
      _ = ⟪t ψ ψ, t φ φ⟫_ℂ := by rw [hψ, hφ]
      _ = ⟪ψ, φ⟫_ℂ * ⟪ψ, φ⟫_ℂ := ht ψ ψ φ φ
  have h2 : ⟪ψ, φ⟫_ℂ * (⟪ψ, φ⟫_ℂ - 1) = 0 := by
    linear_combination -h1
  rcases mul_eq_zero.mp h2 with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1')

/-- **No-cloning theorem (orthonormal-pair form)**: if `H` contains two orthogonal unit vectors
`e₀, e₁`, then there is no linear isometry `U : E →ₗᵢ[ℂ] E` and unit state `e : H` that clones
every unit state `ψ : H`. -/
theorem no_cloning_of_orthonormal_pair
    (t : H →ₗ[ℂ] H →ₗ[ℂ] E)
    (ht : ∀ u₁ v₁ u₂ v₂ : H, ⟪t u₁ v₁, t u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ)
    {e₀ e₁ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℂ = 0) :
    ¬ ∃ (U : E →ₗᵢ[ℂ] E) (e : H), ‖e‖ = 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → U (t ψ e) = t ψ ψ := by
  rintro ⟨U, e, he, hclone⟩
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt2_pos)
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let φ : H := c • (e₀ + e₁)
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; simp
  have horth' : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      have hinner : ⟪φ, φ⟫_ℂ = 1 := by
        dsimp only [φ, c]
        rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
          he₀₀, he₁₁, horth, horth']
        simp only [Complex.conj_ofReal, add_zero, zero_add]
        have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * (1 + 1) = 1 := by
          have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
            norm_cast
            exact Real.sq_sqrt (by norm_num)
          field_simp [hsqrt2_ne]
          linear_combination -hsq2
        simpa [mul_assoc] using h2
      rw [inner_self_eq_norm_sq_to_K] at hinner
      exact Complex.ofReal_injective (by simpa using hinner)
    nlinarith [norm_nonneg φ]
  have hinner_e₀φ : ⟪e₀, φ⟫_ℂ = c := by
    dsimp only [φ]
    rw [inner_smul_right, inner_add_right, he₀₀, horth, add_zero, mul_one]
  have hdich := inner_eq_zero_or_one_of_clone t ht U he (hclone e₀ he₀) (hclone φ hφ_norm)
  rw [hinner_e₀φ] at hdich
  rcases hdich with hc0 | hc1
  · dsimp only [c] at hc0
    have : (Real.sqrt 2)⁻¹ = 0 := by exact_mod_cast hc0
    exact inv_ne_zero (ne_of_gt hsqrt2_pos) this
  · dsimp only [c] at hc1
    have h1 : (Real.sqrt 2)⁻¹ = 1 := by exact_mod_cast hc1
    have h2 : Real.sqrt 2 = 1 := inv_eq_one.mp h1
    have h3 : (2 : ℝ) = 1 := by
      have := congrArg (· ^ 2) h2
      rwa [Real.sq_sqrt (by norm_num), one_pow] at this
    norm_num at h3

/-- **No-cloning theorem (dimension form)**: if `H` is a finite-dimensional complex inner product
space with `2 ≤ Module.finrank ℂ H`, then no linear isometry `U : E →ₗᵢ[ℂ] E` and unit state
`e : H` can clone all unit states of `H`. -/
theorem no_cloning_of_two_le_finrank [FiniteDimensional ℂ H]
    (hdim : 2 ≤ Module.finrank ℂ H)
    (t : H →ₗ[ℂ] H →ₗ[ℂ] E)
    (ht : ∀ u₁ v₁ u₂ v₂ : H, ⟪t u₁ v₁, t u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ) :
    ¬ ∃ (U : E →ₗᵢ[ℂ] E) (e : H), ‖e‖ = 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → U (t ψ e) = t ψ ψ := by
  let b := stdOrthonormalBasis ℂ H
  let i₀ : Fin (Module.finrank ℂ H) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ H) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  exact no_cloning_of_orthonormal_pair t ht (b.orthonormal.1 i₀) (b.orthonormal.1 i₁)
    (b.orthonormal.2 hne)

/-- **Pure-linearity no-cloning theorem**: even without assuming unitarity, no complex-linear
map `U : E →ₗ[ℂ] E` can clone `e₀`, `e₁`, and their superposition `(1 / √2) • (e₀ + e₁)` for an
orthonormal pair `e₀, e₁`. -/
theorem no_cloning_linear_of_orthonormal_pair
    (t : H →ₗ[ℂ] H →ₗ[ℂ] E)
    (ht : ∀ u₁ v₁ u₂ v₂ : H, ⟪t u₁ v₁, t u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ)
    {e₀ e₁ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℂ = 0) :
    ¬ ∃ (U : E →ₗ[ℂ] E) (e : H),
      U (t e₀ e) = t e₀ e₀ ∧ U (t e₁ e) = t e₁ e₁ ∧
        U (t (e₀ + e₁) e) = t (e₀ + e₁) (e₀ + e₁) := by
  rintro ⟨U, e, h0, h1, h01⟩
  have hlin : U (t (e₀ + e₁) e) = t e₀ e₀ + t e₁ e₁ := by
    rw [map_add, LinearMap.add_apply, map_add, h0, h1]
  have hexp : t (e₀ + e₁) (e₀ + e₁) = t e₀ e₀ + t e₀ e₁ + t e₁ e₀ + t e₁ e₁ := by
    simp only [map_add, LinearMap.add_apply]
    abel
  have hcross : t e₀ e₁ + t e₁ e₀ = 0 := by
    have heq : t e₀ e₀ + t e₁ e₁ = t e₀ e₀ + t e₀ e₁ + t e₁ e₀ + t e₁ e₁ := by
      rw [← hlin, h01, hexp]
    have hsub : (t e₀ e₀ + t e₀ e₁ + t e₁ e₀ + t e₁ e₁) - (t e₀ e₀ + t e₁ e₁) = 0 :=
      sub_eq_zero.mpr heq.symm
    have hsimp : (t e₀ e₀ + t e₀ e₁ + t e₁ e₀ + t e₁ e₁) - (t e₀ e₀ + t e₁ e₁) =
        t e₀ e₁ + t e₁ e₀ := by abel
    rwa [hsimp] at hsub
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; simp
  have horth' : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hnorm_inner : ⟪t e₀ e₁ + t e₁ e₀, t e₀ e₁ + t e₁ e₀⟫_ℂ = 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, ht, ht, ht, ht,
      he₀₀, he₁₁, horth, horth']
    norm_num
  rw [hcross, inner_zero_left] at hnorm_inner
  norm_num at hnorm_inner

end Abstract

section Euclidean

/-- The Kronecker (tensor) product bilinear map on `EuclideanSpace ℂ (Fin n)`. -/
def kronecker (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin n × Fin n) where
  toFun u :=
    { toFun := fun v => WithLp.toLp 2 (fun p : Fin n × Fin n => u p.1 * v p.2)
      map_add' := fun v₁ v₂ => by
        ext ⟨i, j⟩
        simp [mul_add]
      map_smul' := fun c v => by
        ext ⟨i, j⟩
        simp [mul_left_comm] }
  map_add' u₁ u₂ := by
    ext v ⟨i, j⟩
    simp [add_mul]
  map_smul' c u := by
    ext v ⟨i, j⟩
    simp [mul_assoc]

/-- The Kronecker product preserves tensor products of inner products:
`⟪kronecker n u₁ v₁, kronecker n u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ`. -/
theorem kronecker_inner (n : ℕ) (u₁ v₁ u₂ v₂ : EuclideanSpace ℂ (Fin n)) :
    ⟪kronecker n u₁ v₁, kronecker n u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, kronecker,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **No-cloning theorem on `EuclideanSpace ℂ (Fin n)`**: for any `n ≥ 2` (in particular for
qubits, `n = 2`), there is no unitary / linear isometry `U` on `EuclideanSpace ℂ (Fin n × Fin n)`
and unit blank state `e` that clones all unit states `ψ ∈ EuclideanSpace ℂ (Fin n)`. -/
theorem no_cloning_euclideanSpace {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (U : EuclideanSpace ℂ (Fin n × Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n))
        (e : EuclideanSpace ℂ (Fin n)),
      ‖e‖ = 1 ∧ ∀ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 →
        U (kronecker n ψ e) = kronecker n ψ ψ := by
  refine no_cloning_of_two_le_finrank ?_ (kronecker n) (kronecker_inner n)
  simpa using hn

end Euclidean

end NoCloning

end
