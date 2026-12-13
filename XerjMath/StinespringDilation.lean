module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finsupp.Basic

/-!
# Stinespring Factorization / Dilation Theorem

This file formalizes **Stinespring's dilation theorem** (W. Forrest Stinespring, 1955) in both
its finite-dimensional matrix form and its general algebraic GNS-Stinespring form:

1. **Matrix Stinespring dilation (`stinespring_matrix`)**:
   For any completely positive linear map `Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ`,
   there exist a finite index type `ι := (Fin n × Fin m) × Fin n`, a unital `*-algebra`
   homomorphism `π : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ` (the amplification
   `I_{nm} ⊗ A`), and a matrix `V : Matrix ι (Fin m) ℂ` such that
   `∀ A, Φ A = Vᴴ * π A * V`, and if `Φ 1 = 1` (unital), then `Vᴴ * V = 1` (an isometry).
2. **General algebraic GNS-Stinespring construction (`stinespring_gns`)**:
   For any unital `*-algebra` `A` over `ℂ`, complex inner product space `H`, and completely
   positive linear map `Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)`, the sesquilinear form
   `⟪a ⊗ x, b ⊗ y⟫ = ⟪x, Φ (star a * b) y⟫_ℂ` on formal linear combinations `A × H →₀ ℂ`
   descends modulo its null space `N` to a nondegenerate inner product space `K`, with a unital
   algebra representation `π : A →ₐ[ℂ] (K →ₗ[ℂ] K)` respecting `star` (`innerK (π (star a) ξ) η = innerK ξ (π a η)`)
   and linear map `V : H →ₗ[ℂ] K` satisfying `⟪V x, π a (V y)⟫_K = ⟪x, Φ a y⟫_ℂ`, and
   `⟪V x, V y⟫_K = ⟪x, y⟫_ℂ` when `Φ 1 = id`.
-/

@[expose] public section

namespace StinespringDilation

open Matrix ComplexOrder

/-- A linear map `Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ` is completely
positive if for every `k : ℕ`, every family `B : Fin k → Matrix (Fin n) (Fin n) ℂ`, and every
family `v : Fin k → Fin m → ℂ`, the quadratic form
`∑ i, ∑ j, star (v i) ⬝ᵥ (Φ ((B i)ᴴ * B j) *ᵥ v j)` is real and nonnegative. -/
def IsCompletelyPositiveMatrix {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (B : Fin k → Matrix (Fin n) (Fin n) ℂ) (v : Fin k → Fin m → ℂ),
    0 ≤ (∑ i : Fin k, ∑ j : Fin k, star (v i) ⬝ᵥ (Φ ((B i)ᴴ * B j) *ᵥ v j)).re ∧
    (∑ i : Fin k, ∑ j : Fin k, star (v i) ⬝ᵥ (Φ ((B i)ᴴ * B j) *ᵥ v j)).im = 0

/-- The Choi matrix of `Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ`,
with entries `choiMatrix Φ (i, a) (j, b) = Φ (Matrix.single i j 1) a b`. -/
def choiMatrix {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2

/-- Every matrix `A : Matrix (Fin n) (Fin n) ℂ` expands in the matrix unit basis
`Matrix.single i j 1`. -/
theorem matrix_eq_sum_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp

/-- The Choi matrix of a completely positive matrix map is positive semidefinite. -/
theorem choiMatrix_posSemidef {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hΦ : IsCompletelyPositiveMatrix Φ) :
    (choiMatrix Φ).PosSemidef := by
  cases n with
  | zero =>
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext ⟨i, _⟩; exact Fin.elim0 i
    · have h0 : star x ⬝ᵥ (choiMatrix Φ *ᵥ x) = 0 := by simp [dotProduct]
      rw [h0]
  | succ n' =>
    have h_quad : ∀ x : Fin (n' + 1) × Fin m → ℂ,
        0 ≤ (star x ⬝ᵥ (choiMatrix Φ *ᵥ x)).re ∧ (star x ⬝ᵥ (choiMatrix Φ *ᵥ x)).im = 0 := by
      intro x
      let B : Fin (n' + 1) → Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ :=
        fun i => Matrix.single 0 i (1 : ℂ)
      let v : Fin (n' + 1) → Fin m → ℂ := fun i a => x (i, a)
      have h_id : ∀ i j : Fin (n' + 1),
          (B i)ᴴ * B j = Matrix.single i j (1 : ℂ) := by
        intro i j
        ext a b
        simp [B, Matrix.mul_apply, Matrix.single_apply, ite_and]
        split_ifs <;> simp_all
      have h_sum : ∑ i : Fin (n' + 1), ∑ j : Fin (n' + 1),
          star (v i) ⬝ᵥ (Φ ((B i)ᴴ * B j) *ᵥ v j) =
          star x ⬝ᵥ (choiMatrix Φ *ᵥ x) := by
        simp_rw [h_id]
        simp only [dotProduct, Matrix.mulVec, choiMatrix, Matrix.of_apply, v,
          Fintype.sum_prod_type, Finset.mul_sum, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [← h_sum]
      exact hΦ (n' + 1) B v
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext ⟨i, a⟩ ⟨j, b⟩
      let C := choiMatrix Φ
      have h_real : ∀ u : Fin (n' + 1) × Fin m → ℂ,
          star (star u ⬝ᵥ (C *ᵥ u)) = star u ⬝ᵥ (C *ᵥ u) := by
        intro u
        apply Complex.ext
        · simp
        · rw [Complex.star_def, Complex.conj_im, (h_quad u).2, neg_zero]
      have h_ij : ∀ p q : Fin (n' + 1) × Fin m, C p q = star (C q p) := by
        intro p q
        let ep : Fin (n' + 1) × Fin m → ℂ := Pi.single p 1
        let eq_ : Fin (n' + 1) × Fin m → ℂ := Pi.single q 1
        have hpq := h_real (ep + eq_)
        have h_ipq := h_real (ep + Complex.I • eq_)
        have hp := h_real ep
        have hq := h_real eq_
        simp only [Pi.star_apply, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, star_add, Complex.star_def] at hpq h_ipq hp hq
        have hep : (∑ x, (starRingEnd ℂ) (ep x) * ∑ y, C x y * ep y) = C p p := by
          simp [ep, Pi.single_apply]
        have heq_ : (∑ x, (starRingEnd ℂ) (eq_ x) * ∑ y, C x y * eq_ y) = C q q := by
          simp [eq_, Pi.single_apply]
        rw [hep] at hp
        rw [heq_] at hq
        by_cases heq : p = q
        · subst heq
          exact hp.symm
        · have h_sum1 : (∑ x, ((starRingEnd ℂ) (ep x) + (starRingEnd ℂ) (eq_ x)) *
              ∑ y, C x y * (ep y + eq_ y)) =
              C p p + C p q + C q p + C q q := by
            simp only [ep, eq_, Pi.single_apply, apply_ite (starRingEnd ℂ), map_one, map_zero]
            simp [add_mul, mul_add, Finset.sum_add_distrib]
            ring
          have h_sum2 : (∑ x, ((starRingEnd ℂ) (ep x) + (starRingEnd ℂ) (Complex.I * eq_ x)) *
              ∑ y, C x y * (ep y + Complex.I * eq_ y)) =
              C p p + Complex.I * C p q - Complex.I * C q p + C q q := by
            simp only [ep, eq_, Pi.single_apply, map_mul, Complex.conj_I,
              apply_ite (starRingEnd ℂ), map_one, map_zero]
            simp [add_mul, mul_add, Finset.sum_add_distrib]
            ring_nf
            simp [Complex.I_sq]
          rw [h_sum1] at hpq
          rw [h_sum2] at h_ipq
          have h1 : (starRingEnd ℂ) (C p q) + (starRingEnd ℂ) (C q p) = C p q + C q p := by
            simp only [map_add] at hpq
            linear_combination hpq - hp - hq
          have h2 : -Complex.I * (starRingEnd ℂ) (C p q) + Complex.I * (starRingEnd ℂ) (C q p) =
              Complex.I * C p q - Complex.I * C q p := by
            simp only [map_add, map_sub, map_mul, Complex.conj_I] at h_ipq
            linear_combination h_ipq - hp - hq
          have h2' : -(starRingEnd ℂ) (C p q) + (starRingEnd ℂ) (C q p) = C p q - C q p := by
            have := congrArg (· / Complex.I) h2
            field_simp [Complex.I_ne_zero] at this
            linear_combination this
          have h_eq : 2 * C p q = 2 * star (C q p) := by
            rw [Complex.star_def]
            linear_combination -(h1 + h2')
          exact mul_left_cancel₀ two_ne_zero h_eq
      simpa [Matrix.conjTranspose_apply, C] using (h_ij (i, a) (j, b)).symm
    · have hq := h_quad x
      exact RCLike.le_iff_re_im.mpr ⟨by simpa using hq.1, by simpa using hq.2.symm⟩

/-- Amplification `*-algebra` homomorphism `π : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (κ × Fin n) (κ × Fin n) ℂ`
acting as `I_κ ⊗ A`. -/
def amplifyStarAlgHom (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (κ × Fin n) (κ × Fin n) ℂ where
  toFun A := Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0
  map_one' := by
    ext ⟨r, i⟩ ⟨r', j⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  map_mul' A B := by
    ext ⟨r, i⟩ ⟨r', j⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrr : r = r'
    · subst hrr
      simp [Finset.mem_univ]
    · simp [hrr]
  map_zero' := by
    ext ⟨r, i⟩ ⟨r', j⟩
    simp
  map_add' A B := by
    ext ⟨r, i⟩ ⟨r', j⟩
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  commutes' c := by
    ext ⟨r, i⟩ ⟨r', j⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    split_ifs <;> simp_all
  map_star' A := by
    ext ⟨r, i⟩ ⟨r', j⟩
    simp only [Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    split_ifs <;> simp_all

/-- **Stinespring Factorization / Dilation Theorem (finite-dimensional matrix form)**:
for every completely positive linear map `Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ`,
there exist a unital `*-algebra` homomorphism
`π : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix ((Fin n × Fin m) × Fin n) ((Fin n × Fin m) × Fin n) ℂ`
and a matrix `V : Matrix ((Fin n × Fin m) × Fin n) (Fin m) ℂ` such that
`∀ A, Φ A = Vᴴ * π A * V`, and if `Φ 1 = 1` (unital), then `Vᴴ * V = 1` (an isometry). -/
theorem stinespring_matrix {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hΦ : IsCompletelyPositiveMatrix Φ) :
    ∃ (π : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
          Matrix ((Fin n × Fin m) × Fin n) ((Fin n × Fin m) × Fin n) ℂ)
      (V : Matrix ((Fin n × Fin m) × Fin n) (Fin m) ℂ),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, Φ A = Vᴴ * π A * V) ∧
      (Φ 1 = 1 → Vᴴ * V = 1) := by
  have hC : (choiMatrix Φ).PosSemidef := choiMatrix_posSemidef hΦ
  let U : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
    (hC.isHermitian.eigenvectorUnitary : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
  let lam : Fin n × Fin m → ℝ := hC.isHermitian.eigenvalues
  have hlam_nn : ∀ r, 0 ≤ lam r := fun r => Matrix.PosSemidef.eigenvalues_nonneg hC r
  have h_spec : choiMatrix Φ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose U]
    exact hC.isHermitian.spectral_theorem
  let κ := Fin n × Fin m
  let π := amplifyStarAlgHom κ n
  let V : Matrix (κ × Fin n) (Fin m) ℂ :=
    Matrix.of fun p b => (Real.sqrt (lam p.1) : ℂ) * star (U (p.2, b) p.1)
  have h_main : ∀ A : Matrix (Fin n) (Fin n) ℂ, Φ A = Vᴴ * π A * V := by
    intro A
    ext a b
    have hA_exp : A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℂ) :=
      matrix_eq_sum_single A
    have hΦA : Φ A a b = ∑ i : Fin n, ∑ j : Fin n, A i j * choiMatrix Φ (i, a) (j, b) := by
      conv_lhs => rw [hA_exp]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        choiMatrix, Matrix.of_apply]
    have h_entry : (Vᴴ * π A * V) a b =
        ∑ r : κ, ∑ i : Fin n, ∑ j : Fin n,
          (lam r : ℂ) * U (i, a) r * A i j * star (U (j, b) r) := by
      have hπ_apply : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (r : κ) (i : Fin n) (r' : κ) (j : Fin n),
          π M (r, i) (r', j) = if r = r' then M i j else 0 := fun _ _ _ _ _ => rfl
      have hV_apply : ∀ (r : κ) (i : Fin n) (b : Fin m),
          V (r, i) b = (Real.sqrt (lam r) : ℂ) * star (U (i, b) r) := fun _ _ _ => rfl
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have h_split : ∀ (f : (Fin n × Fin m) × Fin n → ℂ),
          (∑ p : (Fin n × Fin m) × Fin n, f p) =
            ∑ r : Fin n × Fin m, ∑ i : Fin n, f (r, i) :=
        fun f => Fintype.sum_prod_type f
      rw [h_split]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      conv_lhs => arg 2; ext j; rw [h_split]
      simp only [hπ_apply, hV_apply, mul_ite, mul_zero, ite_mul, zero_mul]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_sqrt : (Real.sqrt (lam r) : ℂ) * (Real.sqrt (lam r) : ℂ) = (lam r : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (hlam_nn r)
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      rw [← h_sqrt]
      ring
    have hC_entry : ∀ i j : Fin n, choiMatrix Φ (i, a) (j, b) =
        ∑ r : κ, (lam r : ℂ) * U (i, a) r * star (U (j, b) r) := by
      intro i j
      have h_e := congrFun (congrFun h_spec (i, a)) (j, b)
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_apply] at h_e
      rw [h_e]
      simp only [mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, RCLike.ofReal_alg,
        Complex.real_smul, mul_one]
      ring
    rw [hΦA, h_entry]
    simp_rw [hC_entry, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨π, V, h_main, fun h_unital => ?_⟩
  calc
    Vᴴ * V = Vᴴ * (1 : Matrix _ _ ℂ) * V := by rw [Matrix.mul_one]
    _ = Vᴴ * π 1 * V := by rw [map_one]
    _ = Φ 1 := (h_main 1).symm
    _ = 1 := h_unital

section GeneralGNS

/-- Completely positive linear map `Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)` from a unital `*-algebra` `A`
into endomorphisms of a complex inner product space `H`. -/
def IsCompletelyPositiveAlg {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)) : Prop :=
  ∀ (k : ℕ) (a : Fin k → A) (x : Fin k → H),
    0 ≤ (∑ i : Fin k, ∑ j : Fin k, inner ℂ (x i) (Φ (star (a i) * a j) (x j))).re ∧
    (∑ i : Fin k, ∑ j : Fin k, inner ℂ (x i) (Φ (star (a i) * a j) (x j))).im = 0

/-- The Stinespring sesquilinear form on formal linear combinations `A × H →₀ ℂ`:
`stinespringForm Φ u v = ∑ (a, x), ∑ (b, y), star (u (a, x)) * v (b, y) * ⟪x, Φ (star a * b) y⟫`. -/
noncomputable def stinespringForm {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)) (u v : A × H →₀ ℂ) : ℂ :=
  u.sum fun p c => v.sum fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)

theorem stinespringForm_add_right {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)) (u v w : A × H →₀ ℂ) :
    stinespringForm Φ u (v + w) = stinespringForm Φ u v + stinespringForm Φ u w := by
  classical
  simp only [stinespringForm]
  have h1 : ∀ (p : A × H) (c : ℂ),
      (v + w).sum (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) =
      v.sum (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) +
      w.sum (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) := by
    intro p c
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
  simp_rw [h1, Finsupp.sum, Finset.sum_add_distrib]

theorem stinespringForm_add_left {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)) (u₁ u₂ v : A × H →₀ ℂ) :
    stinespringForm Φ (u₁ + u₂) v = stinespringForm Φ u₁ v + stinespringForm Φ u₂ v := by
  classical
  simp only [stinespringForm]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun p c₁ c₂ => by
    simp only [star_add, add_mul, Finsupp.sum, ← Finset.sum_add_distrib])

theorem stinespringForm_smul_right {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)) (c : ℂ) (u v : A × H →₀ ℂ) :
    stinespringForm Φ u (c • v) = c * stinespringForm Φ u v := by
  classical
  simp only [stinespringForm]
  have h1 : ∀ (p : A × H) (c₀ : ℂ),
      (c • v).sum (fun q d => star c₀ * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) =
      c * v.sum (fun q d => star c₀ * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) := by
    intro p c₀
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [h1, Finsupp.sum, Finset.mul_sum]

theorem stinespringForm_smul_left {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)) (c : ℂ) (u v : A × H →₀ ℂ) :
    stinespringForm Φ (c • u) v = star c * stinespringForm Φ u v := by
  classical
  simp only [stinespringForm]
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [smul_eq_mul, star_mul, mul_assoc]
  ring

theorem stinespringForm_pos {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)} (hΦ : IsCompletelyPositiveAlg Φ)
    (u : A × H →₀ ℂ) :
    0 ≤ (stinespringForm Φ u u).re ∧ (stinespringForm Φ u u).im = 0 := by
  classical
  let e := u.support.equivFin
  let k := u.support.card
  let a : Fin k → A := fun i => (e.symm i).1.1
  let x : Fin k → H := fun i => u (e.symm i).1 • (e.symm i).1.2
  have h_sum_eq : stinespringForm Φ u u =
      ∑ i : Fin k, ∑ j : Fin k, inner ℂ (x i) (Φ (star (a i) * a j) (x j)) := by
    simp only [stinespringForm, Finsupp.sum]
    have h_inner : ∀ i j : Fin k,
        inner ℂ (x i) (Φ (star (a i) * a j) (x j)) =
          star (u (e.symm i).1) * u (e.symm j).1 *
            inner ℂ (e.symm i).1.2
              (Φ (star (e.symm i).1.1 * (e.symm j).1.1) (e.symm j).1.2) := by
      intro i j
      simp only [x, a, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply]
      ring
    simp_rw [h_inner]
    symm
    refine Finset.sum_bij (fun i _ => (e.symm i).1) (fun i _ => (e.symm i).2)
      (fun i _ j _ h => e.symm.injective (Subtype.ext h))
      (fun p hp => ⟨e ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) fun i _ => ?_
    refine Finset.sum_bij (fun j _ => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun j₁ _ j₂ _ h => e.symm.injective (Subtype.ext h))
      (fun q hq => ⟨e ⟨q, hq⟩, Finset.mem_univ _, by simp⟩) fun j _ => rfl
  rw [h_sum_eq]
  exact hΦ k a x

/-- Conjugate symmetry of `stinespringForm Φ` via polarization. -/
theorem stinespringForm_conj {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)} (hΦ : IsCompletelyPositiveAlg Φ)
    (u v : A × H →₀ ℂ) :
    star (stinespringForm Φ u v) = stinespringForm Φ v u := by
  have h_real : ∀ w, (starRingEnd ℂ) (stinespringForm Φ w w) = stinespringForm Φ w w := by
    intro w
    apply Complex.ext
    · simp
    · simp [(stinespringForm_pos hΦ w).2]
  have h1 := h_real (u + v)
  have h2 := h_real (u + Complex.I • v)
  simp only [stinespringForm_add_left, stinespringForm_add_right,
    stinespringForm_smul_left, stinespringForm_smul_right,
    Complex.star_def, Complex.conj_I, map_add, map_mul] at h1 h2
  have h1' : (starRingEnd ℂ) (stinespringForm Φ u v) + (starRingEnd ℂ) (stinespringForm Φ v u) =
      stinespringForm Φ u v + stinespringForm Φ v u := by
    rw [h_real u, h_real v] at h1
    linear_combination h1
  have h2' : -(starRingEnd ℂ) (stinespringForm Φ u v) + (starRingEnd ℂ) (stinespringForm Φ v u) =
      stinespringForm Φ u v - stinespringForm Φ v u := by
    rw [h_real u, h_real v] at h2
    have h_mul : Complex.I * (starRingEnd ℂ) (stinespringForm Φ v u) -
          Complex.I * (starRingEnd ℂ) (stinespringForm Φ u v) =
        Complex.I * stinespringForm Φ u v - Complex.I * stinespringForm Φ v u := by
      have h2' := h2
      simp only [map_neg, Complex.conj_I] at h2'
      rw [← sub_eq_zero]
      linear_combination h2'
    have := congrArg (· / Complex.I) h_mul
    field_simp [Complex.I_ne_zero] at this
    linear_combination this
  have h_eq : 2 * (starRingEnd ℂ) (stinespringForm Φ u v) = 2 * stinespringForm Φ v u := by
    linear_combination h1' - h2'
  simpa [Complex.star_def] using mul_left_cancel₀ two_ne_zero h_eq

/-- Cauchy-Schwarz inequality for the positive semidefinite sesquilinear form `stinespringForm Φ`. -/
theorem stinespringForm_cauchy_schwarz {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)} (hΦ : IsCompletelyPositiveAlg Φ)
    (u v : A × H →₀ ℂ) :
    ‖stinespringForm Φ u v‖ ^ 2 ≤ (stinespringForm Φ u u).re * (stinespringForm Φ v v).re := by
  have hu := stinespringForm_pos hΦ u
  have hv := stinespringForm_pos hΦ v
  have h_prod : stinespringForm Φ u v * star (stinespringForm Φ u v) =
      ((‖stinespringForm Φ u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_cases hv0 : (stinespringForm Φ v v).re = 0
  · have h_zero : stinespringForm Φ u v = 0 := by
      by_contra hne
      let t : ℂ := -(((stinespringForm Φ u u).re + 1 : ℝ) : ℂ) * star (stinespringForm Φ u v) /
        (‖stinespringForm Φ u v‖ ^ 2 : ℝ)
      have h_pos := (stinespringForm_pos hΦ (u + t • v)).1
      have h_exp : stinespringForm Φ (u + t • v) (u + t • v) =
          stinespringForm Φ u u + t * stinespringForm Φ u v +
            star t * stinespringForm Φ v u + (star t * t) * stinespringForm Φ v v := by
        simp only [stinespringForm_add_left, stinespringForm_add_right,
          stinespringForm_smul_left, stinespringForm_smul_right]
        ring
      have hvv0 : stinespringForm Φ v v = 0 := Complex.ext hv0 hv.2
      rw [h_exp, hvv0, mul_zero, add_zero, ← stinespringForm_conj hΦ u v] at h_pos
      have h_norm_pos : (0 : ℝ) < ‖stinespringForm Φ u v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have h_norm_ne : (‖stinespringForm Φ u v‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt h_norm_pos
      have ht_mul : (t * stinespringForm Φ u v).re = -((stinespringForm Φ u u).re + 1) := by
        dsimp [t]
        rw [Complex.star_def] at h_prod
        rw [div_mul_eq_mul_div, mul_assoc, mul_comm ((starRingEnd ℂ) (stinespringForm Φ u v)), h_prod]
        have : (-(((stinespringForm Φ u u).re + 1 : ℝ) : ℂ) *
            ((‖stinespringForm Φ u v‖ ^ 2 : ℝ) : ℂ)) /
            ((‖stinespringForm Φ u v‖ ^ 2 : ℝ) : ℂ) =
            -(((stinespringForm Φ u u).re + 1 : ℝ) : ℂ) := by
          field_simp [Complex.ofReal_ne_zero.mpr h_norm_ne]
        rw [this]
        simp
      have h_pos' : 0 ≤ (stinespringForm Φ u u).re + (t * stinespringForm Φ u v).re +
          (star t * star (stinespringForm Φ u v)).re := by
        simpa [Complex.add_re] using h_pos
      have ht_conj : (star t * star (stinespringForm Φ u v)).re =
          -((stinespringForm Φ u u).re + 1) := by
        have h_eq_c : star t * star (stinespringForm Φ u v) = star (t * stinespringForm Φ u v) := by
          rw [star_mul, mul_comm]
        rw [h_eq_c, Complex.star_def, Complex.conj_re]
        exact ht_mul
      linarith [hu.1, h_pos']
    rw [h_zero, norm_zero, sq, mul_zero]
    exact mul_nonneg hu.1 hv.1
  · have hv_pos : 0 < (stinespringForm Φ v v).re := lt_of_le_of_ne hv.1 (Ne.symm hv0)
    let t : ℂ := -star (stinespringForm Φ u v) / ((stinespringForm Φ v v).re : ℂ)
    have h_pos := (stinespringForm_pos hΦ (u + t • v)).1
    have h_exp : stinespringForm Φ (u + t • v) (u + t • v) =
        stinespringForm Φ u u + t * stinespringForm Φ u v +
          star t * stinespringForm Φ v u + (star t * t) * stinespringForm Φ v v := by
      simp only [stinespringForm_add_left, stinespringForm_add_right,
        stinespringForm_smul_left, stinespringForm_smul_right]
      ring
    rw [h_exp, ← stinespringForm_conj hΦ u v] at h_pos
    have hvv_eq : stinespringForm Φ v v = ((stinespringForm Φ v v).re : ℂ) :=
      Complex.ext rfl hv.2
    rw [hvv_eq] at h_pos
    have h_simp : t * stinespringForm Φ u v + star t * star (stinespringForm Φ u v) +
        star t * t * ((stinespringForm Φ v v).re : ℂ) =
        -((‖stinespringForm Φ u v‖ ^ 2 / (stinespringForm Φ v v).re : ℝ) : ℂ) := by
      have h_conj_t : (starRingEnd ℂ) t = -stinespringForm Φ u v / ((stinespringForm Φ v v).re : ℂ) := by
        simp [t]
      change t * stinespringForm Φ u v + (starRingEnd ℂ) t * (starRingEnd ℂ) (stinespringForm Φ u v) +
        (starRingEnd ℂ) t * t * ((stinespringForm Φ v v).re : ℂ) = _
      rw [h_conj_t]
      dsimp [t]
      have hvv_ne : ((stinespringForm Φ v v).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos)
      field_simp [hvv_ne]
      rw [Complex.star_def] at h_prod
      rw [mul_comm ((starRingEnd ℂ) (stinespringForm Φ u v)) (stinespringForm Φ u v), h_prod]
      push_cast
      field_simp [hv_pos.ne']
      ring
    have h_rearr : stinespringForm Φ u u + t * stinespringForm Φ u v +
        star t * star (stinespringForm Φ u v) + star t * t * ((stinespringForm Φ v v).re : ℂ) =
        stinespringForm Φ u u + (t * stinespringForm Φ u v + star t * star (stinespringForm Φ u v) +
          star t * t * ((stinespringForm Φ v v).re : ℂ)) := by ring
    rw [h_rearr, h_simp] at h_pos
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h_pos
    exact (div_le_iff₀ hv_pos).mp (by linarith)

/-- Null space `N = { u | stinespringForm Φ u u = 0 }` of the GNS-Stinespring form. -/
def stinespringNull {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)} (hΦ : IsCompletelyPositiveAlg Φ) :
    Submodule ℂ (A × H →₀ ℂ) where
  carrier := { u | stinespringForm Φ u u = 0 }
  add_mem' {u v} hu hv := by
    have h_cs := stinespringForm_cauchy_schwarz hΦ u v
    have hu0 : stinespringForm Φ u u = 0 := hu
    have hv0 : stinespringForm Φ v v = 0 := hv
    rw [hu0, Complex.zero_re, zero_mul] at h_cs
    have huv0 : stinespringForm Φ u v = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (stinespringForm Φ u v)])
    have hvu0 : stinespringForm Φ v u = 0 := by
      rw [← stinespringForm_conj hΦ u v, huv0, star_zero]
    change stinespringForm Φ (u + v) (u + v) = 0
    rw [stinespringForm_add_left, stinespringForm_add_right, stinespringForm_add_right,
      hu0, hv0, huv0, hvu0]
    simp
  zero_mem' := by simp [stinespringForm]
  smul_mem' c {u} hu := by
    have hu0 : stinespringForm Φ u u = 0 := hu
    change stinespringForm Φ (c • u) (c • u) = 0
    rw [stinespringForm_smul_left, stinespringForm_smul_right, hu0]
    simp

universe u_A u_H

/-- **General Algebraic GNS-Stinespring Dilation Theorem**:
for any unital `*-algebra` `A` over `ℂ`, complex inner product space `H`, and completely positive
linear map `Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)`, there exist a `ℂ`-vector space `K`
(`(A × H →₀ ℂ) ⧸ stinespringNull hΦ`), a sesquilinear inner product `innerK : K → K → ℂ`,
a unital algebra homomorphism `π : A →ₐ[ℂ] (K →ₗ[ℂ] K)` respecting `star`, and a linear map
`V : H →ₗ[ℂ] K` such that:
1. `∀ (a : A) (x y : H), innerK (V x) (π a (V y)) = inner ℂ x (Φ a y)`,
2. `∀ (a : A) (ξ η : K), innerK (π (star a) ξ) η = innerK ξ (π a η)`,
3. if `Φ 1 = LinearMap.id`, then `∀ x y : H, innerK (V x) (V y) = inner ℂ x y`. -/
theorem stinespring_gns {A : Type u_A} {H : Type u_H} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : A →ₗ[ℂ] (H →ₗ[ℂ] H)} (hΦ : IsCompletelyPositiveAlg Φ) :
    ∃ (K : Type (max u_A u_H)) (_ : AddCommGroup K) (_ : Module ℂ K)
      (innerK : K → K → ℂ)
      (π : A →ₐ[ℂ] (K →ₗ[ℂ] K)) (V : H →ₗ[ℂ] K),
      (∀ (a : A) (x y : H), innerK (V x) (π a (V y)) = inner ℂ x (Φ a y)) ∧
      (∀ (a : A) (ξ η : K), innerK (π (star a) ξ) η = innerK ξ (π a η)) ∧
      (Φ 1 = LinearMap.id → ∀ x y : H, innerK (V x) (V y) = inner ℂ x y) := by
  classical
  let N := stinespringNull hΦ
  let K := (A × H →₀ ℂ) ⧸ N
  have h_well : ∀ u₁ u₂ v₁ v₂ : A × H →₀ ℂ,
      u₁ - u₂ ∈ N → v₁ - v₂ ∈ N → stinespringForm Φ u₁ v₁ = stinespringForm Φ u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv
    have h_cs1 := stinespringForm_cauchy_schwarz hΦ (u₁ - u₂) v₁
    have h_cs2 := stinespringForm_cauchy_schwarz hΦ u₂ (v₁ - v₂)
    have hu0 : stinespringForm Φ (u₁ - u₂) (u₁ - u₂) = 0 := hu
    have hv0 : stinespringForm Φ (v₁ - v₂) (v₁ - v₂) = 0 := hv
    rw [hu0, Complex.zero_re, zero_mul] at h_cs1
    rw [hv0, Complex.zero_re, mul_zero] at h_cs2
    have h1 : stinespringForm Φ (u₁ - u₂) v₁ = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (stinespringForm Φ (u₁ - u₂) v₁)])
    have h2 : stinespringForm Φ u₂ (v₁ - v₂) = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (stinespringForm Φ u₂ (v₁ - v₂))])
    have hu_eq : u₁ = (u₁ - u₂) + u₂ := by abel
    have hv_eq : v₁ = (v₁ - v₂) + v₂ := by abel
    calc
      stinespringForm Φ u₁ v₁
        = stinespringForm Φ ((u₁ - u₂) + u₂) v₁ := by rw [← hu_eq]
      _ = stinespringForm Φ (u₁ - u₂) v₁ + stinespringForm Φ u₂ v₁ :=
          stinespringForm_add_left Φ _ _ _
      _ = stinespringForm Φ u₂ ((v₁ - v₂) + v₂) := by rw [h1, zero_add, ← hv_eq]
      _ = stinespringForm Φ u₂ (v₁ - v₂) + stinespringForm Φ u₂ v₂ :=
          stinespringForm_add_right Φ _ _ _
      _ = stinespringForm Φ u₂ v₂ := by rw [h2, zero_add]
  have h_well_quot : ∀ u₁ v₁ u₂ v₂ : A × H →₀ ℂ,
      (N.quotientRel).r u₁ u₂ → (N.quotientRel).r v₁ v₂ →
      stinespringForm Φ u₁ v₁ = stinespringForm Φ u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ hu hv
    exact h_well u₁ u₂ v₁ v₂ ((Submodule.quotientRel_def N).mp hu)
      ((Submodule.quotientRel_def N).mp hv)
  let innerK : K → K → ℂ := Quotient.lift₂ (stinespringForm Φ) h_well_quot
  let act0 (a : A) : (A × H →₀ ℂ) →ₗ[ℂ] (A × H →₀ ℂ) :=
    Finsupp.lmapDomain ℂ ℂ (fun p : A × H => (a * p.1, p.2))
  have h_adj0 : ∀ (a : A) (u v : A × H →₀ ℂ),
      stinespringForm Φ (act0 (star a) u) v = stinespringForm Φ u (act0 a v) := by
    intro a u v
    simp only [stinespringForm, act0, Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by
        simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])
      (fun _ _ _ => by
        simp only [star_add, add_mul, Finsupp.sum, ← Finset.sum_add_distrib])]
    have h_inner : ∀ (p : A × H) (c : ℂ),
        v.sum (fun q d => star c * d * inner ℂ p.2 (Φ (star (star a * p.1) * q.1) q.2)) =
        (Finsupp.mapDomain (fun q : A × H => (a * q.1, q.2)) v).sum
          (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) := by
      intro p c
      symm
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
      simp only [Finsupp.sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [star_mul, star_star, mul_assoc]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => h_inner p (u p)
  have h_act_null : ∀ (a : A) (u : A × H →₀ ℂ), u ∈ N → act0 a u ∈ N := by
    intro a u hu
    have h_eq : stinespringForm Φ (act0 a u) (act0 a u) =
        stinespringForm Φ u (act0 (star a) (act0 a u)) := by
      rw [← h_adj0 (star a) u (act0 a u), star_star]
    have h_cs2 := stinespringForm_cauchy_schwarz hΦ u (act0 (star a) (act0 a u))
    have hu0 : stinespringForm Φ u u = 0 := hu
    rw [hu0, Complex.zero_re, zero_mul] at h_cs2
    change stinespringForm Φ (act0 a u) (act0 a u) = 0
    rw [h_eq]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (stinespringForm Φ u (act0 (star a) (act0 a u)))])
  let act (a : A) : K →ₗ[ℂ] K :=
    N.mapQ N (act0 a) fun u hu => h_act_null a u hu
  have h_sub_right : ∀ v x y : A × H →₀ ℂ,
      stinespringForm Φ v (x - y) = stinespringForm Φ v x - stinespringForm Φ v y := by
    intro v x y
    have : x = (x - y) + y := by abel
    conv_rhs => rw [this]
    rw [stinespringForm_add_right]
    ring
  let π : A →ₐ[ℂ] (K →ₗ[ℂ] K) :=
    { toFun := act
      map_one' := by
        apply LinearMap.ext
        intro ξ
        induction ξ using Quotient.inductionOn with
        | h u =>
          change Submodule.Quotient.mk (act0 1 u) = Submodule.Quotient.mk u
          congr 1
          ext p
          simp [act0, Finsupp.lmapDomain_apply, one_mul]
      map_mul' := fun a b => by
        apply LinearMap.ext
        intro ξ
        induction ξ using Quotient.inductionOn with
        | h u =>
          change Submodule.Quotient.mk (act0 (a * b) u) =
            Submodule.Quotient.mk (act0 a (act0 b u))
          congr 1
          simp [act0, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, mul_assoc]
      map_zero' := by
        apply LinearMap.ext
        intro ξ
        induction ξ using Quotient.inductionOn with
        | h u =>
          change Submodule.Quotient.mk (act0 0 u) = (0 : K)
          rw [Submodule.Quotient.mk_eq_zero]
          change stinespringForm Φ (act0 0 u) (act0 0 u) = 0
          simp only [stinespringForm, act0, Finsupp.lmapDomain_apply]
          rw [Finsupp.sum_mapDomain_index (fun _ => by
              simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])
            (fun _ _ _ => by
              simp only [star_add, add_mul, Finsupp.sum, ← Finset.sum_add_distrib])]
          refine Finset.sum_eq_zero fun p _ => ?_
          dsimp only
          rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add])]
          refine Finset.sum_eq_zero fun q _ => ?_
          simp
      map_add' := fun a b => by
        apply LinearMap.ext
        intro ξ
        induction ξ using Quotient.inductionOn with
        | h u =>
          change (act (a + b)) (Submodule.Quotient.mk u) =
            (act a) (Submodule.Quotient.mk u) + (act b) (Submodule.Quotient.mk u)
          dsimp only [act]
          rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
            ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
          let w := act0 (a + b) u - (act0 a u + act0 b u)
          change stinespringForm Φ w w = 0
          have hw : ∀ v, stinespringForm Φ v w = 0 := by
            intro v
            dsimp [w]
            rw [h_sub_right, stinespringForm_add_right]
            have h_sum_act : stinespringForm Φ v (act0 (a + b) u) =
                stinespringForm Φ v (act0 a u) + stinespringForm Φ v (act0 b u) := by
              simp only [stinespringForm, act0, Finsupp.lmapDomain_apply]
              have h_in : ∀ (p : A × H) (c : ℂ),
                  (Finsupp.mapDomain (fun q : A × H => ((a + b) * q.1, q.2)) u).sum
                    (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) =
                  (Finsupp.mapDomain (fun q : A × H => (a * q.1, q.2)) u).sum
                    (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) +
                  (Finsupp.mapDomain (fun q : A × H => (b * q.1, q.2)) u).sum
                    (fun q d => star c * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) := by
                intro p c
                rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]),
                  Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]),
                  Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
                simp only [Finsupp.sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ => ?_
                simp only [add_mul, mul_add, map_add, LinearMap.add_apply, inner_add_right]
              simp_rw [h_in]
              simp only [Finsupp.sum, Finset.sum_add_distrib]
            rw [h_sum_act, sub_self]
          exact hw w
      commutes' := fun c => by
        apply LinearMap.ext
        intro ξ
        induction ξ using Quotient.inductionOn with
        | h u =>
          change Submodule.Quotient.mk (act0 (algebraMap ℂ A c) u) =
            c • (Submodule.Quotient.mk u : K)
          rw [Algebra.algebraMap_eq_smul_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          let w := act0 (c • (1 : A)) u - c • u
          change stinespringForm Φ w w = 0
          have hw : ∀ v, stinespringForm Φ v w = 0 := by
            intro v
            dsimp [w]
            rw [h_sub_right, stinespringForm_smul_right]
            have h_smul_act : stinespringForm Φ v (act0 (c • (1 : A)) u) =
                c * stinespringForm Φ v u := by
              simp only [stinespringForm, act0, Finsupp.lmapDomain_apply]
              have h_in : ∀ (p : A × H) (c₀ : ℂ),
                  (Finsupp.mapDomain (fun q : A × H => (c • (1 : A) * q.1, q.2)) u).sum
                    (fun q d => star c₀ * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) =
                  c * u.sum (fun q d => star c₀ * d * inner ℂ p.2 (Φ (star p.1 * q.1) q.2)) := by
                intro p c₀
                rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
                  (fun _ _ _ => by simp [mul_add, add_mul])]
                simp only [Finsupp.sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                simp only [smul_mul_assoc, one_mul, mul_smul_comm, map_smul, LinearMap.smul_apply,
                  inner_smul_right]
                ring
              simp_rw [h_in]
              simp only [Finsupp.sum, Finset.mul_sum]
            rw [h_smul_act, sub_self]
          exact hw w }
  let V : H →ₗ[ℂ] K :=
    { toFun := fun x => Submodule.Quotient.mk (Finsupp.single ((1 : A), x) (1 : ℂ))
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        let w := Finsupp.single ((1 : A), x + y) (1 : ℂ) -
          (Finsupp.single ((1 : A), x) (1 : ℂ) + Finsupp.single ((1 : A), y) (1 : ℂ))
        change stinespringForm Φ w w = 0
        have hw : ∀ v, stinespringForm Φ v w = 0 := by
          intro v
          dsimp [w]
          rw [h_sub_right, stinespringForm_add_right]
          have h_add_s : stinespringForm Φ v (Finsupp.single ((1 : A), x + y) (1 : ℂ)) =
              stinespringForm Φ v (Finsupp.single ((1 : A), x) (1 : ℂ)) +
              stinespringForm Φ v (Finsupp.single ((1 : A), y) (1 : ℂ)) := by
            simp only [stinespringForm, Finsupp.sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [map_add, inner_add_right]
            ring
          rw [h_add_s, sub_self]
        exact hw w
      map_smul' := fun c x => by
        rw [← Submodule.Quotient.mk_smul, RingHom.id_apply, Submodule.Quotient.eq]
        let w := Finsupp.single ((1 : A), c • x) (1 : ℂ) -
          c • Finsupp.single ((1 : A), x) (1 : ℂ)
        change stinespringForm Φ w w = 0
        have hw : ∀ v, stinespringForm Φ v w = 0 := by
          intro v
          dsimp [w]
          rw [h_sub_right, stinespringForm_smul_right]
          have h_smul_s : stinespringForm Φ v (Finsupp.single ((1 : A), c • x) (1 : ℂ)) =
              c * stinespringForm Φ v (Finsupp.single ((1 : A), x) (1 : ℂ)) := by
            simp only [stinespringForm, Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [map_smul, inner_smul_right]
            ring
          rw [h_smul_s, sub_self]
        exact hw w }
  refine ⟨K, inferInstance, inferInstance, innerK, π, V, ?_, ?_, ?_⟩
  · intro a x y
    change stinespringForm Φ (Finsupp.single ((1 : A), x) (1 : ℂ))
      (act0 a (Finsupp.single ((1 : A), y) (1 : ℂ))) = inner ℂ x (Φ a y)
    simp [stinespringForm, act0, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · intro a ξ η
    induction ξ using Quotient.inductionOn with
    | h u =>
      induction η using Quotient.inductionOn with
      | h v => exact h_adj0 a u v
  · intro h1 x y
    change stinespringForm Φ (Finsupp.single ((1 : A), x) (1 : ℂ))
      (Finsupp.single ((1 : A), y) (1 : ℂ)) = inner ℂ x y
    simp [stinespringForm, h1]

end GeneralGNS

end StinespringDilation
