module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Parthasarathy's Theorem (Choi-Parthasarathy Extreme Points of UCP Maps)

This file formalizes Parthasarathy's theorem (also known as Choi's theorem on extreme points
of unital completely positive maps):
for a finite-dimensional unital completely positive map
`Φ : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)` given by `Φ(X) = ∑ i : Fin k, (V i)ᴴ * X * V i`
with linearly independent Kraus operators `{V i | i : Fin k}`,
`Φ` is an extreme point of the convex set `UCP n m` of unital completely positive maps
if and only if the family `{ (V i)ᴴ * V j | (i, j) : Fin k × Fin k }` is linearly independent.
-/

namespace ParthasarathyTheorem

@[expose] public section

open Matrix
open scoped ComplexOrder

/-- The Choi matrix of a linear map `Φ : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)`. -/
def choiMatrix {n m : ℕ} (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem choiMatrix_inj {n m : ℕ} {Φ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (h : choiMatrix Φ = choiMatrix Ψ) : Φ = Ψ := by
  ext X a b
  have hX : X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
    · simp
    · intro j _ hjs; simp [hjs]
    · intro hns; exact absurd (Finset.mem_univ s) hns
    · intro i _ hir; simp [hir]
    · intro hnr; exact absurd (Finset.mem_univ r) hnr
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := congrFun (congrFun h (i, a)) (j, b)
  simp only [choiMatrix, Matrix.of_apply] at hij
  rw [hij]

/-- Flattening a block matrix `A : M_p(M_n(ℂ))` into `M_{p × n}(ℂ)`. -/
def blockMatrix {p n : ℕ} (A : Matrix (Fin p) (Fin p) (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin p × Fin n) (Fin p × Fin n) ℂ :=
  Matrix.of fun u v => A u.1 v.1 u.2 v.2

/-- A linear map `Φ : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)` is completely positive if all block-wise
applications `A.map Φ` preserve positive semidefiniteness. -/
def IsCompletelyPositive {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (p : ℕ) (A : Matrix (Fin p) (Fin p) (Matrix (Fin n) (Fin n) ℂ)),
    (blockMatrix A).PosSemidef → (blockMatrix (A.map Φ)).PosSemidef

/-- The convex set of unital completely positive (UCP) maps `M_n(ℂ) →ₗ[ℂ] M_m(ℂ)`. -/
def UCP (n m : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :=
  { Φ | IsCompletelyPositive Φ ∧ Φ 1 = 1 }

/-- The Kraus map `X ↦ ∑ i, (V i)ᴴ * X * V i`. -/
noncomputable def krausMap {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := ∑ i : Fin k, (V i)ᴴ * X * V i
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- A generalized Kraus-type bilinear map `X ↦ ∑ i j, H i j • ((V i)ᴴ * X * V j)`. -/
noncomputable def genKrausMap {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ)
    (H : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := ∑ i : Fin k, ∑ j : Fin k, H i j • ((V i)ᴴ * X * V j)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm c, Finset.smul_sum, RingHom.id_apply]

/-- The matrix `M : Matrix (Fin k) (Fin n × Fin m) ℂ` whose `i`-th row is the
vectorization of `V i`. -/
def krausRowMatrix {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ) :
    Matrix (Fin k) (Fin n × Fin m) ℂ :=
  Matrix.of fun i p => V i p.1 p.2

theorem choiMatrix_genKrausMap {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ)
    (H : Matrix (Fin k) (Fin k) ℂ) :
    choiMatrix (genKrausMap V H) =
      (krausRowMatrix V)ᴴ * H * krausRowMatrix V := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [choiMatrix, genKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, krausRowMatrix]
  calc ∑ i : Fin k, ∑ j : Fin k, H i j * ((V i)ᴴ * Matrix.single a b (1 : ℂ) * V j) c d
      = ∑ i : Fin k, ∑ j : Fin k, H i j * (star (V i a c) * V j b d) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro r _ hra; simp [hra.symm]
          · intro hna; exact absurd (Finset.mem_univ a) hna
        · intro s _ hsb
          simp [hsb.symm]
        · intro hnb; exact absurd (Finset.mem_univ b) hnb
    _ = ∑ x : Fin k, (∑ i : Fin k, star (V i a c) * H i x) * V x b d := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring

theorem choiMatrix_krausMap {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ) :
    choiMatrix (krausMap V) = (krausRowMatrix V)ᴴ * krausRowMatrix V := by
  have h : krausMap V = genKrausMap V 1 := by
    ext X a b
    simp [krausMap, genKrausMap, Matrix.one_apply]
  rw [h, choiMatrix_genKrausMap, Matrix.mul_one]

/-- Helper: a single Kraus term `X ↦ Kᴴ * X * K` is completely positive. -/
private theorem isCompletelyPositive_conj {n m : ℕ} (K : Matrix (Fin n) (Fin m) ℂ) :
    IsCompletelyPositive (krausMap (fun _ : Fin 1 => K)) := by
  intro p A hA
  let D : Matrix (Fin p × Fin n) (Fin p × Fin m) ℂ :=
    Matrix.of fun u v => if u.1 = v.1 then K u.2 v.2 else 0
  have hEq : blockMatrix (A.map (krausMap (fun _ : Fin 1 => K))) = Dᴴ * blockMatrix A * D := by
    ext ⟨r, a⟩ ⟨s, b⟩
    have hL : (Kᴴ * A r s * K) a b =
        ∑ i : Fin n, ∑ j : Fin n, star (K i a) * A r s i j * K j b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp only [blockMatrix, Matrix.map_apply, krausMap, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [show (∑ x : Fin n, (∑ x_1 : Fin n, star (K x_1 a) * A r s x_1 x) * K x b) =
        ∑ i : Fin n, ∑ j : Fin n, star (K i a) * A r s i j * K j b by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]]
    have hR : (∑ v : Fin p × Fin n,
          (∑ u : Fin p × Fin n, star (if u.1 = r then K u.2 a else 0) * A u.1 v.1 u.2 v.2) *
            if v.1 = s then K v.2 b else 0) =
        ∑ i : Fin n, ∑ j : Fin n, star (K i a) * A r s i j * K j b := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
        · simp [Finset.sum_mul]
        · intro u _ hur; simp [hur]
        · intro hnr; exact absurd (Finset.mem_univ r) hnr
      · intro v _ hvs; simp [hvs]
      · intro hns; exact absurd (Finset.mem_univ s) hns
    exact hR.symm
  rw [hEq]
  exact hA.conjTranspose_mul_mul_same D

theorem isCompletelyPositive_add {n m : ℕ}
    {Φ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  intro p A hA
  have hEq : blockMatrix (A.map (Φ + Ψ)) = blockMatrix (A.map Φ) + blockMatrix (A.map Ψ) := by
    ext u v; simp [blockMatrix]
  rw [hEq]
  exact (hΦ p A hA).add (hΨ p A hA)

theorem isCompletelyPositive_smul {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hΦ : IsCompletelyPositive Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyPositive ((c : ℂ) • Φ) := by
  intro p A hA
  have hEq : blockMatrix (A.map ((c : ℂ) • Φ)) = (c : ℂ) • blockMatrix (A.map Φ) := by
    ext u v; simp [blockMatrix]
  rw [hEq]
  exact (hΦ p A hA).smul (show (0 : ℂ) ≤ (c : ℂ) by simpa using hc)

/-- **Choi's theorem**: a linear map `Φ : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)` is completely positive
if and only if its Choi matrix is positive semidefinite. -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  constructor
  · intro hcp
    let A : Matrix (Fin n) (Fin n) (Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.of fun i j => Matrix.single i j 1
    have hA : (blockMatrix A).PosSemidef := by
      let v : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0
      have hEq : blockMatrix A = Matrix.vecMulVec (star v) (star (star v)) := by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [blockMatrix, A, Matrix.of_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, v]
        split_ifs <;> simp_all
      rw [hEq]
      exact Matrix.posSemidef_vecMulVec_self_star (star v)
    have hFA : blockMatrix (A.map Φ) = choiMatrix Φ := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [blockMatrix, A, choiMatrix]
    rw [← hFA]
    exact hcp n A hA
  · intro hC
    have hHerm : (choiMatrix Φ).IsHermitian := hC.isHermitian
    let eig := hHerm.eigenvalues
    let U : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := hHerm.eigenvectorUnitary
    have hU : (choiMatrix Φ) = U * Matrix.diagonal (RCLike.ofReal ∘ eig) * Uᴴ := by
      simpa [U, eig, Matrix.star_eq_conjTranspose] using hHerm.spectral_theorem
    have heig_nonneg : ∀ r, 0 ≤ eig r := hC.eigenvalues_nonneg
    let K : (Fin n × Fin m) → Matrix (Fin n) (Fin m) ℂ := fun r =>
      Matrix.of fun i a => (Real.sqrt (eig r) : ℂ) * star (U (i, a) r)
    have hΦ_eq : Φ = ∑ r : Fin n × Fin m, krausMap (fun _ : Fin 1 => K r) := by
      apply choiMatrix_inj
      ext ⟨a, c⟩ ⟨b, d⟩
      have hC_entry := congrFun (congrFun hU (a, c)) (b, d)
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_apply, Finset.sum_mul] at hC_entry
      simp only [choiMatrix, LinearMap.coe_sum, Finset.sum_apply, Matrix.sum_apply,
        Matrix.of_apply, krausMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      rw [show (Φ (Matrix.single a b (1 : ℂ))) c d = choiMatrix Φ (a, c) (b, d) from rfl, hC_entry]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [K, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
              Complex.conj_conj, and_self, ↓reduceIte, mul_one]
            have hsq : (Real.sqrt (eig r) : ℂ) * (Real.sqrt (eig r) : ℂ) = (eig r : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig_nonneg r)]
            calc U (a, c) r * (eig r : ℂ) * star (U (b, d) r)
                = ((Real.sqrt (eig r) : ℂ) * (Real.sqrt (eig r) : ℂ)) *
                    (U (a, c) r * star (U (b, d) r)) := by rw [hsq]; ring
              _ = ((Real.sqrt (eig r) : ℂ) * U (a, c) r) *
                    ((Real.sqrt (eig r) : ℂ) * (starRingEnd ℂ) (U (b, d) r)) := by
                  simp only [Complex.star_def]; ring
          · intro x _ hxa; simp [hxa.symm]
          · intro hna; exact absurd (Finset.mem_univ a) hna
        · intro y _ hyb; simp [hyb.symm]
        · intro hnb; exact absurd (Finset.mem_univ b) hnb
      · intro s _ hsr; simp [hsr.symm]
      · intro hnr; exact absurd (Finset.mem_univ r) hnr
    rw [hΦ_eq]
    intro p A hA
    have hEq : blockMatrix (A.map ⇑(∑ r : Fin n × Fin m, krausMap (fun _ : Fin 1 => K r))) =
        ∑ r : Fin n × Fin m, blockMatrix (A.map ⇑(krausMap (fun _ : Fin 1 => K r))) := by
      ext u v; simp [blockMatrix]
    rw [hEq]
    refine Finset.sum_induction (fun r => blockMatrix (A.map ⇑(krausMap (fun _ : Fin 1 => K r))))
      (fun M => M.PosSemidef) (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero
      (fun r _ => isCompletelyPositive_conj (K r) p A hA)

theorem genKrausMap_isCompletelyPositive {n m k : ℕ}
    (V : Fin k → Matrix (Fin n) (Fin m) ℂ) {H : Matrix (Fin k) (Fin k) ℂ}
    (hH : H.PosSemidef) : IsCompletelyPositive (genKrausMap V H) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_genKrausMap]
  exact hH.conjTranspose_mul_mul_same (krausRowMatrix V)

theorem krausMap_mem_UCP {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ)
    (hunit : ∑ i : Fin k, (V i)ᴴ * V i = 1) : krausMap V ∈ UCP n m := by
  refine ⟨?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_krausMap]
    exact Matrix.posSemidef_conjTranspose_mul_self (krausRowMatrix V)
  · simp [krausMap, hunit]

private theorem star_dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    star w ⬝ᵥ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hre : ∑ p : ι, ‖w p‖ ^ 2 = 0 := by
      have h' := congrArg Complex.re h
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at h'
      exact h'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg _)] at hre
    ext p
    have hp := hre p (Finset.mem_univ p)
    rw [sq_eq_zero_iff, norm_eq_zero] at hp
    exact hp
  · rintro rfl; simp

private theorem gram_invertible_of_linearIndependent {n m k : ℕ}
    (V : Fin k → Matrix (Fin n) (Fin m) ℂ) (hV : LinearIndependent ℂ V) :
    IsUnit ((krausRowMatrix V) * (krausRowMatrix V)ᴴ) := by
  let M := krausRowMatrix V
  let G := M * Mᴴ
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hnu
  have hdet : G.det = 0 := by
    by_contra hne
    exact hnu (Ne.isUnit hne)
  obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : Mᴴ *ᵥ v = 0 := by
    have hdot : star v ⬝ᵥ (G *ᵥ v) = 0 := by rw [hGv, dotProduct_zero]
    have hnorm : star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) = 0 := by
      calc star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v)
          = (star v ᵥ* M) ⬝ᵥ (Mᴴ *ᵥ v) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star v ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (G *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := hdot
    exact (star_dotProduct_self_eq_zero_iff (Mᴴ *ᵥ v)).mp hnorm
  have hv_zero : v = 0 := by
    have hsum : ∑ i : Fin k, star (v i) • V i = 0 := by
      ext a b
      have hp := congrArg star (congrFun hMv (a, b))
      dsimp only [M, krausRowMatrix] at hp
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply, star_zero, star_sum, star_mul',
        star_star, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hp ⊢
      simpa only [mul_comm] using hp
    have hcoeff := (Fintype.linearIndependent_iff.mp hV) (fun i => star (v i)) hsum
    ext i
    exact star_eq_zero.mp (hcoeff i)
  exact hv0 hv_zero

private theorem one_add_smul_hermitian_posSemidef {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ}
    (hH : H.IsHermitian) {c : ℝ} (hc : ‖c‖ * (∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) ≤ 1) :
    (1 + (c : ℂ) • H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  · have hnorm_bound : ‖∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j‖ ≤
        (∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) * ∑ i : Fin k, ‖x i‖ ^ 2 := by
      calc ‖∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j‖
          ≤ ∑ i : Fin k, ∑ j : Fin k, ‖star (x i) * H i j * x j‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ = ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [norm_mul, norm_star]
            ring
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖ * ∑ r : Fin k, ‖x r‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hle : ‖x i‖ * ‖x j‖ ≤ (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
            have hi : ‖x i‖ ^ 2 ≤ ∑ r : Fin k, ‖x r‖ ^ 2 :=
              Finset.single_le_sum (fun r _ => sq_nonneg (‖x r‖)) (Finset.mem_univ i)
            have hj : ‖x j‖ ^ 2 ≤ ∑ r : Fin k, ‖x r‖ ^ 2 :=
              Finset.single_le_sum (fun r _ => sq_nonneg (‖x r‖)) (Finset.mem_univ j)
            linarith
        _ = (∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) * ∑ r : Fin k, ‖x r‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
    have hHerm_real : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
      have hstar : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
        calc star (star x ⬝ᵥ (H *ᵥ x))
            = star (H *ᵥ x) ⬝ᵥ x := (star_dotProduct (H *ᵥ x) x).symm
          _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
          _ = (star x ᵥ* H) ⬝ᵥ x := by rw [hH.eq]
          _ = star x ⬝ᵥ (H *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
      exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)
    have hdot_eq : star x ⬝ᵥ ((1 + (c : ℂ) • H) *ᵥ x) =
        ((∑ i : Fin k, ‖x i‖ ^ 2 : ℝ) : ℂ) + (c : ℂ) * (star x ⬝ᵥ (H *ᵥ x)) := by
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_sum]
    rw [hdot_eq, Complex.le_def]
    constructor
    · simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hre_le : ‖(star x ⬝ᵥ (H *ᵥ x)).re‖ ≤ ‖star x ⬝ᵥ (H *ᵥ x)‖ := Complex.abs_re_le_norm _
      have hH_sum : star x ⬝ᵥ (H *ᵥ x) = ∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hH_sum] at hre_le
      have h1 : -((c * (∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j).re)) ≤
          ‖c‖ * ‖(∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j).re‖ := by
        rw [← norm_mul, Real.norm_eq_abs]
        exact neg_le_abs _
      have h2 : ‖c‖ * ‖(∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j).re‖ ≤
          (‖c‖ * ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) * ∑ i : Fin k, ‖x i‖ ^ 2 := by
        calc ‖c‖ * ‖(∑ i : Fin k, ∑ j : Fin k, star (x i) * H i j * x j).re‖
            ≤ ‖c‖ * ((∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) * ∑ i : Fin k, ‖x i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hre_le.trans hnorm_bound) (norm_nonneg _)
          _ = (‖c‖ * ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) * ∑ i : Fin k, ‖x i‖ ^ 2 := by ring
      have h3 : (‖c‖ * ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖) * ∑ i : Fin k, ‖x i‖ ^ 2 ≤
          1 * ∑ i : Fin k, ‖x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hH_sum]
      linarith
    · simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        zero_mul, hHerm_real, mul_zero, add_zero]

/-- **Parthasarathy's theorem** (Choi 1975):
for a unital completely positive map `Φ(X) = ∑ i, (V i)ᴴ * X * V i` with linearly independent
Kraus operators `V`, `Φ` is an extreme point of `UCP n m` if and only if
`{ (V i)ᴴ * V j | (i, j) : Fin k × Fin k }` is linearly independent. -/
theorem parthasarathy_theorem {n m k : ℕ} (V : Fin k → Matrix (Fin n) (Fin m) ℂ)
    (hV : LinearIndependent ℂ V) (hunit : ∑ i : Fin k, (V i)ᴴ * V i = 1) :
    krausMap V ∈ Set.extremePoints ℝ (UCP n m) ↔
      LinearIndependent ℂ (fun p : Fin k × Fin k => (V p.1)ᴴ * V p.2) := by
  constructor
  · intro hExt
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_conj : ∑ i : Fin k, ∑ j : Fin k, star (c (j, i)) • ((V i)ᴴ * V j) = 0 := by
      have h0 := congrArg Matrix.conjTranspose hc
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] at h0
      rw [Finset.sum_comm] at h0
      exact h0
    let H₁ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (1 / 2 : ℂ) * (c (i, j) + star (c (j, i)))
    let H₂ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
      (1 / (2 * Complex.I) : ℂ) * (c (i, j) - star (c (j, i)))
    have hH_zero : ∀ H : Matrix (Fin k) (Fin k) ℂ, H.IsHermitian →
        (∑ i : Fin k, ∑ j : Fin k, H i j • ((V i)ᴴ * V j) = 0) → H = 0 := by
      intro H hH_herm hH_sum
      let ε : ℝ := (1 + ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖)⁻¹
      have hε_pos : 0 < ε := by positivity
      have hε_bound : ‖ε‖ * ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖ ≤ 1 := by
        rw [Real.norm_of_nonneg hε_pos.le]
        rw [inv_mul_le_one₀ (by positivity)]
        linarith
      have hε_neg_bound : ‖-ε‖ * ∑ i : Fin k, ∑ j : Fin k, ‖H i j‖ ≤ 1 := by
        simpa [norm_neg] using hε_bound
      let Φ₁ := genKrausMap V (1 + (ε : ℂ) • H)
      let Φ₂ := genKrausMap V (1 + ((-ε : ℝ) : ℂ) • H)
      have hΦ₁_mem : Φ₁ ∈ UCP n m := by
        refine ⟨genKrausMap_isCompletelyPositive V (one_add_smul_hermitian_posSemidef hH_herm hε_bound), ?_⟩
        simp only [Φ₁, genKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin k, ∑ j : Fin k, (if i = j then (1 : ℂ) else 0) •
            ((V i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V j) = 1 := by
          simp [Matrix.mul_one, hunit]
        have h2 : ∑ i : Fin k, ∑ j : Fin k, ((ε : ℂ) * H i j) •
            ((V i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V j) = 0 := by
          simp_rw [← smul_smul, ← Finset.smul_sum, Matrix.mul_one, hH_sum, smul_zero]
        rw [h1, h2, add_zero]
      have hΦ₂_mem : Φ₂ ∈ UCP n m := by
        refine ⟨genKrausMap_isCompletelyPositive V (one_add_smul_hermitian_posSemidef hH_herm hε_neg_bound), ?_⟩
        simp only [Φ₂, genKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin k, ∑ j : Fin k, (if i = j then (1 : ℂ) else 0) •
            ((V i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V j) = 1 := by
          simp [Matrix.mul_one, hunit]
        have h2 : ∑ i : Fin k, ∑ j : Fin k, (((-ε : ℝ) : ℂ) * H i j) •
            ((V i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V j) = 0 := by
          simp_rw [← smul_smul, ← Finset.smul_sum, Matrix.mul_one, hH_sum, smul_zero]
        rw [h1, h2, add_zero]
      have hmid : krausMap V ∈ openSegment ℝ Φ₁ Φ₂ := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext X a b
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul, Φ₁, Φ₂,
          genKrausMap, krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul]
        push_cast
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        have hsum_eq : ∑ i : Fin k, ∑ j : Fin k,
            ((1 / 2 : ℂ) * ((if i = j then (1 : ℂ) else 0) + (ε : ℂ) * H i j) *
                ((V i)ᴴ * X * V j) a b +
              (1 / 2 : ℂ) * ((if i = j then (1 : ℂ) else 0) + (-(ε : ℂ)) * H i j) *
                ((V i)ᴴ * X * V j) a b) =
            ∑ i : Fin k, ((V i)ᴴ * X * V i) a b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [hji.symm]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        simpa only [mul_assoc] using hsum_eq
      have hEq := hExt.2 hΦ₁_mem hΦ₂_mem hmid
      have hC : choiMatrix Φ₁ = choiMatrix (krausMap V) := congrArg choiMatrix hEq
      rw [choiMatrix_genKrausMap, choiMatrix_krausMap] at hC
      have hMHM : (krausRowMatrix V)ᴴ * H * krausRowMatrix V = 0 := by
        have h1 : (krausRowMatrix V)ᴴ * (1 + (ε : ℂ) • H) * krausRowMatrix V =
            (krausRowMatrix V)ᴴ * krausRowMatrix V +
              (ε : ℂ) • ((krausRowMatrix V)ᴴ * H * krausRowMatrix V) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        rw [h1] at hC
        have h2 : (ε : ℂ) • ((krausRowMatrix V)ᴴ * H * krausRowMatrix V) = 0 := by
          simpa using sub_eq_zero.mpr hC
        exact (smul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hε_pos.ne')
      have hG := gram_invertible_of_linearIndependent V hV
      let G := krausRowMatrix V * (krausRowMatrix V)ᴴ
      let Ginv := hG.unit⁻¹
      have hGHG : G * H * G = 0 := by
        calc G * H * G = krausRowMatrix V * ((krausRowMatrix V)ᴴ * H * krausRowMatrix V) *
              (krausRowMatrix V)ᴴ := by simp only [G, Matrix.mul_assoc]
          _ = 0 := by rw [hMHM, Matrix.mul_zero, Matrix.zero_mul]
      have hmul1 : Ginv.1 * G = 1 := hG.unit.inv_mul
      have hmul2 : G * Ginv.1 = 1 := hG.unit.mul_inv
      calc H = (Ginv.1 * G) * H * (G * Ginv.1) := by rw [hmul1, hmul2, Matrix.one_mul, Matrix.mul_one]
        _ = Ginv.1 * (G * H * G) * Ginv.1 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hGHG, Matrix.mul_zero, Matrix.zero_mul]
    have hH₁_herm : H₁.IsHermitian := by
      ext i j; simp [H₁, Matrix.conjTranspose_apply]; ring
    have hH₂_herm : H₂.IsHermitian := by
      ext i j; simp [H₂, Matrix.conjTranspose_apply, Complex.conj_I]; ring
    have hH₁_sum : ∑ i : Fin k, ∑ j : Fin k, H₁ i j • ((V i)ᴴ * V j) = 0 := by
      simp only [H₁, Matrix.of_apply, mul_add, add_smul, Finset.sum_add_distrib, ← smul_smul,
        ← Finset.smul_sum]
      rw [Fintype.sum_prod_type] at hc
      rw [hc, hc_conj, smul_zero, add_zero]
    have hH₂_sum : ∑ i : Fin k, ∑ j : Fin k, H₂ i j • ((V i)ᴴ * V j) = 0 := by
      simp only [H₂, Matrix.of_apply, mul_sub, sub_smul, Finset.sum_sub_distrib, ← smul_smul,
        ← Finset.smul_sum]
      rw [Fintype.sum_prod_type] at hc
      rw [hc, hc_conj, smul_zero, sub_zero]
    have h1 := hH_zero H₁ hH₁_herm hH₁_sum
    have h2 := hH_zero H₂ hH₂_herm hH₂_sum
    rintro ⟨i, j⟩
    have e1 := congrFun (congrFun h1 i) j
    have e2 := congrFun (congrFun h2 i) j
    simp only [Matrix.zero_apply] at e1 e2
    have hsum : H₁ i j + Complex.I * H₂ i j = c (i, j) := by
      simp only [H₁, H₂, Matrix.of_apply]
      field_simp [Complex.I_ne_zero]
      ring
    rw [← hsum, e1, e2, mul_zero, add_zero]
  · intro hVV
    refine ⟨krausMap_mem_UCP V hunit, ?_⟩
    rintro Φ₁ hΦ₁ Φ₂ hΦ₂ ⟨a, b, ha, hb, hab, hsum⟩
    have hC₁ : (choiMatrix Φ₁).PosSemidef :=
      (isCompletelyPositive_iff_choiMatrix_posSemidef Φ₁).mp hΦ₁.1
    have hC₂ : (choiMatrix Φ₂).PosSemidef :=
      (isCompletelyPositive_iff_choiMatrix_posSemidef Φ₂).mp hΦ₂.1
    have hC_sum : (a : ℂ) • choiMatrix Φ₁ + (b : ℂ) • choiMatrix Φ₂ =
        (krausRowMatrix V)ᴴ * krausRowMatrix V := by
      rw [← choiMatrix_krausMap V, ← hsum]
      ext ⟨i, c⟩ ⟨j, d⟩
      simp [choiMatrix]
    have hker : ∀ u : Fin n × Fin m → ℂ, (krausRowMatrix V) *ᵥ u = 0 →
        choiMatrix Φ₁ *ᵥ u = 0 := by
      intro u hu
      have hdot : (a : ℂ) * (star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u)) +
          (b : ℂ) * (star u ⬝ᵥ (choiMatrix Φ₂ *ᵥ u)) = 0 := by
        calc (a : ℂ) * (star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u)) +
              (b : ℂ) * (star u ⬝ᵥ (choiMatrix Φ₂ *ᵥ u))
            = star u ⬝ᵥ (((a : ℂ) • choiMatrix Φ₁ + (b : ℂ) • choiMatrix Φ₂) *ᵥ u) := by
              simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
                smul_eq_mul]
          _ = star u ⬝ᵥ (((krausRowMatrix V)ᴴ * krausRowMatrix V) *ᵥ u) := by rw [hC_sum]
          _ = star (krausRowMatrix V *ᵥ u) ⬝ᵥ (krausRowMatrix V *ᵥ u) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = 0 := by rw [hu, dotProduct_zero]
      have hC₁u := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₁).2 u
      have hC₂u := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₂).2 u
      have hre1 : 0 ≤ (star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u)).re := (Complex.le_def.mp hC₁u).1
      have him1 : (star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u)).im = 0 := (Complex.le_def.mp hC₁u).2.symm
      have hre2 : 0 ≤ (star u ⬝ᵥ (choiMatrix Φ₂ *ᵥ u)).re := (Complex.le_def.mp hC₂u).1
      have hre_sum : a * (star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u)).re +
          b * (star u ⬝ᵥ (choiMatrix Φ₂ *ᵥ u)).re = 0 := by
        have := congrArg Complex.re hdot
        simpa using this
      have hre1_zero : (star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u)).re = 0 := by nlinarith
      have hdot1 : star u ⬝ᵥ (choiMatrix Φ₁ *ᵥ u) = 0 :=
        Complex.ext hre1_zero him1
      exact hC₁.dotProduct_mulVec_zero_iff.mp hdot1
    let M := krausRowMatrix V
    have hG := gram_invertible_of_linearIndependent V hV
    let Ginv := hG.unit⁻¹.1
    let P : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := Mᴴ * Ginv * M
    have hMP : M * (1 - P) = 0 := by
      calc M * (1 - P) = M - (M * Mᴴ) * Ginv * M := by
            simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = M - (1 : Matrix (Fin k) (Fin k) ℂ) * M := by
            have hmul : (M * Mᴴ) * Ginv = 1 := hG.unit.mul_inv
            rw [hmul]
        _ = 0 := by simp
    have hC₁P : choiMatrix Φ₁ * (1 - P) = 0 := by
      ext u v
      have hcol : choiMatrix Φ₁ *ᵥ (fun r => (1 - P) r v) = 0 := by
        apply hker
        ext i
        have := congrFun (congrFun hMP i) v
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hcol u
    have hC₁_eq_CP : choiMatrix Φ₁ = choiMatrix Φ₁ * P :=
      sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_one] using hC₁P)
    have hP_herm : Pᴴ = P := by
      have hGinv_herm : Ginvᴴ = Ginv := by
        have hG_herm : (M * Mᴴ)ᴴ = M * Mᴴ := by
          simp [Matrix.conjTranspose_mul]
        have h1 : (M * Mᴴ) * Ginvᴴ = 1 := by
          have := congrArg Matrix.conjTranspose hG.unit.inv_mul
          simpa [Ginv, Matrix.conjTranspose_mul, hG_herm] using this
        have hmul : Ginv * (M * Mᴴ) = 1 := hG.unit.inv_mul
        calc Ginvᴴ = 1 * Ginvᴴ := (Matrix.one_mul _).symm
          _ = (Ginv * (M * Mᴴ)) * Ginvᴴ := by rw [hmul]
          _ = Ginv * ((M * Mᴴ) * Ginvᴴ) := by simp [Matrix.mul_assoc]
          _ = Ginv := by rw [h1, Matrix.mul_one]
      simp [P, Matrix.conjTranspose_mul, hGinv_herm, Matrix.mul_assoc]
    have hC₁_eq_PCP : choiMatrix Φ₁ = P * choiMatrix Φ₁ * P := by
      conv_lhs => rw [hC₁_eq_CP]
      conv_lhs => lhs; rw [← hC₁.isHermitian.eq, hC₁_eq_CP, Matrix.conjTranspose_mul, hP_herm,
        hC₁.isHermitian.eq]
    let H₁ : Matrix (Fin k) (Fin k) ℂ := Ginv * M * choiMatrix Φ₁ * Mᴴ * Ginv
    have hC₁_kraus : choiMatrix Φ₁ = choiMatrix (genKrausMap V H₁) := by
      rw [choiMatrix_genKrausMap]
      simpa [P, H₁, Matrix.mul_assoc] using hC₁_eq_PCP
    have hΦ₁_eq : Φ₁ = genKrausMap V H₁ := choiMatrix_inj hC₁_kraus
    have hH₁_one : H₁ = 1 := by
      have h1 : ∑ i : Fin k, ∑ j : Fin k, (H₁ - 1) i j • ((V i)ᴴ * V j) = 0 := by
        have hPhi1 : Φ₁ 1 = 1 := hΦ₁.2
        rw [hΦ₁_eq] at hPhi1
        simp only [genKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one] at hPhi1
        have hone : ∑ i : Fin k, ∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) ℂ) i j • ((V i)ᴴ * V j) = 1 := by
          simp [Matrix.one_apply, hunit]
        simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, hPhi1, hone, sub_self]
      have h1' : ∑ p : Fin k × Fin k, (H₁ - 1) p.1 p.2 • ((V p.1)ᴴ * V p.2) = 0 := by
        rwa [Fintype.sum_prod_type]
      have hcoeff := (Fintype.linearIndependent_iff.mp hVV) (fun p => (H₁ - 1) p.1 p.2) h1'
      ext i j
      exact sub_eq_zero.mp (hcoeff (i, j))
    have hΦ₁_fin : Φ₁ = krausMap V := by
      rw [hΦ₁_eq, hH₁_one]
      ext X a b
      simp [genKrausMap, krausMap, Matrix.one_apply]
    exact hΦ₁_fin

end

end ParthasarathyTheorem
