module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Hirzebruch Signature Theorem (Signature Ring & L-Genus)

This file formalizes the algebraic core of Hirzebruch's signature theorem:
1. The signature `σ(Q) = n₊ - n₋` of a finite-dimensional real symmetric bilinear form `Q`
   via its real spectrum (`Matrix.IsHermitian.eigenvalues`).
2. **Sylvester's law of inertia**: `posIndex`, `negIndex`, and `signature` are invariant under
   congruence `Q ↦ Pᵀ * Q * P` for any invertible matrix `P`.
3. **Signature ring homomorphisms**:
   - Additivity under direct sum: `σ(Q₁ ⊕ Q₂) = σ(Q₁) + σ(Q₂)`.
   - Multiplicativity under tensor/Kronecker product: `σ(Q₁ ⊗ Q₂) = σ(Q₁) * σ(Q₂)`.
   - **Cobordism invariance** (vanishing on metabolic forms): if a nondegenerate symmetric form
     `Q` on `ℝ^{2k}` admits a `k`-dimensional isotropic subspace, then `σ(Q) = 0`.
4. **Hirzebruch's multiplicative `L`-genus**:
   - The formal power series `L(x) = x / tanh x ∈ ℚ[[x]]` defined via `L(x) * (sinh x / x) = cosh x`,
     verified through degree `4`: `L(x) = 1 + x²/3 - x⁴/45 + ...`.
   - The multiplicative polynomials `L₁(p₁) = p₁/3` and `L₂(p₁, p₂) = (7 p₂ - p₁²)/45`,
     verified on `ℂP²`, `ℂP⁴`, and `ℂP² × ℂP²` to match `σ(ℂP^{2k}) = 1` and `σ(ℂP² × ℂP²) = 1`.
-/

public section

namespace HirzebruchSignature

open Matrix Finset

section Signature

/-- Convert a real symmetric matrix hypothesis `Q.IsSymm` to `Q.IsHermitian`. -/
lemma isHermitian_of_isSymm {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm) :
    Q.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hQ.apply j i]

/-- Positive inertia index `n₊(Q)`: the number of strictly positive eigenvalues of a real
symmetric matrix `Q`. -/
noncomputable def posIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) : ℕ :=
  #{i : Fin n | 0 < (isHermitian_of_isSymm hQ).eigenvalues i}

/-- Negative inertia index `n₋(Q)`: the number of strictly negative eigenvalues of a real
symmetric matrix `Q`. -/
noncomputable def negIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) : ℕ :=
  #{i : Fin n | (isHermitian_of_isSymm hQ).eigenvalues i < 0}

/-- Signature `σ(Q) = n₊(Q) - n₋(Q)` of a finite-dimensional real symmetric bilinear form `Q`. -/
noncomputable def signature {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) : ℤ :=
  (posIndex hQ : ℤ) - (negIndex hQ : ℤ)

/-- Signum of a real number in `ℤ`: `1` if `x > 0`, `-1` if `x < 0`, `0` if `x = 0`. -/
noncomputable def rsign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma rsign_mul (x y : ℝ) : rsign (x * y) = rsign x * rsign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    simp [rsign, hx, hy, hxy, not_lt.mpr hx.le, not_lt.mpr hy.le]
  · simp [rsign]
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    simp [rsign, hx, hy, hxy, not_lt.mpr hx.le, not_lt.mpr hxy.le]
  · simp [rsign]
  · simp [rsign]
  · simp [rsign]
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    simp [rsign, hx, hy, hxy, not_lt.mpr hy.le, not_lt.mpr hxy.le]
  · simp [rsign]
  · have hxy : 0 < x * y := mul_pos hx hy
    simp [rsign, hx, hy, hxy]

lemma sum_rsign_eq_pos_sub_neg {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, rsign (f i)) =
      (#{i : ι | 0 < f i} : ℤ) - (#{i : ι | f i < 0} : ℤ) := by
  classical
  have h_split : ∀ i : ι,
      rsign (f i) = (if 0 < f i then (1 : ℤ) else 0) - (if f i < 0 then (1 : ℤ) else 0) := by
    intro i
    rcases lt_trichotomy (f i) 0 with h | h | h
    · simp [rsign, h, not_lt.mpr h.le]
    · simp [rsign, h]
    · simp [rsign, h, not_lt.mpr h.le]
  simp_rw [h_split, Finset.sum_sub_distrib, Finset.sum_boole]

lemma signature_eq_sum_rsign {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    signature hQ = ∑ i : Fin n, rsign ((isHermitian_of_isSymm hQ).eigenvalues i) := by
  rw [signature, posIndex, negIndex, sum_rsign_eq_pos_sub_neg]

/-- Spectral quadratic form identity: in the orthonormal eigenbasis `b` of `Q`,
`x ⬝ᵥ (Q *ᵥ x) = ∑ j, λ_j * ⟪b_j, x⟫²`. -/
lemma dotProduct_mulVec_eigenbasis {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) =
      ∑ j : Fin n, (isHermitian_of_isSymm hQ).eigenvalues j *
        (@inner ℝ (EuclideanSpace ℝ (Fin n)) _
          ((isHermitian_of_isSymm hQ).eigenvectorBasis j) (WithLp.toLp 2 x)) ^ 2 := by
  let hH := isHermitian_of_isSymm hQ
  let b := hH.eigenvectorBasis
  let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hx_sum : xe = ∑ j : Fin n, (@inner ℝ _ _ (b j) xe) • b j :=
    (b.sum_repr' xe).symm
  have hx_ofLp : x = ∑ j : Fin n, (@inner ℝ _ _ (b j) xe) • (b j).ofLp := by
    have := congrArg WithLp.ofLp hx_sum
    simpa [xe] using this
  have hQx : Q *ᵥ x = ∑ j : Fin n, ((@inner ℝ _ _ (b j) xe) * hH.eigenvalues j) • (b j).ofLp := by
    conv_lhs => rw [hx_ofLp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis, smul_smul]
  rw [hQx]
  conv_lhs => rw [hx_ofLp]
  rw [sum_dotProduct]
  simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_orth : ∀ k : Fin n, (b j).ofLp ⬝ᵥ (b k).ofLp = if j = k then 1 else 0 := by
    intro k
    have horth := b.orthonormal
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j) (b k) = if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk; simp [horth.1 j]
      · simp [hjk, horth.2 hjk]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hinner
  simp_rw [h_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- A subspace `W ≤ (Fin n → ℝ)` is `Q`-positive definite if `x ⬝ᵥ (Q *ᵥ x) > 0` for all
nonzero `x ∈ W`. -/
def IsPosDefOn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x)

/-- Variational characterization of `posIndex`: there exists a `Q`-positive definite subspace
of dimension `posIndex hQ`. -/
lemma exists_posDefOn_posIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    ∃ W : Submodule ℝ (Fin n → ℝ), IsPosDefOn Q W ∧ Module.finrank ℝ W = posIndex hQ := by
  let hH := isHermitian_of_isSymm hQ
  let b := hH.eigenvectorBasis
  let I : Finset (Fin n) := univ.filter (fun j => 0 < hH.eigenvalues j)
  let v : I → (Fin n → ℝ) := fun j => (b j.1).ofLp
  have hv_indep : LinearIndependent ℝ v := by
    have hb_indep : LinearIndependent ℝ (fun j : Fin n => (b j).ofLp) := by
      have := b.toBasis.linearIndependent
      exact this.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
        (LinearEquiv.ker _)
    exact hb_indep.comp Subtype.val Subtype.val_injective
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  refine ⟨W, ?_, ?_⟩
  · intro x hx hne
    rw [dotProduct_mulVec_eigenbasis hQ x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hcoeff_notin : ∀ k : Fin n, k ∉ I →
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp)) = 0 := by
      intro k hk
      have h_toLp : WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp) = ∑ j : I, c j • b j.1 := by
        ext i; simp
      rw [h_toLp, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_smul_right]
      have hkj : k ≠ j.1 := fun h => hk (h ▸ j.2)
      rw [b.orthonormal.2 hkj, mul_zero]
    have hex_ne : ∃ k : Fin n,
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_e : WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp) = 0 := by
        rw [← b.sum_repr' (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp))]
        simp only [hall, zero_smul, Finset.sum_const_zero]
      apply hne
      simpa using congrArg WithLp.ofLp hzero_e
    obtain ⟨k, hk_ne⟩ := hex_ne
    have hkI : k ∈ I := by
      by_contra hnotin
      exact hk_ne (hcoeff_notin k hnotin)
    have h_pos_k : 0 < hH.eigenvalues k *
        (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp))) ^ 2 := by
      have hlam : 0 < hH.eigenvalues k := by simpa [I] using hkI
      exact mul_pos hlam (sq_pos_of_ne_zero hk_ne)
    have h_nonneg : ∀ j ∈ univ, 0 ≤ hH.eigenvalues j *
        (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp))) ^ 2 := by
      intro j _
      by_cases hj : j ∈ I
      · have hlam : 0 < hH.eigenvalues j := by simpa [I] using hj
        exact mul_nonneg hlam.le (sq_nonneg _)
      · rw [hcoeff_notin j hj, sq, mul_zero, mul_zero]
    exact Finset.sum_pos' h_nonneg ⟨k, mem_univ k, h_pos_k⟩
  · rw [finrank_span_eq_card hv_indep, Fintype.card_coe]
    rfl

/-- Any `Q`-positive definite subspace has dimension at most `posIndex hQ`. -/
lemma finrank_le_posIndex_of_isPosDefOn {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {W : Submodule ℝ (Fin n → ℝ)} (hW : IsPosDefOn Q W) :
    Module.finrank ℝ W ≤ posIndex hQ := by
  let hH := isHermitian_of_isSymm hQ
  let b := hH.eigenvectorBasis
  let J : Finset (Fin n) := univ.filter (fun j => hH.eigenvalues j ≤ 0)
  let v : J → (Fin n → ℝ) := fun j => (b j.1).ofLp
  have hv_indep : LinearIndependent ℝ v := by
    have hb_indep : LinearIndependent ℝ (fun j : Fin n => (b j).ofLp) := by
      have := b.toBasis.linearIndependent
      exact this.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    exact hb_indep.comp Subtype.val Subtype.val_injective
  let Wle : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  have hWle_nonpos : ∀ x ∈ Wle, x ⬝ᵥ (Q *ᵥ x) ≤ 0 := by
    intro x hx
    rw [dotProduct_mulVec_eigenbasis hQ x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : j ∈ J
    · have hlam : hH.eigenvalues j ≤ 0 := by simpa [J] using hj
      exact mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _)
    · have hcoeff : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j)
          (WithLp.toLp 2 (∑ i : J, c i • (b i.1).ofLp)) = 0 := by
        have h_toLp : WithLp.toLp 2 (∑ i : J, c i • (b i.1).ofLp) = ∑ i : J, c i • b i.1 := by
          ext k; simp
        rw [h_toLp, inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right]
        have hji : j ≠ i.1 := fun h => hj (h ▸ i.2)
        rw [b.orthonormal.2 hji, mul_zero]
      rw [hcoeff, sq, mul_zero, mul_zero]
  have h_disj : W ⊓ Wle = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    by_contra hne
    have hpos := hW x hx.1 hne
    have hnonpos := hWle_nonpos x hx.2
    linarith
  have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq W Wle
  rw [h_disj, finrank_bot, add_zero] at h_dim_sum
  have h_le_n : Module.finrank ℝ W + Module.finrank ℝ Wle ≤ n := by
    rw [← h_dim_sum]
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ Wle)
  have hWle_dim : Module.finrank ℝ Wle = J.card := by
    rw [finrank_span_eq_card hv_indep, Fintype.card_coe]
  have h_part : posIndex hQ + J.card = n := by
    unfold posIndex
    have h_disj_IJ : Disjoint (univ.filter (fun j => 0 < hH.eigenvalues j)) J := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; linarith
    have h_union : univ.filter (fun j => 0 < hH.eigenvalues j) ∪ J = univ := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, J]
      exact ⟨fun _ => trivial, fun _ => lt_or_ge 0 (hH.eigenvalues j)⟩
    rw [← Finset.card_union_of_disjoint h_disj_IJ, h_union, Finset.card_univ, Fintype.card_fin]
  omega

/-- A subspace `W ≤ (Fin n → ℝ)` is `Q`-negative definite if `x ⬝ᵥ (Q *ᵥ x) < 0` for all
nonzero `x ∈ W`. -/
def IsNegDefOn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → x ⬝ᵥ (Q *ᵥ x) < 0

/-- Variational characterization of `negIndex`: there exists a `Q`-negative definite subspace
of dimension `negIndex hQ`. -/
lemma exists_negDefOn_negIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    ∃ W : Submodule ℝ (Fin n → ℝ), IsNegDefOn Q W ∧ Module.finrank ℝ W = negIndex hQ := by
  let hH := isHermitian_of_isSymm hQ
  let b := hH.eigenvectorBasis
  let I : Finset (Fin n) := univ.filter (fun j => hH.eigenvalues j < 0)
  let v : I → (Fin n → ℝ) := fun j => (b j.1).ofLp
  have hv_indep : LinearIndependent ℝ v := by
    have hb_indep : LinearIndependent ℝ (fun j : Fin n => (b j).ofLp) := by
      have := b.toBasis.linearIndependent
      exact this.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    exact hb_indep.comp Subtype.val Subtype.val_injective
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  refine ⟨W, ?_, ?_⟩
  · intro x hx hne
    rw [dotProduct_mulVec_eigenbasis hQ x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hcoeff_notin : ∀ k : Fin n, k ∉ I →
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp)) = 0 := by
      intro k hk
      have h_toLp : WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp) = ∑ j : I, c j • b j.1 := by
        ext i; simp
      rw [h_toLp, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_smul_right]
      have hkj : k ≠ j.1 := fun h => hk (h ▸ j.2)
      rw [b.orthonormal.2 hkj, mul_zero]
    have hex_ne : ∃ k : Fin n,
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_e : WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp) = 0 := by
        rw [← b.sum_repr' (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp))]
        simp only [hall, zero_smul, Finset.sum_const_zero]
      apply hne
      simpa using congrArg WithLp.ofLp hzero_e
    obtain ⟨k, hk_ne⟩ := hex_ne
    have hkI : k ∈ I := by
      by_contra hnotin
      exact hk_ne (hcoeff_notin k hnotin)
    have h_neg_k : hH.eigenvalues k *
        (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp))) ^ 2 < 0 := by
      have hlam : hH.eigenvalues k < 0 := by simpa [I] using hkI
      exact mul_neg_of_neg_of_pos hlam (sq_pos_of_ne_zero hk_ne)
    have h_nonpos : ∀ j ∈ univ, hH.eigenvalues j *
        (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j)
          (WithLp.toLp 2 (∑ j : I, c j • (b j.1).ofLp))) ^ 2 ≤ 0 := by
      intro j _
      by_cases hj : j ∈ I
      · have hlam : hH.eigenvalues j < 0 := by simpa [I] using hj
        exact mul_nonpos_of_nonpos_of_nonneg hlam.le (sq_nonneg _)
      · rw [hcoeff_notin j hj, sq, mul_zero, mul_zero]
    rw [← neg_pos, ← Finset.sum_neg_distrib]
    exact Finset.sum_pos' (fun j hj => neg_nonneg.mpr (h_nonpos j hj))
      ⟨k, mem_univ k, neg_pos.mpr h_neg_k⟩
  · rw [finrank_span_eq_card hv_indep, Fintype.card_coe]
    rfl

/-- Any `Q`-negative definite subspace has dimension at most `negIndex hQ`. -/
lemma finrank_le_negIndex_of_isNegDefOn {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {W : Submodule ℝ (Fin n → ℝ)} (hW : IsNegDefOn Q W) :
    Module.finrank ℝ W ≤ negIndex hQ := by
  let hH := isHermitian_of_isSymm hQ
  let b := hH.eigenvectorBasis
  let J : Finset (Fin n) := univ.filter (fun j => 0 ≤ hH.eigenvalues j)
  let v : J → (Fin n → ℝ) := fun j => (b j.1).ofLp
  have hv_indep : LinearIndependent ℝ v := by
    have hb_indep : LinearIndependent ℝ (fun j : Fin n => (b j).ofLp) := by
      have := b.toBasis.linearIndependent
      exact this.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    exact hb_indep.comp Subtype.val Subtype.val_injective
  let Wge : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  have hWge_nonneg : ∀ x ∈ Wge, 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    intro x hx
    rw [dotProduct_mulVec_eigenbasis hQ x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j ∈ J
    · have hlam : 0 ≤ hH.eigenvalues j := by simpa [J] using hj
      exact mul_nonneg hlam (sq_nonneg _)
    · have hcoeff : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j)
          (WithLp.toLp 2 (∑ i : J, c i • (b i.1).ofLp)) = 0 := by
        have h_toLp : WithLp.toLp 2 (∑ i : J, c i • (b i.1).ofLp) = ∑ i : J, c i • b i.1 := by
          ext k; simp
        rw [h_toLp, inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right]
        have hji : j ≠ i.1 := fun h => hj (h ▸ i.2)
        rw [b.orthonormal.2 hji, mul_zero]
      rw [hcoeff, sq, mul_zero, mul_zero]
  have h_disj : W ⊓ Wge = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    by_contra hne
    have hneg := hW x hx.1 hne
    have hnonneg := hWge_nonneg x hx.2
    linarith
  have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq W Wge
  rw [h_disj, finrank_bot, add_zero] at h_dim_sum
  have h_le_n : Module.finrank ℝ W + Module.finrank ℝ Wge ≤ n := by
    rw [← h_dim_sum]
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ Wge)
  have hWge_dim : Module.finrank ℝ Wge = J.card := by
    rw [finrank_span_eq_card hv_indep, Fintype.card_coe]
  have h_part : negIndex hQ + J.card = n := by
    unfold negIndex
    have h_disj_IJ : Disjoint (univ.filter (fun j => hH.eigenvalues j < 0)) J := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; linarith
    have h_union : univ.filter (fun j => hH.eigenvalues j < 0) ∪ J = univ := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, J]
      exact ⟨fun _ => trivial, fun _ => lt_or_ge (hH.eigenvalues j) 0⟩
    rw [← Finset.card_union_of_disjoint h_disj_IJ, h_union, Finset.card_univ, Fintype.card_fin]
  omega

lemma isSymm_transpose_mul_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin n) (Fin n) ℝ) : (Pᵀ * Q * P).IsSymm := by
  change (Pᵀ * Q * P)ᵀ = Pᵀ * Q * P
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

private lemma dotProduct_congr_mulVec {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Pᵀ * Q * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (Q *ᵥ (P *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

private lemma posIndex_congr_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) :
    posIndex (isSymm_transpose_mul_mul hQ P) ≤ posIndex hQ := by
  obtain ⟨W, hW_pd, hW_dim⟩ := exists_posDefOn_posIndex (isSymm_transpose_mul_mul hQ P)
  have hP_inj : Function.Injective (Matrix.mulVecLin P) := by
    intro x y h
    have hxy := congrArg (P⁻¹ *ᵥ ·) h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP] using hxy
  let W' : Submodule ℝ (Fin n → ℝ) := W.map (Matrix.mulVecLin P)
  have hW'_pd : IsPosDefOn Q W' := by
    rintro y hy hy_ne
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx_ne : x ≠ 0 := fun hx0 => hy_ne (by simp [hx0])
    simpa [Matrix.mulVecLin_apply, dotProduct_congr_mulVec] using hW_pd x hx hx_ne
  have hW'_dim : Module.finrank ℝ W' = Module.finrank ℝ W :=
    (W.equivMapOfInjective (Matrix.mulVecLin P) hP_inj).symm.finrank_eq
  rw [← hW_dim, ← hW'_dim]
  exact finrank_le_posIndex_of_isPosDefOn hQ hW'_pd

private lemma negIndex_congr_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) :
    negIndex (isSymm_transpose_mul_mul hQ P) ≤ negIndex hQ := by
  obtain ⟨W, hW_nd, hW_dim⟩ := exists_negDefOn_negIndex (isSymm_transpose_mul_mul hQ P)
  have hP_inj : Function.Injective (Matrix.mulVecLin P) := by
    intro x y h
    have hxy := congrArg (P⁻¹ *ᵥ ·) h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP] using hxy
  let W' : Submodule ℝ (Fin n → ℝ) := W.map (Matrix.mulVecLin P)
  have hW'_nd : IsNegDefOn Q W' := by
    rintro y hy hy_ne
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx_ne : x ≠ 0 := fun hx0 => hy_ne (by simp [hx0])
    simpa [Matrix.mulVecLin_apply, dotProduct_congr_mulVec] using hW_nd x hx hx_ne
  have hW'_dim : Module.finrank ℝ W' = Module.finrank ℝ W :=
    (W.equivMapOfInjective (Matrix.mulVecLin P) hP_inj).symm.finrank_eq
  rw [← hW_dim, ← hW'_dim]
  exact finrank_le_negIndex_of_isNegDefOn hQ hW'_nd

/-- **Sylvester's law of inertia (positive index)**: congruent real symmetric matrices have
the same positive inertia index. -/
theorem sylvester_posIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) :
    posIndex (isSymm_transpose_mul_mul hQ P) = posIndex hQ := by
  apply le_antisymm (posIndex_congr_le hQ hP)
  have hPinv_det : IsUnit (P⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hP.ringInverse
  have h_back : posIndex (isSymm_transpose_mul_mul (isSymm_transpose_mul_mul hQ P) P⁻¹) ≤
      posIndex (isSymm_transpose_mul_mul hQ P) :=
    posIndex_congr_le (isSymm_transpose_mul_mul hQ P) hPinv_det
  have h_eq : (P⁻¹)ᵀ * (Pᵀ * Q * P) * P⁻¹ = Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
  simpa [h_eq] using h_back

/-- **Sylvester's law of inertia (negative index)**: congruent real symmetric matrices have
the same negative inertia index. -/
theorem sylvester_negIndex {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) :
    negIndex (isSymm_transpose_mul_mul hQ P) = negIndex hQ := by
  apply le_antisymm (negIndex_congr_le hQ hP)
  have hPinv_det : IsUnit (P⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hP.ringInverse
  have h_back : negIndex (isSymm_transpose_mul_mul (isSymm_transpose_mul_mul hQ P) P⁻¹) ≤
      negIndex (isSymm_transpose_mul_mul hQ P) :=
    negIndex_congr_le (isSymm_transpose_mul_mul hQ P) hPinv_det
  have h_eq : (P⁻¹)ᵀ * (Pᵀ * Q * P) * P⁻¹ = Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
  simpa [h_eq] using h_back

/-- **Sylvester's law of inertia**: the signature of a real symmetric bilinear form is
invariant under congruence `Q ↦ Pᵀ * Q * P` for any invertible `P`. -/
theorem sylvester_inertia {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) :
    signature (isSymm_transpose_mul_mul hQ P) = signature hQ := by
  rw [signature, signature, sylvester_posIndex hQ hP, sylvester_negIndex hQ hP]

lemma isSymm_diagonal {n : ℕ} (d : Fin n → ℝ) : (Matrix.diagonal d).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply, eq_comm]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma posIndex_diagonal {n : ℕ} (d : Fin n → ℝ) :
    posIndex (isSymm_diagonal d) = #{i : Fin n | 0 < d i} := by
  let D := Matrix.diagonal d
  have hD : D.IsSymm := isSymm_diagonal d
  have h_dot : ∀ x : Fin n → ℝ, x ⬝ᵥ (D *ᵥ x) = ∑ i : Fin n, d i * (x i) ^ 2 := by
    intro x
    simp only [D, Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  let I : Finset (Fin n) := univ.filter (fun i => 0 < d i)
  let J : Finset (Fin n) := univ.filter (fun i => d i ≤ 0)
  let e : Fin n → (Fin n → ℝ) := fun i => Pi.single i (1 : ℝ)
  have he_indep : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h0 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Pi.zero_apply] at h0
    rw [Finset.sum_ite_eq] at h0
    simpa [hi] using h0
  let Wpos : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun i : I => e i.1))
  have hWpos_pd : IsPosDefOn D Wpos := by
    intro x hx hne
    rw [h_dot x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hx_coord : ∀ k : Fin n, (∑ i : I, c i • e i.1) k =
        if hk : k ∈ I then c ⟨k, hk⟩ else 0 := by
      intro k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hk : k ∈ I
      · simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · rintro ⟨j, hj⟩ _ hne_jk
          have : k ≠ j := fun h => hne_jk (Subtype.ext h.symm)
          simp [this]
        · intro hmem; exact absurd (mem_univ _) hmem
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ => ?_
        have : k ≠ j := fun h => hk (h ▸ hj)
        simp [this]
    have hex : ∃ k : Fin n, (∑ i : I, c i • e i.1) k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨k, hk_ne⟩ := hex
    have hkI : k ∈ I := by
      by_contra hnotin
      exact hk_ne (by rw [hx_coord k]; simp [hnotin])
    have hk_pos : 0 < d k * ((∑ i : I, c i • e i.1) k) ^ 2 := by
      have hdk : 0 < d k := by simpa [I] using hkI
      exact mul_pos hdk (sq_pos_of_ne_zero hk_ne)
    have h_nonneg : ∀ j ∈ univ, 0 ≤ d j * ((∑ i : I, c i • e i.1) j) ^ 2 := by
      intro j _
      by_cases hj : j ∈ I
      · have hdj : 0 < d j := by simpa [I] using hj
        exact mul_nonneg hdj.le (sq_nonneg _)
      · rw [hx_coord j]; simp [hj]
    exact Finset.sum_pos' h_nonneg ⟨k, mem_univ k, hk_pos⟩
  have hWpos_dim : Module.finrank ℝ Wpos = I.card := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (e ∘ Subtype.val))) = I.card
    rw [finrank_span_eq_card (he_indep.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
  have h_le : I.card ≤ posIndex hD := by
    rw [← hWpos_dim]
    exact finrank_le_posIndex_of_isPosDefOn hD hWpos_pd
  let Wle : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun i : J => e i.1))
  have hWle_nonpos : ∀ x ∈ Wle, x ⬝ᵥ (D *ᵥ x) ≤ 0 := by
    intro x hx
    rw [h_dot x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : j ∈ J
    · have hdj : d j ≤ 0 := by simpa [J] using hj
      exact mul_nonpos_of_nonpos_of_nonneg hdj (sq_nonneg _)
    · have hj0 : (∑ i : J, c i • e i.1) j = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite,
          mul_one, mul_zero]
        refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ => ?_
        have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
      rw [hj0, sq, mul_zero, mul_zero]
  have hWle_dim : Module.finrank ℝ Wle = J.card := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (e ∘ Subtype.val))) = J.card
    rw [finrank_span_eq_card (he_indep.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
  obtain ⟨W, hW_pd, hW_dim⟩ := exists_posDefOn_posIndex hD
  have h_disj : W ⊓ Wle = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    by_contra hne
    have h1 := hW_pd x hx.1 hne
    have h2 := hWle_nonpos x hx.2
    linarith
  have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq W Wle
  rw [h_disj, finrank_bot, add_zero] at h_dim_sum
  have h_le_n : Module.finrank ℝ W + Module.finrank ℝ Wle ≤ n := by
    rw [← h_dim_sum]
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ Wle)
  have h_part : I.card + J.card = n := by
    have h_disj_IJ : Disjoint I J := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; linarith
    have h_union : I ∪ J = univ := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, I, J]
      exact ⟨fun _ => trivial, fun _ => lt_or_ge 0 (d j)⟩
    rw [← Finset.card_union_of_disjoint h_disj_IJ, h_union, Finset.card_univ, Fintype.card_fin]
  have h_ge : posIndex hD ≤ I.card := by
    rw [← hW_dim]
    linarith
  exact le_antisymm h_ge h_le

private lemma negIndex_diagonal {n : ℕ} (d : Fin n → ℝ) :
    negIndex (isSymm_diagonal d) = #{i : Fin n | d i < 0} := by
  let D := Matrix.diagonal d
  have hD : D.IsSymm := isSymm_diagonal d
  have h_dot : ∀ x : Fin n → ℝ, x ⬝ᵥ (D *ᵥ x) = ∑ i : Fin n, d i * (x i) ^ 2 := by
    intro x
    simp only [D, Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  let I : Finset (Fin n) := univ.filter (fun i => d i < 0)
  let J : Finset (Fin n) := univ.filter (fun i => 0 ≤ d i)
  let e : Fin n → (Fin n → ℝ) := fun i => Pi.single i (1 : ℝ)
  have he_indep : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h0 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Pi.zero_apply] at h0
    rw [Finset.sum_ite_eq] at h0
    simpa [hi] using h0
  let Wneg : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun i : I => e i.1))
  have hWneg_nd : IsNegDefOn D Wneg := by
    intro x hx hne
    rw [h_dot x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hx_coord : ∀ k : Fin n, (∑ i : I, c i • e i.1) k =
        if hk : k ∈ I then c ⟨k, hk⟩ else 0 := by
      intro k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hk : k ∈ I
      · simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · rintro ⟨j, hj⟩ _ hne_jk
          have : k ≠ j := fun h => hne_jk (Subtype.ext h.symm)
          simp [this]
        · intro hmem; exact absurd (mem_univ _) hmem
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ => ?_
        have : k ≠ j := fun h => hk (h ▸ hj)
        simp [this]
    have hex : ∃ k : Fin n, (∑ i : I, c i • e i.1) k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨k, hk_ne⟩ := hex
    have hkI : k ∈ I := by
      by_contra hnotin
      exact hk_ne (by rw [hx_coord k]; simp [hnotin])
    have hk_neg : d k * ((∑ i : I, c i • e i.1) k) ^ 2 < 0 := by
      have hdk : d k < 0 := by simpa [I] using hkI
      exact mul_neg_of_neg_of_pos hdk (sq_pos_of_ne_zero hk_ne)
    have h_nonpos : ∀ j ∈ univ, d j * ((∑ i : I, c i • e i.1) j) ^ 2 ≤ 0 := by
      intro j _
      by_cases hj : j ∈ I
      · have hdj : d j < 0 := by simpa [I] using hj
        exact mul_nonpos_of_nonpos_of_nonneg hdj.le (sq_nonneg _)
      · rw [hx_coord j]; simp [hj]
    rw [← neg_pos, ← Finset.sum_neg_distrib]
    exact Finset.sum_pos' (fun j hj => neg_nonneg.mpr (h_nonpos j hj))
      ⟨k, mem_univ k, neg_pos.mpr hk_neg⟩
  have hWneg_dim : Module.finrank ℝ Wneg = I.card := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (e ∘ Subtype.val))) = I.card
    rw [finrank_span_eq_card (he_indep.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
  have h_le : I.card ≤ negIndex hD := by
    rw [← hWneg_dim]
    exact finrank_le_negIndex_of_isNegDefOn hD hWneg_nd
  let Wge : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun i : J => e i.1))
  have hWge_nonneg : ∀ x ∈ Wge, 0 ≤ x ⬝ᵥ (D *ᵥ x) := by
    intro x hx
    rw [h_dot x]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j ∈ J
    · have hdj : 0 ≤ d j := by simpa [J] using hj
      exact mul_nonneg hdj (sq_nonneg _)
    · have hj0 : (∑ i : J, c i • e i.1) j = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite,
          mul_one, mul_zero]
        refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ => ?_
        have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
      rw [hj0, sq, mul_zero, mul_zero]
  have hWge_dim : Module.finrank ℝ Wge = J.card := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (e ∘ Subtype.val))) = J.card
    rw [finrank_span_eq_card (he_indep.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
  obtain ⟨W, hW_nd, hW_dim⟩ := exists_negDefOn_negIndex hD
  have h_disj : W ⊓ Wge = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    by_contra hne
    have h1 := hW_nd x hx.1 hne
    have h2 := hWge_nonneg x hx.2
    linarith
  have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq W Wge
  rw [h_disj, finrank_bot, add_zero] at h_dim_sum
  have h_le_n : Module.finrank ℝ W + Module.finrank ℝ Wge ≤ n := by
    rw [← h_dim_sum]
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ Wge)
  have h_part : I.card + J.card = n := by
    have h_disj_IJ : Disjoint I J := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; linarith
    have h_union : I ∪ J = univ := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, I, J]
      exact ⟨fun _ => trivial, fun _ => lt_or_ge (d j) 0⟩
    rw [← Finset.card_union_of_disjoint h_disj_IJ, h_union, Finset.card_univ, Fintype.card_fin]
  have h_ge : negIndex hD ≤ I.card := by
    rw [← hW_dim]
    linarith
  exact le_antisymm h_ge h_le

/-- Signature of a diagonal matrix `diagonal d` is `∑ i, rsign (d i)`. -/
theorem signature_diagonal {n : ℕ} (d : Fin n → ℝ) :
    signature (isSymm_diagonal d) = ∑ i : Fin n, rsign (d i) := by
  rw [signature, posIndex_diagonal, negIndex_diagonal, sum_rsign_eq_pos_sub_neg]

private lemma exists_orth_diag {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧
      Pᵀ * Matrix.diagonal ((isHermitian_of_isSymm hQ).eigenvalues) * P = Q := by
  let hH := isHermitian_of_isSymm hQ
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hU_unit : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hP_det : IsUnit (Uᵀ).det := by
    have hdet : U.det * (Uᵀ).det = 1 := by
      rw [← Matrix.det_mul, hU_unit, Matrix.det_one]
    exact ⟨⟨(Uᵀ).det, U.det, by rw [mul_comm]; exact hdet, hdet⟩, rfl⟩
  have h_spec : Q = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  refine ⟨Uᵀ, hP_det, ?_⟩
  rw [Matrix.transpose_transpose]
  exact h_spec.symm

/-- Direct sum `Q₁ ⊕ Q₂` of two real symmetric matrices on `Fin (n₁ + n₂)`. -/
def directSumMatrix {n₁ n₂ : ℕ} (Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
  (Matrix.fromBlocks Q₁ 0 0 Q₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma isSymm_directSum {n₁ n₂ : ℕ} {Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ} (hQ₁ : Q₁.IsSymm)
    {Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hQ₂ : Q₂.IsSymm) :
    (directSumMatrix Q₁ Q₂).IsSymm := by
  ext i j
  simp only [directSumMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | b <;> rcases finSumFinEquiv.symm j with a' | b'
  · simp [hQ₁.apply a' a]
  · simp
  · simp
  · simp [hQ₂.apply b' b]

/-- **Additivity of the signature** under orthogonal direct sum: `σ(Q₁ ⊕ Q₂) = σ(Q₁) + σ(Q₂)`. -/
theorem signature_directSum {n₁ n₂ : ℕ} {Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ} (hQ₁ : Q₁.IsSymm)
    {Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hQ₂ : Q₂.IsSymm) :
    signature (isSymm_directSum hQ₁ hQ₂) = signature hQ₁ + signature hQ₂ := by
  obtain ⟨P₁, hP₁_det, hP₁_eq⟩ := exists_orth_diag hQ₁
  obtain ⟨P₂, hP₂_det, hP₂_eq⟩ := exists_orth_diag hQ₂
  let d₁ := (isHermitian_of_isSymm hQ₁).eigenvalues
  let d₂ := (isHermitian_of_isSymm hQ₂).eigenvalues
  let d : Fin (n₁ + n₂) → ℝ := Sum.elim d₁ d₂ ∘ finSumFinEquiv.symm
  let P := directSumMatrix P₁ P₂
  have hP_det : IsUnit P.det := by
    have hdet : P.det = P₁.det * P₂.det := by
      unfold P directSumMatrix
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
    rw [hdet]
    exact hP₁_det.mul hP₂_det
  have h_congr : Pᵀ * Matrix.diagonal d * P = directSumMatrix Q₁ Q₂ := by
    have hdiag_eq : Matrix.diagonal d =
        (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext a b
      simp only [d, Matrix.diagonal_apply, Matrix.submatrix_apply, Function.comp_apply]
      rcases ha : finSumFinEquiv.symm a with a₁ | a₂ <;>
        rcases hb : finSumFinEquiv.symm b with b₁ | b₂
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
        have heq : a = b ↔ a₁ = b₁ := by
          constructor <;> intro h
          · subst h; rw [ha] at hb; exact Sum.inl.inj hb
          · subst h; apply finSumFinEquiv.symm.injective; rw [ha, hb]
        simp [heq]
      · simp [show a ≠ b by intro h; subst h; rw [ha] at hb; cases hb]
      · simp [show a ≠ b by intro h; subst h; rw [ha] at hb; cases hb]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        have heq : a = b ↔ a₂ = b₂ := by
          constructor <;> intro h
          · subst h; rw [ha] at hb; exact Sum.inr.inj hb
          · subst h; apply finSumFinEquiv.symm.injective; rw [ha, hb]
        simp [heq]
    have h_mat : Pᵀ * Matrix.diagonal d * P =
        ((Matrix.fromBlocks P₁ᵀ 0 0 P₂ᵀ *
          Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) *
          Matrix.fromBlocks P₁ 0 0 P₂)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have hPt : Pᵀ = (Matrix.fromBlocks P₁ᵀ 0 0 P₂ᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
        ext a b
        simp only [P, directSumMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
        rcases finSumFinEquiv.symm a with a₁ | a₂ <;>
          rcases finSumFinEquiv.symm b with b₁ | b₂ <;> simp
      rw [hPt, hdiag_eq]
      change ((Matrix.fromBlocks P₁ᵀ 0 0 P₂ᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          (Matrix.fromBlocks (diagonal d₁) 0 0 (diagonal d₂)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *
          (Matrix.fromBlocks P₁ 0 0 P₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
      rw [← Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm,
        ← Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm]
    have h_fromBlocks : Matrix.fromBlocks P₁ᵀ 0 0 P₂ᵀ *
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) *
        Matrix.fromBlocks P₁ 0 0 P₂ = Matrix.fromBlocks Q₁ 0 0 Q₂ := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      dsimp only [d₁, d₂]
      rw [hP₁_eq, hP₂_eq]
    rw [h_mat, h_fromBlocks]
    rfl
  have h_sig_eq := sylvester_inertia (isSymm_diagonal d) hP_det
  have h_sig_congr : signature (isSymm_directSum hQ₁ hQ₂) = signature (isSymm_diagonal d) := by
    convert h_sig_eq using 2
    exact h_congr.symm
  rw [h_sig_congr, signature_diagonal]
  let g : Fin n₁ ⊕ Fin n₂ → ℤ := fun s => match s with
    | Sum.inl i => rsign (d₁ i)
    | Sum.inr j => rsign (d₂ j)
  have h_sum_eq : (∑ i : Fin (n₁ + n₂), rsign (d i)) = ∑ s : Fin n₁ ⊕ Fin n₂, g s := by
    refine Fintype.sum_equiv finSumFinEquiv.symm _ g fun i => ?_
    rcases ha : finSumFinEquiv.symm i with a | b <;> simp [d, g, ha]
  rw [h_sum_eq, Fintype.sum_sum_type]
  have h1 : signature hQ₁ = ∑ i : Fin n₁, rsign (d₁ i) := signature_eq_sum_rsign hQ₁
  have h2 : signature hQ₂ = ∑ j : Fin n₂, rsign (d₂ j) := signature_eq_sum_rsign hQ₂
  rw [h1, h2]

/-- Tensor (Kronecker) product `Q₁ ⊗ Q₂` of two real symmetric matrices on `Fin (n₁ * n₂)`. -/
def tensorMatrix {n₁ n₂ : ℕ} (Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ) : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ :=
  (Matrix.kronecker Q₁ Q₂).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

lemma isSymm_tensorMatrix {n₁ n₂ : ℕ} {Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ} (hQ₁ : Q₁.IsSymm)
    {Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hQ₂ : Q₂.IsSymm) :
    (tensorMatrix Q₁ Q₂).IsSymm := by
  ext i j
  simp only [tensorMatrix, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  rw [hQ₁.apply _ _, hQ₂.apply _ _]

/-- **Multiplicativity of the signature** under tensor product: `σ(Q₁ ⊗ Q₂) = σ(Q₁) * σ(Q₂)`. -/
theorem signature_kronecker {n₁ n₂ : ℕ} {Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ} (hQ₁ : Q₁.IsSymm)
    {Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hQ₂ : Q₂.IsSymm) :
    signature (isSymm_tensorMatrix hQ₁ hQ₂) = signature hQ₁ * signature hQ₂ := by
  obtain ⟨P₁, hP₁_det, hP₁_eq⟩ := exists_orth_diag hQ₁
  obtain ⟨P₂, hP₂_det, hP₂_eq⟩ := exists_orth_diag hQ₂
  let d₁ := (isHermitian_of_isSymm hQ₁).eigenvalues
  let d₂ := (isHermitian_of_isSymm hQ₂).eigenvalues
  let d : Fin (n₁ * n₂) → ℝ := fun k =>
    let p := finProdFinEquiv.symm k
    d₁ p.1 * d₂ p.2
  let P := tensorMatrix P₁ P₂
  have hP_det : IsUnit P.det := by
    let Pinv := tensorMatrix P₁⁻¹ P₂⁻¹
    have hmul : P * Pinv = 1 := by
      ext i j
      simp only [P, Pinv, tensorMatrix, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        Matrix.kronecker, Matrix.kroneckerMap_apply]
      let f₁ : Fin n₁ × Fin n₂ → ℝ := fun p =>
        (P₁ (finProdFinEquiv.symm i).1 p.1 * P₂ (finProdFinEquiv.symm i).2 p.2) *
        (P₁⁻¹ p.1 (finProdFinEquiv.symm j).1 * P₂⁻¹ p.2 (finProdFinEquiv.symm j).2)
      have h_reindex : (∑ k : Fin (n₁ * n₂), f₁ (finProdFinEquiv.symm k)) =
          ∑ p : Fin n₁ × Fin n₂, f₁ p :=
        Fintype.sum_equiv finProdFinEquiv.symm _ f₁ (fun _ => rfl)
      change (∑ k : Fin (n₁ * n₂), f₁ (finProdFinEquiv.symm k)) = if i = j then 1 else 0
      rw [h_reindex]
      have h_fact : (∑ p : Fin n₁ × Fin n₂,
          (P₁ (finProdFinEquiv.symm i).1 p.1 * P₂ (finProdFinEquiv.symm i).2 p.2) *
          (P₁⁻¹ p.1 (finProdFinEquiv.symm j).1 * P₂⁻¹ p.2 (finProdFinEquiv.symm j).2)) =
          (∑ a : Fin n₁, P₁ (finProdFinEquiv.symm i).1 a * P₁⁻¹ a (finProdFinEquiv.symm j).1) *
          (∑ b : Fin n₂, P₂ (finProdFinEquiv.symm i).2 b * P₂⁻¹ b (finProdFinEquiv.symm j).2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [h_fact]
      have h1 : (∑ a : Fin n₁, P₁ (finProdFinEquiv.symm i).1 a * P₁⁻¹ a (finProdFinEquiv.symm j).1) =
          if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Matrix.mul_nonsing_inv P₁ hP₁_det) (finProdFinEquiv.symm i).1)
            (finProdFinEquiv.symm j).1
      have h2 : (∑ b : Fin n₂, P₂ (finProdFinEquiv.symm i).2 b * P₂⁻¹ b (finProdFinEquiv.symm j).2) =
          if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Matrix.mul_nonsing_inv P₂ hP₂_det) (finProdFinEquiv.symm i).2)
            (finProdFinEquiv.symm j).2
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
          fun h => hij (finProdFinEquiv.symm.injective h)
        by_cases h1eq : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
        · have h2ne : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
            intro h2eq; exact hij' (Prod.ext h1eq h2eq)
          simp only [h1eq, h2ne, hij, ↓reduceIte, mul_zero]
        · simp only [h1eq, hij, ↓reduceIte, zero_mul]
    have hdet : P.det * Pinv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact ⟨⟨P.det, Pinv.det, hdet, by rw [mul_comm]; exact hdet⟩, rfl⟩
  have h_congr : Pᵀ * Matrix.diagonal d * P = tensorMatrix Q₁ Q₂ := by
    ext i j
    simp only [P, tensorMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply]
    have h_lhs : (∑ k : Fin (n₁ * n₂),
        (∑ r : Fin (n₁ * n₂),
          P₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm i).1 *
            P₂ (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm i).2 *
            Matrix.diagonal d r k) *
        (P₁ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1 *
          P₂ (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm j).2)) =
        (∑ k : Fin (n₁ * n₂),
          (P₁ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm i).1 *
            P₂ (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm i).2 * d k) *
          (P₁ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1 *
            P₂ (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm j).2)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro hk; exact absurd (mem_univ k) hk
    rw [h_lhs]
    dsimp only [d]
    let f₂ : Fin n₁ × Fin n₂ → ℝ := fun p =>
      (P₁ p.1 (finProdFinEquiv.symm i).1 * P₂ p.2 (finProdFinEquiv.symm i).2 * (d₁ p.1 * d₂ p.2)) *
      (P₁ p.1 (finProdFinEquiv.symm j).1 * P₂ p.2 (finProdFinEquiv.symm j).2)
    have h_reindex2 : (∑ k : Fin (n₁ * n₂), f₂ (finProdFinEquiv.symm k)) =
        ∑ p : Fin n₁ × Fin n₂, f₂ p :=
      Fintype.sum_equiv finProdFinEquiv.symm _ f₂ (fun _ => rfl)
    change (∑ k : Fin (n₁ * n₂), f₂ (finProdFinEquiv.symm k)) =
      Q₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        Q₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    rw [h_reindex2]
    dsimp only [f₂]
    rw [Fintype.sum_prod_type]
    have h_fact : (∑ a : Fin n₁, ∑ b : Fin n₂,
        (P₁ a (finProdFinEquiv.symm i).1 * P₂ b (finProdFinEquiv.symm i).2 * (d₁ a * d₂ b)) *
        (P₁ a (finProdFinEquiv.symm j).1 * P₂ b (finProdFinEquiv.symm j).2)) =
        (∑ a : Fin n₁, P₁ a (finProdFinEquiv.symm i).1 * d₁ a * P₁ a (finProdFinEquiv.symm j).1) *
        (∑ b : Fin n₂, P₂ b (finProdFinEquiv.symm i).2 * d₂ b * P₂ b (finProdFinEquiv.symm j).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h_fact]
    have hQ₁_entry : (∑ a : Fin n₁,
        P₁ a (finProdFinEquiv.symm i).1 * d₁ a * P₁ a (finProdFinEquiv.symm j).1) =
        Q₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 := by
      have h_eq := congrFun (congrFun hP₁_eq (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at h_eq
      rw [← h_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · dsimp only [d₁]; simp
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (mem_univ a) ha
    have hQ₂_entry : (∑ b : Fin n₂,
        P₂ b (finProdFinEquiv.symm i).2 * d₂ b * P₂ b (finProdFinEquiv.symm j).2) =
        Q₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
      have h_eq := congrFun (congrFun hP₂_eq (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at h_eq
      rw [← h_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · dsimp only [d₂]; simp
      · intro r _ hrb; simp [hrb]
      · intro hb; exact absurd (mem_univ b) hb
    rw [hQ₁_entry, hQ₂_entry]
  have h_sig_eq := sylvester_inertia (isSymm_diagonal d) hP_det
  have h_sig_congr : signature (isSymm_tensorMatrix hQ₁ hQ₂) = signature (isSymm_diagonal d) := by
    convert h_sig_eq using 2
    exact h_congr.symm
  rw [h_sig_congr, signature_diagonal]
  let g : Fin n₁ × Fin n₂ → ℤ := fun p => rsign (d₁ p.1 * d₂ p.2)
  have h_sum_eq : (∑ i : Fin (n₁ * n₂), rsign (d i)) = ∑ p : Fin n₁ × Fin n₂, g p :=
    Fintype.sum_equiv finProdFinEquiv.symm _ g fun _ => rfl
  rw [h_sum_eq, Fintype.sum_prod_type]
  simp_rw [g, rsign_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : signature hQ₁ = ∑ a : Fin n₁, rsign (d₁ a) := signature_eq_sum_rsign hQ₁
  have h2 : signature hQ₂ = ∑ b : Fin n₂, rsign (d₂ b) := signature_eq_sum_rsign hQ₂
  rw [h1, h2]

/-- **Cobordism invariance (vanishing on metabolic forms)**: if a nondegenerate real symmetric
bilinear form `Q` on `ℝ^{2k}` admits a `k`-dimensional totally isotropic subspace `L`, then
`σ(Q) = 0`. -/
theorem signature_metabolic_eq_zero {k : ℕ} {Q : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hQ : Q.IsSymm) (hDet : IsUnit Q.det)
    {L : Submodule ℝ (Fin (2 * k) → ℝ)}
    (hL_iso : ∀ u ∈ L, ∀ v ∈ L, u ⬝ᵥ (Q *ᵥ v) = 0)
    (hL_dim : Module.finrank ℝ L = k) :
    signature hQ = 0 := by
  let hH := isHermitian_of_isSymm hQ
  let b := hH.eigenvectorBasis
  have h_nz : ∀ j : Fin (2 * k), hH.eigenvalues j ≠ 0 := by
    intro j hj
    have hmul : Q *ᵥ (b j).ofLp = 0 := by
      rw [hH.mulVec_eigenvectorBasis, hj, zero_smul]
    have h_inj : Function.Injective (Q *ᵥ ·) := by
      intro x y h
      have hxy := congrArg (Q⁻¹ *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hDet] using hxy
    have hb_zero : (b j).ofLp = 0 := h_inj (by simpa using hmul)
    have hnorm := b.orthonormal.1 j
    have hb_e : b j = 0 := WithLp.ofLp_injective 2 hb_zero
    rw [hb_e, norm_zero] at hnorm
    linarith
  have h_sum_idx : posIndex hQ + negIndex hQ = 2 * k := by
    unfold posIndex negIndex
    have h_disj : Disjoint (univ.filter (fun j => 0 < hH.eigenvalues j))
        (univ.filter (fun j => hH.eigenvalues j < 0)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; linarith
    have h_union : univ.filter (fun j => 0 < hH.eigenvalues j) ∪
        univ.filter (fun j => hH.eigenvalues j < 0) = univ := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => lt_or_gt_of_ne (h_nz j).symm⟩
    rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.card_univ, Fintype.card_fin]
  obtain ⟨Wpos, hWpos_pd, hWpos_dim⟩ := exists_posDefOn_posIndex hQ
  have hpos_le : posIndex hQ ≤ k := by
    have h_disj : Wpos ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      by_contra hne
      have h1 := hWpos_pd x hx.1 hne
      have h2 := hL_iso x hx.2 x hx.2
      linarith
    have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq Wpos L
    rw [h_disj, finrank_bot, add_zero] at h_dim_sum
    have h_le_2k : Module.finrank ℝ Wpos + Module.finrank ℝ L ≤ 2 * k := by
      rw [← h_dim_sum]
      simpa [Module.finrank_pi] using Submodule.finrank_le (Wpos ⊔ L)
    omega
  obtain ⟨Wneg, hWneg_nd, hWneg_dim⟩ := exists_negDefOn_negIndex hQ
  have hneg_le : negIndex hQ ≤ k := by
    have h_disj : Wneg ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      by_contra hne
      have h1 := hWneg_nd x hx.1 hne
      have h2 := hL_iso x hx.2 x hx.2
      linarith
    have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq Wneg L
    rw [h_disj, finrank_bot, add_zero] at h_dim_sum
    have h_le_2k : Module.finrank ℝ Wneg + Module.finrank ℝ L ≤ 2 * k := by
      rw [← h_dim_sum]
      simpa [Module.finrank_pi] using Submodule.finrank_le (Wneg ⊔ L)
    omega
  have hpos_eq : posIndex hQ = k := by omega
  have hneg_eq : negIndex hQ = k := by omega
  rw [signature, hpos_eq, hneg_eq, sub_self]

end Signature

section LGenus

/-- Formal power series `sinh x / x = ∑_{n ≥ 0} x^{2n} / (2n + 1)! ∈ ℚ[[x]]`. -/
noncomputable def sinhDivXSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then (1 : ℚ) / (Nat.factorial (n + 1)) else 0

/-- Formal power series `cosh x = ∑_{n ≥ 0} x^{2n} / (2n)! ∈ ℚ[[x]]`. -/
noncomputable def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then (1 : ℚ) / (Nat.factorial n) else 0

lemma sinhDivXSeries_constantCoeff : PowerSeries.constantCoeff sinhDivXSeries = 1 := by
  simp [sinhDivXSeries]

lemma isUnit_sinhDivXSeries : IsUnit sinhDivXSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff, sinhDivXSeries_constantCoeff]
  exact isUnit_one

/-- **Hirzebruch's `L`-genus power series** `L(x) = x / tanh x ∈ ℚ[[x]]`, defined as
`cosh x * (sinh x / x)⁻¹`. -/
noncomputable def LSeries : PowerSeries ℚ :=
  coshSeries * (isUnit_sinhDivXSeries.unit⁻¹ : (PowerSeries ℚ)ˣ)

lemma LSeries_mul_sinhDivX : LSeries * sinhDivXSeries = coshSeries := by
  rw [LSeries, mul_assoc]
  have h : ((isUnit_sinhDivXSeries.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * sinhDivXSeries = 1 := by
    have := isUnit_sinhDivXSeries.unit.inv_mul
    simp [IsUnit.unit_spec] at this ⊢
  rw [h, mul_one]

private lemma coeff_sinhDivX (n : ℕ) :
    PowerSeries.coeff n sinhDivXSeries = if Even n then (1 : ℚ) / (Nat.factorial (n + 1)) else 0 :=
  PowerSeries.coeff_mk n _

private lemma coeff_cosh (n : ℕ) :
    PowerSeries.coeff n coshSeries = if Even n then (1 : ℚ) / (Nat.factorial n) else 0 :=
  PowerSeries.coeff_mk n _

theorem LSeries_coeff_0 : PowerSeries.coeff 0 LSeries = 1 := by
  have h := congrArg (PowerSeries.coeff 0) LSeries_mul_sinhDivX
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [coeff_sinhDivX, coeff_cosh] at h
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h

theorem LSeries_coeff_1 : PowerSeries.coeff 1 LSeries = 0 := by
  have h := congrArg (PowerSeries.coeff 1) LSeries_mul_sinhDivX
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivX, coeff_cosh] at h
  exact h

theorem LSeries_coeff_2 : PowerSeries.coeff 2 LSeries = 1 / 3 := by
  have h := congrArg (PowerSeries.coeff 2) LSeries_mul_sinhDivX
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivX, coeff_cosh, LSeries_coeff_0] at h
  linarith

theorem LSeries_coeff_3 : PowerSeries.coeff 3 LSeries = 0 := by
  have h := congrArg (PowerSeries.coeff 3) LSeries_mul_sinhDivX
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivX, coeff_cosh, LSeries_coeff_1, Nat.even_iff] at h
  exact h

theorem LSeries_coeff_4 : PowerSeries.coeff 4 LSeries = -1 / 45 := by
  have h := congrArg (PowerSeries.coeff 4) LSeries_mul_sinhDivX
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, coeff_sinhDivX, coeff_cosh, LSeries_coeff_0,
    LSeries_coeff_2, Nat.even_iff] at h
  norm_num [Nat.factorial] at h
  linarith

/-- First Hirzebruch `L`-polynomial: `L₁(p₁) = p₁ / 3`. -/
def L1 (p₁ : ℚ) : ℚ := p₁ / 3

/-- Second Hirzebruch `L`-polynomial: `L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`. -/
def L2 (p₁ p₂ : ℚ) : ℚ := (7 * p₂ - p₁ ^ 2) / 45

/-- Multiplicative splitting identity for two Pontryagin roots `u₁ = x₁², u₂ = x₂²` (`p₁ = u₁ + u₂`,
`p₂ = u₁ u₂`): the degree-2 homogeneous part of `(1 + u₁/3 - u₁²/45)(1 + u₂/3 - u₂²/45)` equals
`L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`. -/
theorem L_multiplicative_two (u₁ u₂ : ℚ) :
    (u₁ / 3) * (u₂ / 3) - u₁ ^ 2 / 45 - u₂ ^ 2 / 45 = L2 (u₁ + u₂) (u₁ * u₂) := by
  unfold L2
  ring

/-- `L₁(p₁(ℂP²)) = L₁(3) = 1`, matching `σ(ℂP²) = 1`. -/
theorem L1_CP2 : L1 3 = 1 := by
  norm_num [L1]

/-- `L₂(p₁(ℂP⁴), p₂(ℂP⁴)) = L₂(5, 10) = 1`, matching `σ(ℂP⁴) = 1`. -/
theorem L2_CP4 : L2 5 10 = 1 := by
  norm_num [L2]

lemma isSymm_one_fin1 : (!![(1 : ℝ)]).IsSymm := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Signature of `ℂP²` (and `ℂP⁴`), whose intersection form on `H^{2k}(ℂP^{2k}; ℝ) ≅ ℝ`
is the `1 × 1` matrix `!![1]`: `σ(!![1]) = 1`. -/
theorem signature_CP2 : signature isSymm_one_fin1 = 1 := by
  have h_eq : (!![(1 : ℝ)]) = Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp
  have h := signature_diagonal (fun _ : Fin 1 => (1 : ℝ))
  have h' : signature isSymm_one_fin1 =
      signature (isSymm_diagonal (fun _ : Fin 1 => (1 : ℝ))) := by
    congr 1
  rw [h', h]
  simp [rsign]

/-- Signature of `ℂP² × ℂP²`: `σ(ℂP² × ℂP²) = σ(ℂP²) * σ(ℂP²) = 1`, matching
`L₂(ℂP² × ℂP²) = (7 · 9 - 18) / 45 = 1` (where `p₁² = (3 a + 3 b)² = 18 a b` and
`p₂ = 9 a b` in `H^*(ℂP² × ℂP²)` since `a² = b² = 0`). -/
theorem signature_CP2_prod_CP2 :
    signature (isSymm_tensorMatrix isSymm_one_fin1 isSymm_one_fin1) = 1 := by
  rw [signature_kronecker isSymm_one_fin1 isSymm_one_fin1, signature_CP2, mul_one]

theorem L2_CP2_prod_CP2 : (7 * (9 : ℚ) - 18) / 45 = 1 := by
  norm_num

end LGenus

end HirzebruchSignature

end
