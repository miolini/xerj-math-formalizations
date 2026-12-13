module

public import Mathlib

/-!
# Cochran's Theorem

This file formalizes Cochran's theorem (`Q599876`) in linear algebra and statistics:
1. Algebraic Cochran's theorem: for square matrices `A i` over `ℝ` with `∑ i, A i = 1`,
   idempotency (`∀ i, A i * A i = A i`), pairwise orthogonality (`∀ i j, i ≠ j → A i * A j = 0`),
   and the rank sum condition (`∑ i, (A i).rank = Fintype.card m`) are pairwise equivalent.
2. Orthogonal subspace decomposition and simultaneous orthonormal diagonalization for symmetric
   matrices (`A iᵀ = A i`) satisfying Cochran's conditions.
3. Distributional Cochran's theorem: for a standard Gaussian vector `X ~ N(0, I_m)`, the
   quadratic forms `Q_i(X) = X ⬝ᵥ (A i *ᵥ X)` are mutually independent and each `Q_i(X)`
   has the chi-squared distribution with `(A i).rank` degrees of freedom.
-/

public section

namespace Cochran

open Matrix BigOperators MeasureTheory ProbabilityTheory

section Algebraic

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- The quadratic form `xᵀ A x` associated to a real square matrix `A`. -/
def quadForm (A : Matrix m m ℝ) (x : m → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

/-- For an idempotent real matrix `A`, its rank equals its trace. -/
theorem rank_eq_trace_of_idempotent [DecidableEq m] {A : Matrix m m ℝ} (hA : A * A = A) :
    (A.rank : ℝ) = A.trace := by
  have hIdem : IsIdempotentElem A.mulVecLin := by
    rw [IsIdempotentElem]
    refine LinearMap.ext fun x => funext fun k => ?_
    have := congrFun (congrArg (fun M => M *ᵥ x) hA) k
    simpa [mul_apply_eq_comp, Matrix.mulVec_mulVec] using this
  have hProj : LinearMap.IsProj A.mulVecLin.range A.mulVecLin :=
    LinearMap.isProj_range_iff_isIdempotentElem _ |>.mpr hIdem
  have hTr := hProj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ m) A.mulVecLin,
    LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin] at hTr
  rw [hTr, Matrix.finrank_range_mulVecLin]

/-- If `∑ i, A i = 1` and each `A i` is idempotent, then `∑ i, (A i).rank = Fintype.card m`. -/
theorem sum_rank_eq_card_of_idempotent [DecidableEq m] {A : ι → Matrix m m ℝ}
    (hsum : ∑ i, A i = 1) (hidem : ∀ i, A i * A i = A i) :
    ∑ i, (A i).rank = Fintype.card m := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  simp_rw [rank_eq_trace_of_idempotent (hidem _), ← Matrix.trace_sum, hsum, Matrix.trace_one]

/-- If `∑ i, A i = 1` and the `A i` are pairwise orthogonal (`A i * A j = 0` for `i ≠ j`),
then each `A i` is idempotent. -/
theorem idempotent_of_pairwise_orthogonal [DecidableEq m] {A : ι → Matrix m m ℝ}
    (hsum : ∑ i, A i = 1) (horth : ∀ i j, i ≠ j → A i * A j = 0) :
    ∀ i, A i * A i = A i := by
  intro i
  calc
    A i * A i = ∑ j, A i * A j := by
      symm
      refine Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm) (fun hi => ?_)
      exact absurd (Finset.mem_univ i) hi
    _ = A i * ∑ j, A j := by rw [Finset.mul_sum]
    _ = A i * 1 := by rw [hsum]
    _ = A i := Matrix.mul_one _

/-- If `∑ i, A i = 1` and `∑ i, (A i).rank = Fintype.card m`, then the `A i` are
idempotent and pairwise orthogonal. -/
theorem idempotent_and_orthogonal_of_sum_rank_eq_card [DecidableEq ι] [DecidableEq m]
    {A : ι → Matrix m m ℝ}
    (hsum : ∑ i, A i = 1) (hrank : ∑ i, (A i).rank = Fintype.card m) :
    (∀ i, A i * A i = A i) ∧ (∀ i j, i ≠ j → A i * A j = 0) := by
  let W : ι → Submodule ℝ (m → ℝ) := fun i => (A i).mulVecLin.range
  let f : DirectSum ι (fun i => W i) →ₗ[ℝ] (m → ℝ) := DirectSum.coeLinearMap W
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨∑ i, DirectSum.of (fun i => W i) i ⟨(A i).mulVecLin v, ⟨v, rfl⟩⟩, ?_⟩
    simp only [f, map_sum, DirectSum.coeLinearMap_of]
    calc
      ∑ i, (A i).mulVecLin v = (∑ i, A i).mulVecLin v := by
        symm
        ext k
        simp
      _ = (1 : Matrix m m ℝ).mulVecLin v := by rw [hsum]
      _ = v := by simp
  have hdim : Module.finrank ℝ (DirectSum ι (fun i => W i)) = Module.finrank ℝ (m → ℝ) := by
    rw [Module.finrank_directSum]
    simp_rw [W, Matrix.finrank_range_mulVecLin]
    rw [hrank, Module.finrank_fintype_fun_eq_card]
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := DirectSum ι (fun i => W i)) (V₂ := m → ℝ) hdim (f := f)).mpr hsurj
  have hdecomp : ∀ (u : ι → (m → ℝ)), (∀ i, u i ∈ W i) → ∑ i, u i = 0 → ∀ i, u i = 0 := by
    intro u hu h0 i
    let x : DirectSum ι (fun j => W j) := ∑ j, DirectSum.of (fun j => W j) j ⟨u j, hu j⟩
    have hfx : f x = 0 := by
      simp only [f, x, map_sum, DirectSum.coeLinearMap_of, h0]
    have hx0 : x = 0 := hinj (hfx.trans (map_zero f).symm)
    have hxi := DFunLike.congr_fun hx0 i
    rw [DirectSum.sum_apply, Finset.sum_eq_single i] at hxi
    · simp only [DirectSum.of_eq_same] at hxi
      exact congrArg Subtype.val hxi
    · intro j _ hji
      exact DirectSum.of_eq_of_ne _ _ _ hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hmain : ∀ j v i, (A i).mulVecLin ((A j).mulVecLin v) =
      if i = j then (A j).mulVecLin v else 0 := by
    intro j v
    let w : m → ℝ := (A j).mulVecLin v
    have hw : w ∈ W j := ⟨v, rfl⟩
    let u : ι → (m → ℝ) := fun i => (A i).mulVecLin w + if i = j then -w else 0
    have hu : ∀ i, u i ∈ W i := by
      intro i
      dsimp only [u]
      split_ifs with hij
      · subst hij
        simpa [sub_eq_add_neg] using Submodule.sub_mem (W i) ⟨w, rfl⟩ hw
      · exact ⟨w, by simp⟩
    have hu0 : ∑ i, u i = 0 := by
      have hsum_Aw : ∑ i, (A i).mulVecLin w = w := by
        calc
          ∑ i, (A i).mulVecLin w = (∑ i, A i).mulVecLin w := by
            symm
            ext k
            simp
          _ = w := by rw [hsum]; simp
      calc
        ∑ i, u i = (∑ i, (A i).mulVecLin w) + ∑ i, (if i = j then -w else 0) :=
          Finset.sum_add_distrib
        _ = w + (-w) := by rw [hsum_Aw]; simp
        _ = 0 := add_neg_cancel w
    intro i
    have hui := hdecomp u hu hu0 i
    by_cases hij : i = j
    · subst hij
      simp only [u, ↓reduceIte] at hui
      simpa [w] using add_neg_eq_zero.mp hui
    · simp only [u, hij, ↓reduceIte, add_zero] at hui
      simpa [hij, w] using hui
  constructor
  · intro j
    ext a b
    have h := congrFun (hmain j (Pi.single b 1) j) a
    simp only [Matrix.mulVecLin_apply, ↓reduceIte] at h
    rw [Matrix.mulVec_mulVec] at h
    simpa using h
  · intro i j hij
    ext a b
    have h := congrFun (hmain j (Pi.single b 1) i) a
    simp only [Matrix.mulVecLin_apply, hij, ↓reduceIte] at h
    rw [Matrix.mulVec_mulVec] at h
    simpa using h

/-- **Algebraic Cochran's Theorem**: For real square matrices `A i` summing to `1`,
idempotency, pairwise orthogonality, and `∑ i, (A i).rank = Fintype.card m` are equivalent. -/
theorem cochran_tfae [DecidableEq ι] [DecidableEq m] {A : ι → Matrix m m ℝ} (hsum : ∑ i, A i = 1) :
    List.TFAE
      [ ∀ i, A i * A i = A i
      , ∀ i j, i ≠ j → A i * A j = 0
      , ∑ i, (A i).rank = Fintype.card m ] := by
  tfae_have 1 → 3 := sum_rank_eq_card_of_idempotent hsum
  tfae_have 3 → 2 := fun h => (idempotent_and_orthogonal_of_sum_rank_eq_card hsum h).2
  tfae_have 2 → 1 := idempotent_of_pairwise_orthogonal hsum
  tfae_finish

end Algebraic

section OrthogonalDecomposition

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- If `A i` is symmetric and `A i * A j = 0`, then the ranges of `A i` and `A j` are
orthogonal with respect to `dotProduct`. -/
theorem range_orthogonal_of_mul_eq_zero {A B : Matrix m m ℝ}
    (hAsym : Aᵀ = A) (hAB : A * B = 0) (x y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = 0 := by
  calc
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = (x ᵥ* Aᵀ) ⬝ᵥ (B *ᵥ y) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (B *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = x ⬝ᵥ ((A * B) *ᵥ y) := by rw [hAsym, Matrix.mulVec_mulVec]
    _ = 0 := by simp [hAB]

/-- **Pythagorean Quadratic Form Decomposition**: Under Cochran's conditions for symmetric
matrices, `x ⬝ᵥ x = ∑ i, quadForm (A i) x` and each `quadForm (A i) x = ‖A i *ᵥ x‖² ≥ 0`. -/
theorem pythagorean_quadForm [DecidableEq ι] [DecidableEq m] {A : ι → Matrix m m ℝ}
    (hsum : ∑ i, A i = 1) (hsym : ∀ i, (A i)ᵀ = A i)
    (hrank : ∑ i, (A i).rank = Fintype.card m) (x : m → ℝ) :
    (x ⬝ᵥ x = ∑ i, quadForm (A i) x) ∧
    (∀ i, quadForm (A i) x = (A i *ᵥ x) ⬝ᵥ (A i *ᵥ x)) ∧
    (∀ i, 0 ≤ quadForm (A i) x) := by
  have hidem := (idempotent_and_orthogonal_of_sum_rank_eq_card hsum hrank).1
  refine ⟨?_, ?_, ?_⟩
  · calc
      x ⬝ᵥ x = x ⬝ᵥ ((1 : Matrix m m ℝ) *ᵥ x) := by simp
      _ = x ⬝ᵥ ((∑ i, A i) *ᵥ x) := by rw [hsum]
      _ = x ⬝ᵥ (∑ i, A i *ᵥ x) := by simp [Matrix.sum_mulVec]
      _ = ∑ i, x ⬝ᵥ (A i *ᵥ x) := dotProduct_sum _ _ _
  · intro i
    calc
      quadForm (A i) x = x ⬝ᵥ ((A i * A i) *ᵥ x) := by rw [quadForm, hidem i]
      _ = x ⬝ᵥ ((A i)ᵀ *ᵥ (A i *ᵥ x)) := by rw [hsym i, Matrix.mulVec_mulVec]
      _ = (x ᵥ* (A i)ᵀ) ⬝ᵥ (A i *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = (A i *ᵥ x) ⬝ᵥ (A i *ᵥ x) := by rw [Matrix.vecMul_transpose]
  · intro i
    calc
      0 ≤ (A i *ᵥ x) ⬝ᵥ (A i *ᵥ x) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      _ = quadForm (A i) x := by
        calc
          (A i *ᵥ x) ⬝ᵥ (A i *ᵥ x) = (x ᵥ* (A i)ᵀ) ⬝ᵥ (A i *ᵥ x) := by
            rw [Matrix.vecMul_transpose]
          _ = x ⬝ᵥ ((A i)ᵀ *ᵥ (A i *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = x ⬝ᵥ ((A i * A i) *ᵥ x) := by rw [hsym i, Matrix.mulVec_mulVec]
          _ = quadForm (A i) x := by rw [quadForm, hidem i]

lemma inner_euclideanSpace_eq_dotProduct (u v : EuclideanSpace ℝ m) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Simultaneous Orthonormal Diagonalization**: Under Cochran's conditions for symmetric
matrices `A i`, there exists an orthonormal basis `b` of `EuclideanSpace ℝ m` indexed by
`Σ i, Fin (A i).rank` such that each quadratic form `quadForm (A i) v.ofLp` is the sum of
squares of the `i`-th block of coordinates `∑ j, (inner ℝ (b ⟨i, j⟩) v) ^ 2`. -/
theorem exists_simultaneous_orthonormal_basis [DecidableEq ι] [DecidableEq m]
    {A : ι → Matrix m m ℝ}
    (hsum : ∑ i, A i = 1) (hsym : ∀ i, (A i)ᵀ = A i)
    (hrank : ∑ i, (A i).rank = Fintype.card m) :
    ∃ b : OrthonormalBasis (Σ i, Fin (A i).rank) ℝ (EuclideanSpace ℝ m),
      ∀ i (v : EuclideanSpace ℝ m),
        quadForm (A i) v.ofLp = ∑ j : Fin (A i).rank, (inner ℝ (b ⟨i, j⟩) v) ^ 2 := by
  obtain ⟨hidem, horth⟩ := idempotent_and_orthogonal_of_sum_rank_eq_card hsum hrank
  let T : ι → EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m := fun i =>
    { toFun := fun v => WithLp.toLp 2 (A i *ᵥ v.ofLp)
      map_add' := fun u v => by ext k; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext k; simp [Matrix.mulVec_smul] }
  let W : ι → Submodule ℝ (EuclideanSpace ℝ m) := fun i => LinearMap.range (T i)
  have hdim_i : ∀ i, Module.finrank ℝ (W i) = (A i).rank := by
    intro i
    let e : (m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
    have hW : W i = (A i).mulVecLin.range.map e.toLinearMap := by
      ext v
      simp only [W, LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap, e]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨A i *ᵥ u.ofLp, ⟨u.ofLp, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
        exact ⟨WithLp.toLp 2 u, rfl⟩
    rw [hW, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  let b_i : ∀ i, OrthonormalBasis (Fin (A i).rank) ℝ (W i) := fun i =>
    (stdOrthonormalBasis ℝ (W i)).reindex (finCongr (hdim_i i))
  let u : (Σ i, Fin (A i).rank) → EuclideanSpace ℝ m := fun p => (b_i p.1 p.2 : EuclideanSpace ℝ m)
  have hT_idem : ∀ i (w : EuclideanSpace ℝ m), w ∈ W i → T i w = w := by
    intro i w ⟨v, hv⟩
    rw [← hv]
    ext k
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have := congrFun (congrArg (fun M => M *ᵥ v.ofLp) (hidem i)) k
    simpa [Matrix.mulVec_mulVec] using this
  have hT_orth : ∀ i j, i ≠ j → ∀ (w : EuclideanSpace ℝ m), w ∈ W j → T i w = 0 := by
    intro i j hij w ⟨v, hv⟩
    rw [← hv]
    ext k
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply]
    have := congrFun (congrArg (fun M => M *ᵥ v.ofLp) (horth i j hij)) k
    simpa [Matrix.mulVec_mulVec] using this
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hinner : inner ℝ (u ⟨i₁, j₁⟩) (u ⟨i₁, j₂⟩) = inner ℝ (b_i i₁ j₁) (b_i i₁ j₂) := rfl
      rw [hinner, orthonormal_iff_ite.mp (b_i i₁).orthonormal]
      simp [Sigma.ext_iff]
    · have hu1 : u ⟨i₁, j₁⟩ ∈ W i₁ := (b_i i₁ j₁).2
      have hu2 : u ⟨i₂, j₂⟩ ∈ W i₂ := (b_i i₂ j₂).2
      rcases hu1 with ⟨v₁, hv₁⟩
      rcases hu2 with ⟨v₂, hv₂⟩
      rw [inner_euclideanSpace_eq_dotProduct, ← hv₁, ← hv₂]
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      rw [range_orthogonal_of_mul_eq_zero (hsym i₁) (horth i₁ i₂ hi)]
      simp [hi]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    intro v _
    have hv_sum : v = ∑ i, T i v := by
      ext k
      calc
        v.ofLp k = ((1 : Matrix m m ℝ) *ᵥ v.ofLp) k := by simp
        _ = ((∑ i, A i) *ᵥ v.ofLp) k := by rw [hsum]
        _ = ∑ i, (A i *ᵥ v.ofLp) k := by simp [Matrix.sum_mulVec]
        _ = (∑ i, T i v).ofLp k := by
          symm
          simp [T, WithLp.ofLp_sum]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    let w : W i := ⟨T i v, ⟨v, rfl⟩⟩
    have hw : w = ∑ j : Fin (A i).rank, inner ℝ (b_i i j) w • b_i i j :=
      ((b_i i).sum_repr' w).symm
    have hw_coe : T i v = ∑ j : Fin (A i).rank, inner ℝ (b_i i j) w • u ⟨i, j⟩ := by
      have := congrArg Subtype.val hw
      simpa [w, u] using this
    rw [hw_coe]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨i, j⟩, rfl⟩
  let b : OrthonormalBasis (Σ i, Fin (A i).rank) ℝ (EuclideanSpace ℝ m) :=
    OrthonormalBasis.mk hon hsp
  refine ⟨b, fun i v => ?_⟩
  have hb_coe : ∀ p, b p = u p := fun p => by
    exact congrFun (OrthonormalBasis.coe_mk hon hsp) p
  have hv_repr : v = ∑ p, inner ℝ (b p) v • b p := (b.sum_repr' v).symm
  have hTv : T i v = ∑ j : Fin (A i).rank, inner ℝ (b ⟨i, j⟩) v • b ⟨i, j⟩ := by
    calc
      T i v = T i (∑ p, inner ℝ (b p) v • b p) := by conv_lhs => rw [hv_repr]
      _ = ∑ p, inner ℝ (b p) v • T i (b p) := by simp [map_sum, map_smul]
      _ = ∑ i' : ι, ∑ j : Fin (A i').rank, inner ℝ (b ⟨i', j⟩) v • T i (b ⟨i', j⟩) :=
        Fintype.sum_sigma _
      _ = ∑ j : Fin (A i).rank, inner ℝ (b ⟨i, j⟩) v • T i (b ⟨i, j⟩) := by
        refine Finset.sum_eq_single i (fun i' _ hi' => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
        refine Finset.sum_eq_zero fun j _ => ?_
        have hmem : b ⟨i', j⟩ ∈ W i' := by rw [hb_coe]; exact (b_i i' j).2
        rw [hT_orth i i' hi'.symm _ hmem, smul_zero]
      _ = ∑ j : Fin (A i).rank, inner ℝ (b ⟨i, j⟩) v • b ⟨i, j⟩ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmem : b ⟨i, j⟩ ∈ W i := by rw [hb_coe]; exact (b_i i j).2
        rw [hT_idem i _ hmem]
  calc
    quadForm (A i) v.ofLp = inner ℝ v (T i v) := by
      rw [inner_euclideanSpace_eq_dotProduct]
      rfl
    _ = inner ℝ v (∑ j : Fin (A i).rank, inner ℝ (b ⟨i, j⟩) v • b ⟨i, j⟩) := by rw [hTv]
    _ = ∑ j : Fin (A i).rank, inner ℝ (b ⟨i, j⟩) v * inner ℝ v (b ⟨i, j⟩) := by
      simp [inner_sum, inner_smul_right]
    _ = ∑ j : Fin (A i).rank, (inner ℝ (b ⟨i, j⟩) v) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm v (b ⟨i, j⟩), sq]

end OrthogonalDecomposition

section GaussianDistribution

variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]

/-- The chi-squared distribution with `r` degrees of freedom, defined as the law of the sum of
squares of `r` independent standard normal `N(0, 1)` random variables. -/
noncomputable def chiSqMeasure (r : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map (fun u => ∑ j, (u j) ^ 2)

/-- **Distributional Cochran's Theorem**: For symmetric matrices `A i` satisfying Cochran's
conditions (`∑ i, A i = 1` and `∑ i, (A i).rank = Fintype.card m`), under the standard Gaussian
measure `stdGaussian (EuclideanSpace ℝ m)`, the quadratic forms `fun v => quadForm (A i) v.ofLp`
are mutually independent (`iIndepFun`), and each has distribution `chiSqMeasure (A i).rank`. -/
theorem cochran_gaussian_indep_and_chiSq {A : ι → Matrix m m ℝ}
    (hsum : ∑ i, A i = 1) (hsym : ∀ i, (A i)ᵀ = A i)
    (hrank : ∑ i, (A i).rank = Fintype.card m) :
    iIndepFun (fun i (v : EuclideanSpace ℝ m) => quadForm (A i) v.ofLp)
      (stdGaussian (EuclideanSpace ℝ m)) ∧
    ∀ i, (stdGaussian (EuclideanSpace ℝ m)).map (fun v => quadForm (A i) v.ofLp) =
      chiSqMeasure (A i).rank := by
  obtain ⟨b, hb⟩ := exists_simultaneous_orthonormal_basis hsum hsym hrank
  let Q : ι → EuclideanSpace ℝ m → ℝ := fun i v => quadForm (A i) v.ofLp
  let ν : ∀ i : ι, Measure (Fin (A i).rank → ℝ) :=
    fun i => Measure.pi (fun _ : Fin (A i).rank => gaussianReal 0 1)
  let φ : (∀ i, Fin (A i).rank → ℝ) → (Σ i, Fin (A i).rank) → ℝ := fun y p => y p.1 p.2
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_map : (Measure.pi ν).map φ = Measure.pi (fun _ : Σ i, Fin (A i).rank => gaussianReal 0 1) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hφ_meas (.univ_pi hs)]
    have hpre : φ ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i, j⟩)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, φ]
      exact ⟨fun h i j => h ⟨i, j⟩, fun h p => h p.1 p.2⟩
    rw [hpre, Measure.pi_pi]
    have hprod : ∀ i, ν i (Set.univ.pi (fun j => s ⟨i, j⟩)) = ∏ j, gaussianReal 0 1 (s ⟨i, j⟩) := by
      intro i
      rw [show ν i = Measure.pi (fun _ : Fin (A i).rank => gaussianReal 0 1) from rfl, Measure.pi_pi]
    calc
      ∏ i, ν i (Set.univ.pi fun j => s ⟨i, j⟩) = ∏ i, ∏ j, gaussianReal 0 1 (s ⟨i, j⟩) :=
        Finset.prod_congr rfl fun i _ => hprod i
      _ = ∏ p, gaussianReal 0 1 (s p) := (Fintype.prod_sigma (f := fun p => gaussianReal 0 1 (s p))).symm
  let ψ : (∀ i, Fin (A i).rank → ℝ) → EuclideanSpace ℝ m :=
    fun y => ∑ p, φ y p • b p
  have hψ_meas : Measurable ψ :=
    Finset.measurable_sum _ fun p _ =>
      ((measurable_pi_apply p).comp hφ_meas).smul_const (b p)
  have hψ_map : (Measure.pi ν).map ψ = stdGaussian (EuclideanSpace ℝ m) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, ← hφ_map, Measure.map_map _ hφ_meas]
    · rfl
    · exact Finset.measurable_sum _ fun p _ => (measurable_pi_apply p).smul_const (b p)
  have hQ_comp : ∀ i y, Q i (ψ y) = ∑ j : Fin (A i).rank, (y i j) ^ 2 := by
    intro i y
    simp only [Q, hb i (ψ y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : inner ℝ (b ⟨i, j⟩) (ψ y) = y i j := by
      simp only [ψ, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single ⟨i, j⟩]
      · simp [φ]
      · intro p _ hp
        rw [orthonormal_iff_ite.mp b.orthonormal]
        simp [hp.symm]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨i, j⟩ : Σ i, Fin (A i).rank)) hmem
    rw [hinner]
  have hQ_meas : ∀ i, Measurable (Q i) := by
    intro i
    change Measurable (fun v : EuclideanSpace ℝ m => quadForm (A i) v.ofLp)
    have : (fun v : EuclideanSpace ℝ m => quadForm (A i) v.ofLp) =
        fun v => ∑ j : Fin (A i).rank, (inner ℝ (b ⟨i, j⟩) v) ^ 2 := by
      ext v; exact hb i v
    rw [this]
    fun_prop
  let g : ∀ i, (Fin (A i).rank → ℝ) → ℝ := fun i u => ∑ j, (u j) ^ 2
  have hg_meas : ∀ i, Measurable (g i) := fun i => by fun_prop
  have hindep_y : iIndepFun (fun i y => Q i (ψ y)) (Measure.pi ν) := by
    have h1 : iIndepFun (fun i (y : ∀ i, Fin (A i).rank → ℝ) => y i) (Measure.pi ν) :=
      iIndepFun_pi fun i => measurable_id.aemeasurable
    have h2 := h1.comp g hg_meas
    convert h2 using 2 with i
    ext y
    exact hQ_comp i y
  constructor
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    rw [← hψ_map, Measure.map_apply hψ_meas (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun hi => (hQ_meas i) (hs i hi))]
    have hpre : ψ ⁻¹' (⋂ i ∈ S, Q i ⁻¹' s i) = ⋂ i ∈ S, (fun y => Q i (ψ y)) ⁻¹' s i := by
      ext y; simp
    rw [hpre, hindep_y.measure_inter_preimage_eq_mul S hs]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Measure.map_apply hψ_meas ((hQ_meas i) (hs i hi))]
    rfl
  · intro i
    rw [← hψ_map, Measure.map_map (hQ_meas i) hψ_meas]
    have hcomp_eq : Q i ∘ ψ = g i ∘ (fun y : ∀ k, Fin (A k).rank → ℝ => y i) := by
      ext y; exact hQ_comp i y
    rw [hcomp_eq, ← Measure.map_map (hg_meas i) (measurable_pi_apply i),
      (measurePreserving_eval ν i).map_eq]
    rfl

end GaussianDistribution

end Cochran
