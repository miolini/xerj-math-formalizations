module

public import Mathlib

@[expose] public section

/-!
# Linear Gromov non-squeezing theorem

This file formalizes Gromov's linear and affine symplectic non-squeezing theorems (`Q3527214`)
on `V n = EuclideanSpace ℝ (Fin n ⊕ Fin n)` equipped with the standard symplectic form:

* `LinearNonSqueezing.sympForm`: standard symplectic form `ω(u, v) = ∑ i, (u_{q_i} v_{p_i} - u_{p_i} v_{q_i})`.
* `LinearNonSqueezing.sympJ`: standard compatible complex structure `J` with `J² = -I` and `ω(u, v) = ⟪u, J v⟫`.
* `LinearNonSqueezing.IsSymplectic.adjoint`: if `A : V n ≃ₗ[ℝ] V n` preserves `ω`, then its
  Hilbert-space adjoint `A†` also preserves `ω`.
* `LinearNonSqueezing.linear_non_squeezing`: if a symplectic linear isomorphism `A` maps
  `Metric.closedBall (0 : V n) r` into the symplectic cylinder `sympCylinder n hn R`
  (`{z | q₀(z)² + p₀(z)² ≤ R²}`), then `r ≤ R`.
* `LinearNonSqueezing.affine_non_squeezing`: affine version for `A (Metric.closedBall c r) + b ⊆ sympCylinder n hn R`.
* `LinearNonSqueezing.symplectic_area_non_squeezing`: area / capacity bound `Real.pi * r ^ 2 ≤ Real.pi * R ^ 2`.
-/

namespace LinearNonSqueezing

open scoped RealInnerProductSpace

/-- The standard symplectic vector space `ℝ^{2n} = EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
abbrev SympSpace (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The standard symplectic form `ω(u, v) = ∑ i, (u_{q_i} v_{p_i} - u_{p_i} v_{q_i})` on `SympSpace n`. -/
def sympForm (n : ℕ) (u v : SympSpace n) : ℝ :=
  ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

/-- The standard compatible complex structure `J` on `SympSpace n`:
`(J v)_{q_i} = -v_{p_i}` and `(J v)_{p_i} = v_{q_i}`. -/
def sympJ (n : ℕ) : SympSpace n →ₗ[ℝ] SympSpace n where
  toFun v := (WithLp.equiv 2 (Fin n ⊕ Fin n → ℝ)).symm
    (Sum.elim (fun i => v (Sum.inr i)) (fun i => -v (Sum.inl i)))
  map_add' u v := by
    ext x
    rcases x with i | i <;> simp [add_comm]
  map_smul' c v := by
    ext x
    rcases x with i | i <;> simp

@[simp]
lemma sympJ_inl (n : ℕ) (v : SympSpace n) (i : Fin n) :
    sympJ n v (Sum.inl i) = v (Sum.inr i) := rfl

@[simp]
lemma sympJ_inr (n : ℕ) (v : SympSpace n) (i : Fin n) :
    sympJ n v (Sum.inr i) = -v (Sum.inl i) := rfl

lemma sympJ_sympJ (n : ℕ) (v : SympSpace n) : sympJ n (sympJ n v) = -v := by
  ext x
  rcases x with i | i <;> simp

lemma sympForm_eq_inner_sympJ (n : ℕ) (u v : SympSpace n) :
    sympForm n u v = ⟪u, sympJ n v⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [sympForm, RCLike.inner_apply, conj_trivial, sympJ_inl, sympJ_inr,
    neg_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma inner_sympJ_skew (n : ℕ) (u v : SympSpace n) :
    ⟪sympJ n u, v⟫ = -⟪u, sympJ n v⟫ := by
  rw [real_inner_comm, ← sympForm_eq_inner_sympJ, ← sympForm_eq_inner_sympJ]
  simp only [sympForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma norm_sympJ (n : ℕ) (v : SympSpace n) : ‖sympJ n v‖ = ‖v‖ := by
  have h : ‖sympJ n v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sympJ_skew, sympJ_sympJ, inner_neg_right, neg_neg]
  nlinarith [norm_nonneg (sympJ n v), norm_nonneg v]

lemma sympForm_le_norm_mul_norm (n : ℕ) (u v : SympSpace n) :
    sympForm n u v ≤ ‖u‖ * ‖v‖ := by
  rw [sympForm_eq_inner_sympJ]
  calc ⟪u, sympJ n v⟫ ≤ ‖u‖ * ‖sympJ n v‖ := real_inner_le_norm u (sympJ n v)
    _ = ‖u‖ * ‖v‖ := by rw [norm_sympJ]

/-- A linear isomorphism `A : SympSpace n ≃ₗ[ℝ] SympSpace n` is symplectic if it preserves `sympForm`. -/
def IsSymplectic {n : ℕ} (A : SympSpace n ≃ₗ[ℝ] SympSpace n) : Prop :=
  ∀ u v : SympSpace n, sympForm n (A u) (A v) = sympForm n u v

/-- Every linear map on the finite-dimensional Hilbert space `SympSpace n` is continuous,
and hence has a Hilbert-space adjoint. -/
noncomputable def sympAdjoint {n : ℕ} (A : SympSpace n →ₗ[ℝ] SympSpace n) :
    SympSpace n →ₗ[ℝ] SympSpace n :=
  (ContinuousLinearMap.adjoint (A.toContinuousLinearMap)).toLinearMap

lemma inner_sympAdjoint_left {n : ℕ} (A : SympSpace n →ₗ[ℝ] SympSpace n) (u v : SympSpace n) :
    ⟪sympAdjoint A u, v⟫ = ⟪u, A v⟫ := by
  simpa [sympAdjoint] using ContinuousLinearMap.adjoint_inner_left A.toContinuousLinearMap v u

lemma inner_sympAdjoint_right {n : ℕ} (A : SympSpace n →ₗ[ℝ] SympSpace n) (u v : SympSpace n) :
    ⟪u, sympAdjoint A v⟫ = ⟪A u, v⟫ := by
  simpa [sympAdjoint] using ContinuousLinearMap.adjoint_inner_right A.toContinuousLinearMap u v

/-- If `A` is symplectic (`A† ∘ J ∘ A = J`), then its adjoint `A†` also preserves `sympForm`
(`A ∘ J ∘ A† = J`). -/
theorem IsSymplectic.adjoint {n : ℕ} {A : SympSpace n ≃ₗ[ℝ] SympSpace n}
    (hA : IsSymplectic A) :
    ∀ u v : SympSpace n, sympForm n (sympAdjoint A.toLinearMap u) (sympAdjoint A.toLinearMap v) =
      sympForm n u v := by
  have h_adj_J_A : ∀ w : SympSpace n, sympAdjoint A.toLinearMap (sympJ n (A w)) = sympJ n w := by
    intro w
    apply ext_inner_left ℝ
    intro z
    rw [inner_sympAdjoint_right]
    simp only [LinearEquiv.coe_toLinearMap]
    rw [← sympForm_eq_inner_sympJ, ← sympForm_eq_inner_sympJ, hA z w]
  have h_A_J_adj : ∀ v : SympSpace n, A (sympJ n (sympAdjoint A.toLinearMap v)) = sympJ n v := by
    intro v
    apply ext_inner_left ℝ
    intro z
    let w := A.symm (-(sympJ n z))
    have hw : A w = -(sympJ n z) := A.apply_symm_apply _
    have hJw : sympJ n (A w) = z := by
      rw [hw, map_neg, sympJ_sympJ, neg_neg]
    calc ⟪z, A (sympJ n (sympAdjoint A.toLinearMap v))⟫
        = ⟪sympJ n (A w), A (sympJ n (sympAdjoint A.toLinearMap v))⟫ := by rw [hJw]
      _ = -⟪A w, sympJ n (A (sympJ n (sympAdjoint A.toLinearMap v)))⟫ := by
          rw [inner_sympJ_skew]
      _ = -⟪w, sympAdjoint A.toLinearMap (sympJ n (A (sympJ n (sympAdjoint A.toLinearMap v))))⟫ := by
          rw [← LinearEquiv.coe_toLinearMap A, ← inner_sympAdjoint_right]
      _ = -⟪w, sympJ n (sympJ n (sympAdjoint A.toLinearMap v))⟫ := by
          rw [h_adj_J_A]
      _ = ⟪w, sympAdjoint A.toLinearMap v⟫ := by
          rw [sympJ_sympJ, inner_neg_right, neg_neg]
      _ = ⟪A w, v⟫ := by
          rw [← LinearEquiv.coe_toLinearMap A, inner_sympAdjoint_right]
      _ = ⟪-(sympJ n z), v⟫ := by rw [hw]
      _ = ⟪z, sympJ n v⟫ := by
          rw [inner_neg_left, inner_sympJ_skew, neg_neg]
  intro u v
  rw [sympForm_eq_inner_sympJ, inner_sympAdjoint_left, LinearEquiv.coe_toLinearMap, h_A_J_adj,
    sympForm_eq_inner_sympJ]

/-- The symplectic cylinder `Z^{2n}(R) = {z | q₀(z)² + p₀(z)² ≤ R²}` in `SympSpace n` (`0 < n`). -/
def sympCylinder (n : ℕ) (hn : 0 < n) (R : ℝ) : Set (SympSpace n) :=
  {z | z (Sum.inl ⟨0, hn⟩) ^ 2 + z (Sum.inr ⟨0, hn⟩) ^ 2 ≤ R ^ 2}

/-- Standard basis vector `e₁` in the `q₀`-direction. -/
def basisQ0 (n : ℕ) (hn : 0 < n) : SympSpace n :=
  (WithLp.equiv 2 (Fin n ⊕ Fin n → ℝ)).symm (Pi.single (Sum.inl ⟨0, hn⟩) 1)

/-- Standard basis vector `f₁` in the `p₀`-direction. -/
def basisP0 (n : ℕ) (hn : 0 < n) : SympSpace n :=
  (WithLp.equiv 2 (Fin n ⊕ Fin n → ℝ)).symm (Pi.single (Sum.inr ⟨0, hn⟩) 1)

lemma inner_basisQ0 (n : ℕ) (hn : 0 < n) (z : SympSpace n) :
    ⟪basisQ0 n hn, z⟫ = z (Sum.inl ⟨0, hn⟩) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [basisQ0, RCLike.inner_apply, conj_trivial, WithLp.equiv_symm_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inner_basisP0 (n : ℕ) (hn : 0 < n) (z : SympSpace n) :
    ⟪basisP0 n hn, z⟫ = z (Sum.inr ⟨0, hn⟩) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [basisP0, RCLike.inner_apply, conj_trivial, WithLp.equiv_symm_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sympForm_basisQ0_basisP0 (n : ℕ) (hn : 0 < n) :
    sympForm n (basisQ0 n hn) (basisP0 n hn) = 1 := by
  simp only [sympForm, basisQ0, basisP0, WithLp.equiv_symm_apply, Pi.single_apply,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, sub_zero]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    simp [Fin.ext_iff] at hi
    simp [Fin.ext_iff, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Gromov's linear non-squeezing theorem**:
if `0 ≤ r`, `0 ≤ R`, and a symplectic linear isomorphism `A : SympSpace n ≃ₗ[ℝ] SympSpace n`
maps `Metric.closedBall (0 : SympSpace n) r` into `sympCylinder n hn R`, then `r ≤ R`. -/
theorem linear_non_squeezing {n : ℕ} (hn : 0 < n) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {A : SympSpace n ≃ₗ[ℝ] SympSpace n} (hA : IsSymplectic A)
    (h_sub : ∀ z ∈ Metric.closedBall (0 : SympSpace n) r, A z ∈ sympCylinder n hn R) :
    r ≤ R := by
  let u := sympAdjoint A.toLinearMap (basisQ0 n hn)
  let v := sympAdjoint A.toLinearMap (basisP0 n hn)
  have h_uv : sympForm n u v = 1 := by
    rw [IsSymplectic.adjoint hA, sympForm_basisQ0_basisP0]
  have h_cs : 1 ≤ ‖u‖ * ‖v‖ := by
    rw [← h_uv]
    exact sympForm_le_norm_mul_norm n u v
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, norm_zero, zero_mul] at h_cs
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, norm_zero, mul_zero] at h_cs
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have h_ru : r * ‖u‖ ≤ R := by
    let z := (r / ‖u‖) • u
    have hz_ball : z ∈ Metric.closedBall (0 : SympSpace n) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hr (le_of_lt hu_pos)),
        div_mul_cancel₀ _ (ne_of_gt hu_pos)]
    have hz_cyl := h_sub z hz_ball
    simp only [sympCylinder, Set.mem_ofPred_eq] at hz_cyl
    have hq_sq : (A z) (Sum.inl ⟨0, hn⟩) ^ 2 ≤ R ^ 2 :=
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz_cyl
    have hq_eq : (A z) (Sum.inl ⟨0, hn⟩) = r * ‖u‖ := by
      rw [← inner_basisQ0 n hn (A z), ← LinearEquiv.coe_toLinearMap A, ← inner_sympAdjoint_left]
      change ⟪u, (r / ‖u‖) • u⟫ = r * ‖u‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (ne_of_gt hu_pos)]
    rw [hq_eq] at hq_sq
    nlinarith [mul_nonneg hr (le_of_lt hu_pos)]
  have h_rv : r * ‖v‖ ≤ R := by
    let z := (r / ‖v‖) • v
    have hz_ball : z ∈ Metric.closedBall (0 : SympSpace n) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hr (le_of_lt hv_pos)),
        div_mul_cancel₀ _ (ne_of_gt hv_pos)]
    have hz_cyl := h_sub z hz_ball
    simp only [sympCylinder, Set.mem_ofPred_eq] at hz_cyl
    have hp_sq : (A z) (Sum.inr ⟨0, hn⟩) ^ 2 ≤ R ^ 2 :=
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) hz_cyl
    have hp_eq : (A z) (Sum.inr ⟨0, hn⟩) = r * ‖v‖ := by
      rw [← inner_basisP0 n hn (A z), ← LinearEquiv.coe_toLinearMap A, ← inner_sympAdjoint_left]
      change ⟪v, (r / ‖v‖) • v⟫ = r * ‖v‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (ne_of_gt hv_pos)]
    rw [hp_eq] at hp_sq
    nlinarith [mul_nonneg hr (le_of_lt hv_pos)]
  have h_sq : r ^ 2 ≤ R ^ 2 := by
    calc r ^ 2 = r ^ 2 * 1 := (mul_one _).symm
      _ ≤ r ^ 2 * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left h_cs (sq_nonneg r)
      _ = (r * ‖u‖) * (r * ‖v‖) := by ring
      _ ≤ R * R := mul_le_mul h_ru h_rv (mul_nonneg hr (le_of_lt hv_pos)) hR
      _ = R ^ 2 := (sq R).symm
  nlinarith

/-- **Affine symplectic non-squeezing**:
if `0 ≤ r`, `0 ≤ R`, and an affine symplectic map `z ↦ A z + b` maps
`Metric.closedBall c r` into `sympCylinder n hn R`, then `r ≤ R`. -/
theorem affine_non_squeezing {n : ℕ} (hn : 0 < n) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {A : SympSpace n ≃ₗ[ℝ] SympSpace n} (hA : IsSymplectic A)
    (c b : SympSpace n)
    (h_sub : ∀ z ∈ Metric.closedBall c r, A z + b ∈ sympCylinder n hn R) :
    r ≤ R := by
  apply linear_non_squeezing hn hr hR hA
  intro w hw
  have hw' : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have h_plus : c + w ∈ Metric.closedBall c r := by
    simp [Metric.mem_closedBall, dist_eq_norm, hw']
  have h_minus : c - w ∈ Metric.closedBall c r := by
    simp [Metric.mem_closedBall, hw']
  have hp := h_sub (c + w) h_plus
  have hm := h_sub (c - w) h_minus
  simp only [sympCylinder, Set.mem_ofPred_eq, map_add, map_sub, PiLp.add_apply, PiLp.sub_apply] at hp hm ⊢
  nlinarith [sq_nonneg (A c (Sum.inl ⟨0, hn⟩) + b (Sum.inl ⟨0, hn⟩)),
    sq_nonneg (A c (Sum.inr ⟨0, hn⟩) + b (Sum.inr ⟨0, hn⟩))]

/-- **Symplectic cross-section capacity bound**:
any affine symplectic embedding of `Metric.closedBall c r` into `sympCylinder n hn R`
satisfies `π * r² ≤ π * R²`. -/
theorem symplectic_area_non_squeezing {n : ℕ} (hn : 0 < n) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {A : SympSpace n ≃ₗ[ℝ] SympSpace n} (hA : IsSymplectic A)
    (c b : SympSpace n)
    (h_sub : ∀ z ∈ Metric.closedBall c r, A z + b ∈ sympCylinder n hn R) :
    Real.pi * r ^ 2 ≤ Real.pi * R ^ 2 := by
  have hle := affine_non_squeezing hn hr hR hA c b h_sub
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hle) (le_of_lt Real.pi_pos)

end LinearNonSqueezing
