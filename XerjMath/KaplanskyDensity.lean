module

public import Mathlib

public section

open scoped ComplexInnerProductSpace

namespace KaplanskyDensity

/-- If `𝒜 ≤ ℳ` are `*-subalgebras` of `B(H)` (`H →L[ℂ] H`) and `𝒜` is dense in `ℳ` in the
strong operator topology (SOT), then the self-adjoint part `𝒜_sa` is SOT-dense in `ℳ_sa`. -/
theorem kaplansky_selfAdjoint_sot_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (𝒜 ℳ : StarSubalgebra ℂ (H →L[ℂ] H))
    (h_sot : ∀ T ∈ ℳ, ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ A ∈ 𝒜, ∀ x ∈ s, ‖(A - T) x‖ < ε) :
    ∀ T ∈ ℳ, IsSelfAdjoint T → ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ A ∈ 𝒜, IsSelfAdjoint A ∧ ∀ x ∈ s, ‖(A - T) x‖ < ε := by
  intro T hT hT_sa s ε hε
  classical
  let E := PiLp 2 (fun _ : s => H)
  let C : Set E := { v | ∃ A ∈ 𝒜, IsSelfAdjoint A ∧ ∀ x : s, v x = A x.1 }
  let t₀ : E := WithLp.toLp 2 (fun x => T x.1)
  have hC_conv : Convex ℝ C := by
    rintro u ⟨A, hA, hA_sa, hu⟩ v ⟨B, hB, hB_sa, hv⟩ a b ha hb hab
    refine ⟨a • A + b • B, ?_, ?_, ?_⟩
    · exact 𝒜.add_mem (𝒜.smul_mem hA (a : ℂ)) (𝒜.smul_mem hB (b : ℂ))
    · have ha_sa : IsSelfAdjoint ((a : ℂ) • A) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, hA_sa.star_eq]
      have hb_sa : IsSelfAdjoint ((b : ℂ) • B) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, hB_sa.star_eq]
      exact ha_sa.add hb_sa
    · intro x
      change a • u x + b • v x = (a • A + b • B) x.1
      rw [hu x, hv x]
      rfl
  have ht₀_mem : t₀ ∈ closure C := by
    by_contra h_not
    obtain ⟨f, u, hf_lt, hf_gt⟩ := geometric_hahn_banach_point_closed
      hC_conv.closure isClosed_closure h_not
    let fℂ : StrongDual ℂ E :=
      LinearMap.mkContinuous
        { toFun := fun z => (f z : ℂ) - Complex.I * (f (Complex.I • z) : ℂ)
          map_add' := fun z₁ z₂ => by
            simp only [map_add, smul_add, Complex.ofReal_add]
            ring
          map_smul' := fun c z => by
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
            have h1 : c • z = c.re • z + c.im • (Complex.I • z) := by
              nth_rw 1 [hc]
              rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
            have h2 : Complex.I • (c • z) = c.re • (Complex.I • z) - c.im • z := by
              rw [h1, smul_add, smul_comm Complex.I c.re z, smul_comm Complex.I c.im (Complex.I • z),
                ← smul_assoc Complex.I Complex.I z, smul_eq_mul, Complex.I_mul_I, neg_one_smul,
                smul_neg, sub_eq_add_neg]
            calc (f (c • z) : ℂ) - Complex.I * (f (Complex.I • (c • z)) : ℂ)
                = (f (c.re • z + c.im • (Complex.I • z)) : ℂ) -
                    Complex.I * (f (c.re • (Complex.I • z) - c.im • z) : ℂ) := by
                    rw [h2, h1]
              _ = c * ((f z : ℂ) - Complex.I * (f (Complex.I • z) : ℂ)) := by
                    rw [map_add, map_sub, f.map_smul, f.map_smul, f.map_smul, f.map_smul]
                    simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
                      Complex.ofReal_mul]
                    nth_rw 5 [hc]
                    ring_nf
                    rw [Complex.I_sq]
                    ring }
        (2 * ‖f‖)
        (fun z => by
          calc ‖(f z : ℂ) - Complex.I * (f (Complex.I • z) : ℂ)‖
              ≤ ‖(f z : ℂ)‖ + ‖Complex.I * (f (Complex.I • z) : ℂ)‖ := norm_sub_le _ _
            _ = |f z| + |f (Complex.I • z)| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖f‖ * ‖z‖ + ‖f‖ * ‖Complex.I • z‖ :=
                add_le_add (f.le_opNorm z) (f.le_opNorm (Complex.I • z))
            _ = 2 * ‖f‖ * ‖z‖ := by
                rw [norm_smul, Complex.norm_I, one_mul]; ring)
    let w : E := (InnerProductSpace.toDual ℂ E).symm fℂ
    have hf_eq : ∀ z : E, Complex.re ⟪w, z⟫ = f z := fun z => by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := E) (x := z) (y := fℂ)
      rw [h]
      simp [fℂ]
    have h_lt' : Complex.re ⟪w, t₀⟫ < u := by simpa [hf_eq] using hf_lt
    have h_gt' : ∀ b ∈ C, u < Complex.re ⟪w, b⟫ := fun b hb => by
      simpa [hf_eq] using hf_gt b (subset_closure hb)
    let δ : ℝ := u - Complex.re ⟪w, t₀⟫
    have hδ : 0 < δ := sub_pos.mpr h_lt'
    let normSum : ℝ := ∑ x : s, (‖w x‖ + ‖x.1‖)
    let η : ℝ := δ / (normSum + 1)
    have hη : 0 < η := by positivity
    let s' : Finset H := s ∪ s.attach.image (fun x => w.ofLp x)
    obtain ⟨B, hB, hB_sot⟩ := h_sot T hT s' η hη
    let A : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • (B + star B)
    have hB_star : star B ∈ 𝒜 := star_mem hB
    have hA_mem : A ∈ 𝒜 := 𝒜.smul_mem (𝒜.add_mem hB hB_star) _
    have hA_sa : IsSelfAdjoint A := by
      rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm, RCLike.star_def,
        Complex.conj_ofReal]
    let b : E := WithLp.toLp 2 (fun x => A x.1)
    have hb_mem : b ∈ C := ⟨A, hA_mem, hA_sa, fun _ => rfl⟩
    have h_diff_bound : |Complex.re ⟪w, b⟫ - Complex.re ⟪w, t₀⟫| ≤
        (1 / 2 : ℝ) * normSum * η := by
      have h_inner_eq : ⟪w, b⟫ - ⟪w, t₀⟫ =
          (1 / 2 : ℂ) * ∑ x : s, (⟪w.ofLp x, (B - T) x.1⟫ + ⟪(B - T) (w.ofLp x), x.1⟫) := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have h_term : ∀ x : s, ⟪w.ofLp x, b.ofLp x⟫ - ⟪w.ofLp x, t₀.ofLp x⟫ =
            (1 / 2 : ℂ) * (⟪w.ofLp x, (B - T) x.1⟫ + ⟪(B - T) (w.ofLp x), x.1⟫) := by
          intro x
          have hA_x : b.ofLp x = ((1 / 2 : ℝ) : ℂ) • (B x.1 + (star B) x.1) := rfl
          have hT_x : t₀.ofLp x = ((1 / 2 : ℝ) : ℂ) • (T x.1 + (star T) x.1) := by
            change T x.1 = ((1 / 2 : ℝ) : ℂ) • (T x.1 + (star T) x.1)
            rw [hT_sa.star_eq, ← two_smul ℂ (T x.1), smul_smul]
            norm_num
          rw [hA_x, hT_x, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right]
          have hB_adj : ⟪w.ofLp x, (star B) x.1⟫ = ⟪B (w.ofLp x), x.1⟫ :=
            ContinuousLinearMap.adjoint_inner_right B (w.ofLp x) x.1
          have hT_adj : ⟪w.ofLp x, (star T) x.1⟫ = ⟪T (w.ofLp x), x.1⟫ :=
            ContinuousLinearMap.adjoint_inner_right T (w.ofLp x) x.1
          rw [hB_adj, hT_adj,
            show (B - T) x.1 = B x.1 - T x.1 from rfl,
            show (B - T) (w.ofLp x) = B (w.ofLp x) - T (w.ofLp x) from rfl,
            inner_sub_right, inner_sub_left]
          simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
          ring
        simp_rw [← Finset.sum_sub_distrib, h_term, Finset.mul_sum]
      calc |Complex.re ⟪w, b⟫ - Complex.re ⟪w, t₀⟫|
          = |Complex.re (⟪w, b⟫ - ⟪w, t₀⟫)| := by rw [Complex.sub_re]
        _ ≤ ‖⟪w, b⟫ - ⟪w, t₀⟫‖ := Complex.abs_re_le_norm _
        _ = (1 / 2 : ℝ) * ‖∑ x : s, (⟪w x, (B - T) x.1⟫ + ⟪(B - T) (w x), x.1⟫)‖ := by
            rw [h_inner_eq, norm_mul]
            congr 1
            norm_num
        _ ≤ (1 / 2 : ℝ) * ∑ x : s, ‖⟪w x, (B - T) x.1⟫ + ⟪(B - T) (w x), x.1⟫‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (1 / 2 : ℝ) * ∑ x : s, (‖w x‖ * ‖(B - T) x.1‖ + ‖(B - T) (w x)‖ * ‖x.1‖) := by
            gcongr with x
            exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ ≤ (1 / 2 : ℝ) * ∑ x : s, (‖w x‖ * η + η * ‖x.1‖) := by
            gcongr with x
            · exact (hB_sot x.1 (Finset.mem_union_left _ x.2)).le
            · exact (hB_sot (w x) (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩))).le
        _ = (1 / 2 : ℝ) * normSum * η := by
            simp only [normSum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
    have h_lt_δ : (1 / 2 : ℝ) * normSum * η < δ := by
      have hns : 0 ≤ normSum := Finset.sum_nonneg fun x _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h_div : normSum * η < δ := by
        dsimp only [η]
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have h_b_gt := h_gt' b hb_mem
    have h_abs := le_abs_self (Complex.re ⟪w, b⟫ - Complex.re ⟪w, t₀⟫)
    linarith
  rw [Metric.mem_closure_iff] at ht₀_mem
  obtain ⟨v, ⟨A, hA, hA_sa, hv⟩, hv_dist⟩ := ht₀_mem ε hε
  refine ⟨A, hA, hA_sa, fun x hx => ?_⟩
  have h_le : ‖(A - T) x‖ ≤ dist v t₀ := by
    have hx_mem : (⟨x, hx⟩ : s) ∈ (Finset.univ : Finset s) := Finset.mem_univ _
    calc ‖(A - T) x‖ = ‖v ⟨x, hx⟩ - t₀ ⟨x, hx⟩‖ := by
            rw [hv ⟨x, hx⟩]; rfl
      _ ≤ ‖v - t₀‖ := PiLp.norm_apply_le (v - t₀) ⟨x, hx⟩
      _ = dist v t₀ := (dist_eq_norm v t₀).symm
  exact lt_of_le_of_lt h_le (dist_comm t₀ v ▸ hv_dist)

/-- For a self-adjoint operator `S` on a complex Hilbert space `H`, if `0 ≤ re ⟪S z, z⟫ ≤ M ‖z‖²`
for all `z : H`, then `‖S‖ ≤ M`. -/
theorem norm_le_of_isSelfAdjoint_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) {M : ℝ}
    (hM : 0 ≤ M)
    (h_quad : ∀ z : H, 0 ≤ Complex.re ⟪S z, z⟫ ∧ Complex.re ⟪S z, z⟫ ≤ M * ‖z‖ ^ 2) :
    ‖S‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]; positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
  let x₀ : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  let y₀ : H := ((‖S x‖⁻¹ : ℝ) : ℂ) • S x
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  have hy₀_norm : ‖y₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hSx_pos.le),
      inv_mul_cancel₀ hSx_pos.ne']
  have h_pol : 4 * Complex.re ⟪S x₀, y₀⟫ =
      Complex.re ⟪S (x₀ + y₀), x₀ + y₀⟫ - Complex.re ⟪S (x₀ - y₀), x₀ - y₀⟫ := by
    have h_adj : ⟪S y₀, x₀⟫ = star ⟪S x₀, y₀⟫ := by
      have h1 : ⟪S y₀, x₀⟫ = ⟪y₀, (star S) x₀⟫ :=
        (ContinuousLinearMap.adjoint_inner_right S y₀ x₀).symm
      rw [hS.star_eq] at h1
      rw [h1, ← inner_conj_symm]
      rfl
    have h_re_symm : Complex.re ⟪S y₀, x₀⟫ = Complex.re ⟪S x₀, y₀⟫ := by
      rw [h_adj, RCLike.star_def, Complex.conj_re]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re, h_re_symm]
    ring
  have h_upper : Complex.re ⟪S (x₀ + y₀), x₀ + y₀⟫ ≤ 4 * M := by
    calc Complex.re ⟪S (x₀ + y₀), x₀ + y₀⟫
        ≤ M * ‖x₀ + y₀‖ ^ 2 := (h_quad (x₀ + y₀)).2
      _ ≤ M * (‖x₀‖ + ‖y₀‖) ^ 2 := by
          gcongr
          exact norm_add_le x₀ y₀
      _ = 4 * M := by rw [hx₀_norm, hy₀_norm]; ring
  have h_lower : 0 ≤ Complex.re ⟪S (x₀ - y₀), x₀ - y₀⟫ := (h_quad (x₀ - y₀)).1
  have h_re_le : Complex.re ⟪S x₀, y₀⟫ ≤ M := by linarith
  have h_inner_val : Complex.re ⟪S x₀, y₀⟫ = ‖x‖⁻¹ * ‖S x‖ := by
    dsimp only [x₀, y₀]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
    rw [← mul_assoc, inv_mul_cancel₀ hSx_pos.ne', one_mul]
    exact Or.inl rfl
  rw [h_inner_val] at h_re_le
  exact mul_comm ‖x‖ M ▸ (inv_mul_le_iff₀ hx_pos).mp h_re_le

/-- For any self-adjoint operator `A : H →L[ℂ] H`, `1 + A ^ 2` is invertible in `B(H)`,
and if `A` belongs to a norm-closed `*-subalgebra` `𝒜`, then `(1 + A ^ 2)⁻¹ ∈ 𝒜`. -/
theorem invOneAddSq_isUnit_and_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) (h𝒜_closed : IsClosed (𝒜 : Set (H →L[ℂ] H)))
    {A : H →L[ℂ] H} (hA : A ∈ 𝒜) (hA_sa : IsSelfAdjoint A) :
    IsUnit (1 + A ^ 2) ∧ Ring.inverse (1 + A ^ 2) ∈ 𝒜 := by
  let c : ℝ := (1 + ‖A‖ ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    nlinarith [sq_nonneg ‖A‖]
  let S : H →L[ℂ] H := 1 - (c : ℂ) • (1 + A ^ 2)
  have hS_mem : S ∈ 𝒜 :=
    𝒜.sub_mem 𝒜.one_mem (𝒜.smul_mem (𝒜.add_mem 𝒜.one_mem (𝒜.pow_mem hA 2)) (c : ℂ))
  have h1A_sa : IsSelfAdjoint (1 + A ^ 2) := by
    rw [IsSelfAdjoint, star_add, star_one, sq, star_mul, hA_sa.star_eq]
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, star_sub, star_one, star_smul, RCLike.star_def, Complex.conj_ofReal,
      h1A_sa.star_eq]
  have h_quad_1A : ∀ z : H, Complex.re ⟪((1 + A ^ 2 : H →L[ℂ] H)) z, z⟫ = ‖z‖ ^ 2 + ‖A z‖ ^ 2 := by
    intro z
    have h_add : ((1 + A ^ 2 : H →L[ℂ] H)) z = z + A (A z) := by
      change (1 : H →L[ℂ] H) z + (A * A) z = z + A (A z)
      rfl
    have h_inner_AA : ⟪A (A z), z⟫ = (‖A z‖ ^ 2 : ℂ) := by
      have h1 : ⟪A (A z), z⟫ = ⟪A z, (star A) z⟫ :=
        (ContinuousLinearMap.adjoint_inner_right A (A z) z).symm
      rw [h1, hA_sa.star_eq, inner_self_eq_norm_sq_to_K]
      rfl
    rw [h_add, inner_add_left, inner_self_eq_norm_sq_to_K, h_inner_AA]
    simp [sq]
  have hS_quad : ∀ z : H,
      0 ≤ Complex.re ⟪S z, z⟫ ∧ Complex.re ⟪S z, z⟫ ≤ (1 - c) * ‖z‖ ^ 2 := by
    intro z
    have hSz : S z = z - (c : ℂ) • (((1 + A ^ 2 : H →L[ℂ] H)) z) := rfl
    rw [hSz, inner_sub_left, inner_self_eq_norm_sq_to_K, inner_smul_left,
      Complex.sub_re, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, h_quad_1A z]
    simp [sq]
    constructor
    · have hAz : ‖A z‖ ≤ ‖A‖ * ‖z‖ := A.le_opNorm z
      have h_le : c * (‖z‖ ^ 2 + ‖A z‖ ^ 2) ≤ c * (1 + ‖A‖ ^ 2) * ‖z‖ ^ 2 := by
        have : ‖z‖ ^ 2 + ‖A z‖ ^ 2 ≤ (1 + ‖A‖ ^ 2) * ‖z‖ ^ 2 := by
          nlinarith [sq_le_sq' (by nlinarith [norm_nonneg z, norm_nonneg A, norm_nonneg (A z)]) hAz]
        nlinarith
      have hc1 : c * (1 + ‖A‖ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
      rw [hc1, one_mul] at h_le
      linarith
    · have : 0 ≤ c * ‖A z‖ ^ 2 := by positivity
      linarith
  have hS_norm : ‖S‖ ≤ 1 - c :=
    norm_le_of_isSelfAdjoint_nonneg S hS_sa (by linarith) hS_quad
  have hS_lt_one : ‖S‖ < 1 := lt_of_le_of_lt hS_norm (by linarith)
  have h_summable : Summable (fun n : ℕ => S ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖S‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg S) hS_lt_one) (fun n => ?_)
    rcases n with _ | n
    · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' S (Nat.succ_pos n)
  let T : H →L[ℂ] H := (c : ℂ) • ∑' n : ℕ, S ^ n
  have h_sum_mem : (∑' n : ℕ, S ^ n) ∈ 𝒜 := by
    have h_lim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, S ^ n) Filter.atTop
        (nhds (∑' n : ℕ, S ^ n)) := h_summable.hasSum.tendsto_sum_nat
    refine h𝒜_closed.mem_of_tendsto h_lim (Filter.Eventually.of_forall fun N => ?_)
    exact 𝒜.sum_mem fun n _ => 𝒜.pow_mem hS_mem n
  have hT_mem : T ∈ 𝒜 := 𝒜.smul_mem h_sum_mem (c : ℂ)
  have h_one_sub_S : 1 - S = (c : ℂ) • (1 + A ^ 2) := by
    dsimp only [S]; abel
  have h_summable_succ : Summable (fun n : ℕ => S ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr h_summable
  have h_telescope : (∑' n : ℕ, S ^ n) - (∑' n : ℕ, S ^ (n + 1)) = 1 := by
    rw [h_summable.tsum_eq_zero_add, pow_zero]
    abel
  have h_left : (1 - S) * (∑' n : ℕ, S ^ n) = 1 := by
    have h_mul : (1 - S) * (∑' n : ℕ, S ^ n) = ∑' n : ℕ, (1 - S) * S ^ n :=
      (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (1 - S)).map_tsum h_summable
    have h_term : (fun n : ℕ => (1 - S) * S ^ n) = (fun n : ℕ => S ^ n - S ^ (n + 1)) := by
      ext n; rw [sub_mul, one_mul, ← pow_succ']
    rw [h_mul, h_term, h_summable.tsum_sub h_summable_succ, h_telescope]
  have h_right : (∑' n : ℕ, S ^ n) * (1 - S) = 1 := by
    have h_mul : (∑' n : ℕ, S ^ n) * (1 - S) = ∑' n : ℕ, S ^ n * (1 - S) :=
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (1 - S)).map_tsum h_summable
    have h_term : (fun n : ℕ => S ^ n * (1 - S)) = (fun n : ℕ => S ^ n - S ^ (n + 1)) := by
      ext n; rw [mul_sub, mul_one, ← pow_succ]
    rw [h_mul, h_term, h_summable.tsum_sub h_summable_succ, h_telescope]
  have h_1A_left : (1 + A ^ 2) * T = 1 := by
    calc (1 + A ^ 2) * T = ((c : ℂ) • (1 + A ^ 2)) * (∑' n : ℕ, S ^ n) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (1 - S) * (∑' n : ℕ, S ^ n) := by rw [← h_one_sub_S]
      _ = 1 := h_left
  have h_1A_right : T * (1 + A ^ 2) = 1 := by
    calc T * (1 + A ^ 2) = (∑' n : ℕ, S ^ n) * ((c : ℂ) • (1 + A ^ 2)) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (∑' n : ℕ, S ^ n) * (1 - S) := by rw [← h_one_sub_S]
      _ = 1 := h_right
  let u : (H →L[ℂ] H)ˣ := ⟨1 + A ^ 2, T, h_1A_left, h_1A_right⟩
  have h_unit : IsUnit (1 + A ^ 2) := ⟨u, rfl⟩
  refine ⟨h_unit, ?_⟩
  have h_inv_eq : Ring.inverse (1 + A ^ 2) = T := Ring.inverse_unit u
  rwa [h_inv_eq]

/-- For any self-adjoint `A : H →L[ℂ] H`, `‖(1 + A ^ 2)⁻¹‖ ≤ 1` and
`‖2 A (1 + A ^ 2)⁻¹‖ ≤ 1`, and `2 A (1 + A ^ 2)⁻¹` is self-adjoint. -/
theorem cayleyContraction_prop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA_sa : IsSelfAdjoint A) :
    ‖Ring.inverse (1 + A ^ 2)‖ ≤ 1 ∧
      ‖(2 : ℂ) • A * Ring.inverse (1 + A ^ 2)‖ ≤ 1 ∧
      IsSelfAdjoint ((2 : ℂ) • A * Ring.inverse (1 + A ^ 2)) := by
  have h_unit : IsUnit (1 + A ^ 2) :=
    (invOneAddSq_isUnit_and_mem ⊤ isClosed_univ (StarSubalgebra.mem_top : A ∈ ⊤) hA_sa).1
  have h_lower : ∀ y : H, ‖y‖ ≤ ‖((1 + A ^ 2 : H →L[ℂ] H)) y‖ := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h_quad : Complex.re ⟪((1 + A ^ 2 : H →L[ℂ] H)) y, y⟫ = ‖y‖ ^ 2 + ‖A y‖ ^ 2 := by
      have h_add : ((1 + A ^ 2 : H →L[ℂ] H)) y = y + A (A y) := by
        change (1 : H →L[ℂ] H) y + (A * A) y = y + A (A y)
        rfl
      have h_inner_AA : ⟪A (A y), y⟫ = (‖A y‖ ^ 2 : ℂ) := by
        have h1 : ⟪A (A y), y⟫ = ⟪A y, (star A) y⟫ :=
          (ContinuousLinearMap.adjoint_inner_right A (A y) y).symm
        rw [h1, hA_sa.star_eq, inner_self_eq_norm_sq_to_K]
        rfl
      rw [h_add, inner_add_left, inner_self_eq_norm_sq_to_K, h_inner_AA]
      simp [sq]
    have h_cs : Complex.re ⟪((1 + A ^ 2 : H →L[ℂ] H)) y, y⟫ ≤
        ‖((1 + A ^ 2 : H →L[ℂ] H)) y‖ * ‖y‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have h_sq : ‖y‖ * ‖y‖ ≤ ‖((1 + A ^ 2 : H →L[ℂ] H)) y‖ * ‖y‖ := by
      nlinarith [sq_nonneg ‖A y‖]
    exact le_of_mul_le_mul_right h_sq hy_pos
  have h_norm_inv : ‖Ring.inverse (1 + A ^ 2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have h_mul : (1 + A ^ 2 : H →L[ℂ] H) * Ring.inverse (1 + A ^ 2) = 1 :=
      Ring.mul_inverse_cancel _ h_unit
    have hx : ((1 + A ^ 2 : H →L[ℂ] H)) ((Ring.inverse (1 + A ^ 2) : H →L[ℂ] H) x) = x := by
      change ((1 + A ^ 2 : H →L[ℂ] H) * Ring.inverse (1 + A ^ 2)) x = (1 : H →L[ℂ] H) x
      rw [h_mul]
    calc ‖(Ring.inverse (1 + A ^ 2) : H →L[ℂ] H) x‖
        ≤ ‖((1 + A ^ 2 : H →L[ℂ] H)) ((Ring.inverse (1 + A ^ 2) : H →L[ℂ] H) x)‖ := h_lower _
      _ = ‖x‖ := by rw [hx]
  have h_norm_cayley : ‖(2 : ℂ) • A * Ring.inverse (1 + A ^ 2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    let y : H := (Ring.inverse (1 + A ^ 2) : H →L[ℂ] H) x
    have hy_eq : y + A (A y) = x := by
      have h_mul : (1 + A ^ 2 : H →L[ℂ] H) * Ring.inverse (1 + A ^ 2) = 1 :=
        Ring.mul_inverse_cancel _ h_unit
      exact congrArg (fun f : H →L[ℂ] H => f x) h_mul
    have h_app : ((2 : ℂ) • A * Ring.inverse (1 + A ^ 2)) x = (2 : ℂ) • A y := by
      change (2 : ℂ) • A ((Ring.inverse (1 + A ^ 2) : H →L[ℂ] H) x) = (2 : ℂ) • A y
      rfl
    rw [h_app, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h_inner_yAA : ⟪y, A (A y)⟫ = (‖A y‖ ^ 2 : ℂ) := by
      have h1 : ⟪y, (star A) (A y)⟫ = ⟪A y, A y⟫ :=
        ContinuousLinearMap.adjoint_inner_right A y (A y)
      rw [hA_sa.star_eq] at h1
      rw [h1, inner_self_eq_norm_sq_to_K]
      rfl
    have h_inner_AAy : ⟪A (A y), y⟫ = (‖A y‖ ^ 2 : ℂ) := by
      have h1 : ⟪A (A y), y⟫ = ⟪A y, (star A) y⟫ :=
        (ContinuousLinearMap.adjoint_inner_right A (A y) y).symm
      rw [h1, hA_sa.star_eq, inner_self_eq_norm_sq_to_K]
      rfl
    have h_norm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ‖A y‖ ^ 2 + ‖A (A y)‖ ^ 2 := by
      have h_c : (‖x‖ ^ 2 : ℂ) = ⟪y + A (A y), y + A (A y)⟫ := by
        rw [hy_eq, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, h_inner_yAA, h_inner_AAy] at h_c
      have h_re := congrArg Complex.re h_c
      simp [sq] at h_re
      linarith
    have h_sq_le : (2 * ‖A y‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [h_norm_sq]
      have h_cs : ‖A y‖ ^ 2 ≤ ‖y‖ * ‖A (A y)‖ := by
        have h1 : ‖⟪y, A (A y)⟫‖ = ‖A y‖ ^ 2 := by
          rw [h_inner_yAA, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        rw [← h1]
        exact norm_inner_le_norm y (A (A y))
      nlinarith [sq_nonneg (‖y‖ - ‖A (A y)‖)]
    exact le_of_sq_le_sq h_sq_le (norm_nonneg x)
  have h_mulA : (1 + A ^ 2 : H →L[ℂ] H) * Ring.inverse (1 + A ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ h_unit
  have h_mulA' : (Ring.inverse (1 + A ^ 2) : H →L[ℂ] H) * (1 + A ^ 2) = 1 :=
    Ring.inverse_mul_cancel _ h_unit
  have h_comm : Commute A (Ring.inverse (1 + A ^ 2)) := by
    have hc : A * (1 + A ^ 2) = (1 + A ^ 2) * A := by
      rw [mul_add, add_mul, mul_one, one_mul, sq, mul_assoc]
    rw [Commute, SemiconjBy]
    calc A * Ring.inverse (1 + A ^ 2)
        = (Ring.inverse (1 + A ^ 2) * (1 + A ^ 2)) * A * Ring.inverse (1 + A ^ 2) := by
            rw [h_mulA', one_mul]
      _ = Ring.inverse (1 + A ^ 2) * (A * (1 + A ^ 2)) * Ring.inverse (1 + A ^ 2) := by
            rw [hc]; noncomm_ring
      _ = Ring.inverse (1 + A ^ 2) * A * ((1 + A ^ 2) * Ring.inverse (1 + A ^ 2)) := by
            noncomm_ring
      _ = Ring.inverse (1 + A ^ 2) * A := by rw [h_mulA, mul_one]
  have h_inv_sa : IsSelfAdjoint (Ring.inverse (1 + A ^ 2)) := by
    have h1A_sa : IsSelfAdjoint (1 + A ^ 2) := by
      rw [IsSelfAdjoint, star_add, star_one, sq, star_mul, hA_sa.star_eq]
    have h_mul1 : star (Ring.inverse (1 + A ^ 2)) * (1 + A ^ 2) = 1 := by
      have := congrArg star h_mulA
      rw [star_mul, star_one, h1A_sa.star_eq] at this
      exact this
    have h_eq : star (Ring.inverse (1 + A ^ 2)) = Ring.inverse (1 + A ^ 2) := by
      calc star (Ring.inverse (1 + A ^ 2))
          = star (Ring.inverse (1 + A ^ 2)) * ((1 + A ^ 2) * Ring.inverse (1 + A ^ 2)) := by
              rw [h_mulA, mul_one]
        _ = (star (Ring.inverse (1 + A ^ 2)) * (1 + A ^ 2)) * Ring.inverse (1 + A ^ 2) := by
              rw [mul_assoc]
        _ = Ring.inverse (1 + A ^ 2) := by rw [h_mul1, one_mul]
    exact h_eq
  have h_cayley_sa : IsSelfAdjoint ((2 : ℂ) • A * Ring.inverse (1 + A ^ 2)) := by
    rw [IsSelfAdjoint, star_mul, star_smul, RCLike.star_def, map_ofNat, hA_sa.star_eq,
      h_inv_sa.star_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← h_comm.eq]
  exact ⟨h_norm_inv, h_norm_cayley, h_cayley_sa⟩

/-- SOT-continuity bound for the Cayley contraction `f(A) = 2 A (1 + A²)⁻¹` on self-adjoint
operators: for any self-adjoint `A, T : H →L[ℂ] H` and `x : H`,
`‖(f(A) - f(T)) x‖ ≤ 2 ‖(A - T) ((1 + T²)⁻¹ x)‖ + ‖(A - T) (T (1 + T²)⁻¹ x)‖`. -/
theorem cayleyContraction_sot_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A T : H →L[ℂ] H} (hA_sa : IsSelfAdjoint A) (hT_sa : IsSelfAdjoint T)
    (x : H) :
    ‖(((2 : ℂ) • A * Ring.inverse (1 + A ^ 2)) -
        ((2 : ℂ) • T * Ring.inverse (1 + T ^ 2))) x‖ ≤
      2 * ‖(A - T) ((Ring.inverse (1 + T ^ 2) : H →L[ℂ] H) x)‖ +
        ‖(A - T) (T ((Ring.inverse (1 + T ^ 2) : H →L[ℂ] H) x))‖ := by
  have hA_unit : IsUnit (1 + A ^ 2) :=
    (invOneAddSq_isUnit_and_mem ⊤ isClosed_univ (StarSubalgebra.mem_top : A ∈ ⊤) hA_sa).1
  have hT_unit : IsUnit (1 + T ^ 2) :=
    (invOneAddSq_isUnit_and_mem ⊤ isClosed_univ (StarSubalgebra.mem_top : T ∈ ⊤) hT_sa).1
  let RA : H →L[ℂ] H := Ring.inverse (1 + A ^ 2)
  let RT : H →L[ℂ] H := Ring.inverse (1 + T ^ 2)
  have hRA_mul : (1 + A ^ 2) * RA = 1 := Ring.mul_inverse_cancel _ hA_unit
  have hRA_mul' : RA * (1 + A ^ 2) = 1 := Ring.inverse_mul_cancel _ hA_unit
  have hRT_mul : (1 + T ^ 2) * RT = 1 := Ring.mul_inverse_cancel _ hT_unit
  have hA_comm : Commute A RA := by
    have hc : A * (1 + A ^ 2) = (1 + A ^ 2) * A := by
      rw [mul_add, add_mul, mul_one, one_mul, sq, mul_assoc]
    rw [Commute, SemiconjBy]
    calc A * RA = (RA * (1 + A ^ 2)) * A * RA := by rw [hRA_mul', one_mul]
      _ = RA * (A * (1 + A ^ 2)) * RA := by rw [hc]; noncomm_ring
      _ = RA * A * ((1 + A ^ 2) * RA) := by noncomm_ring
      _ = RA * A := by rw [hRA_mul, mul_one]
  have h_id : (2 : ℂ) • A * RA - (2 : ℂ) • T * RT =
      (2 : ℂ) • RA * (A - T) * RT - ((2 : ℂ) • A * RA) * (A - T) * (T * RT) := by
    calc (2 : ℂ) • A * RA - (2 : ℂ) • T * RT
        = (2 : ℂ) • (A * RA) - (2 : ℂ) • (T * RT) := by
            rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
      _ = (2 : ℂ) • (RA * A * ((1 + T ^ 2) * RT) - (RA * (1 + A ^ 2)) * T * RT) := by
            rw [hA_comm.eq, hRT_mul, hRA_mul', mul_one, one_mul, smul_sub]
      _ = (2 : ℂ) • (RA * (A * (1 + T ^ 2) - (1 + A ^ 2) * T) * RT) := by
            congr 1; noncomm_ring
      _ = (2 : ℂ) • (RA * ((A - T) - A * (A - T) * T) * RT) := by
            congr 3; noncomm_ring
      _ = (2 : ℂ) • RA * (A - T) * RT - ((2 : ℂ) • A * RA) * (A - T) * (T * RT) := by
            rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
              hA_comm.eq]
            simp only [mul_sub, sub_mul, smul_sub]
            noncomm_ring
  rw [h_id]
  change ‖(2 : ℂ) • RA ((A - T) (RT x)) - ((2 : ℂ) • A * RA) ((A - T) (T (RT x)))‖ ≤ _
  obtain ⟨h_norm_RA, h_norm_cA, _⟩ := cayleyContraction_prop hA_sa
  calc ‖(2 : ℂ) • RA ((A - T) (RT x)) - ((2 : ℂ) • A * RA) ((A - T) (T (RT x)))‖
      ≤ ‖(2 : ℂ) • RA ((A - T) (RT x))‖ + ‖((2 : ℂ) • A * RA) ((A - T) (T (RT x)))‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖(A - T) (RT x)‖ + ‖(A - T) (T (RT x))‖ := by
        gcongr
        · rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          calc 2 * ‖RA ((A - T) (RT x))‖ ≤ 2 * (‖RA‖ * ‖(A - T) (RT x)‖) := by
                  gcongr; exact RA.le_opNorm _
            _ ≤ 2 * (1 * ‖(A - T) (RT x)‖) := by gcongr
            _ = 2 * ‖(A - T) (RT x)‖ := by ring
        · calc ‖((2 : ℂ) • A * RA) ((A - T) (T (RT x)))‖
              ≤ ‖(2 : ℂ) • A * RA‖ * ‖(A - T) (T (RT x))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖(A - T) (T (RT x))‖ := by gcongr
            _ = ‖(A - T) (T (RT x))‖ := one_mul _

private noncomputable def sqrtOneSubCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => sqrtOneSubCoeff n * ((n : ℝ) - 1 / 2) / ((n : ℝ) + 1)

private lemma sqrtOneSubCoeff_neg {n : ℕ} (hn : 1 ≤ n) : sqrtOneSubCoeff n < 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k
      · simp [sqrtOneSubCoeff]
      · have hk : 1 ≤ k + 1 := by omega
        have ih' := ih hk
        have h_pos : 0 < ((k + 1 : ℕ) : ℝ) - 1 / 2 := by
          push_cast; linarith
        have h_den : 0 < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        unfold sqrtOneSubCoeff
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ih' h_pos) h_den

private lemma abs_sqrtOneSubCoeff_le_one (n : ℕ) : |sqrtOneSubCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [sqrtOneSubCoeff]
  | succ k ih =>
      unfold sqrtOneSubCoeff
      rw [abs_div, abs_mul]
      have h_num : |((k : ℝ) - 1 / 2)| ≤ (k : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      have h_den : |(k : ℝ) + 1| = (k : ℝ) + 1 := abs_of_pos (by positivity)
      rw [h_den]
      calc |sqrtOneSubCoeff k| * |(k : ℝ) - 1 / 2| / ((k : ℝ) + 1)
          ≤ 1 * ((k : ℝ) + 1) / ((k : ℝ) + 1) := by
            gcongr
        _ = 1 := by
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]

private lemma sqrtOneSubCoeff_sq_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), sqrtOneSubCoeff k * sqrtOneSubCoeff (n - k) =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
  let F : PowerSeries ℝ := PowerSeries.mk sqrtOneSubCoeff
  have hF_coeff : ∀ k : ℕ, PowerSeries.coeff k F = sqrtOneSubCoeff k :=
    fun k => PowerSeries.coeff_mk k sqrtOneSubCoeff
  have h_deriv_eq : (1 - PowerSeries.X) * PowerSeries.derivative F = -(1 / 2 : ℝ) • F := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative]
    rcases m with _ | k
    · rw [PowerSeries.coeff_zero_X_mul, map_smul, smul_eq_mul, hF_coeff 1, hF_coeff 0]
      simp [sqrtOneSubCoeff]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_smul, smul_eq_mul]
      simp only [hF_coeff]
      have hk_def : sqrtOneSubCoeff (k + 1 + 1) =
          sqrtOneSubCoeff (k + 1) * (((k + 1 : ℕ) : ℝ) - 1 / 2) / (((k + 1 : ℕ) : ℝ) + 1) := rfl
      rw [hk_def]
      have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hk2]
      ring
  have h_sq_eq : (1 - PowerSeries.X) * PowerSeries.derivative (F * F) = -(F * F) := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [← two_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    calc (1 - PowerSeries.X) * (2 * (F * PowerSeries.derivative F))
        = 2 * (F * ((1 - PowerSeries.X) * PowerSeries.derivative F)) := by ring
      _ = 2 * (F * (-(1 / 2 : ℝ) • F)) := by rw [h_deriv_eq]
      _ = -(F * F) := by
            have h2 : (2 : PowerSeries ℝ) = (2 : ℝ) • (1 : PowerSeries ℝ) := by
              rw [Algebra.smul_def, mul_one]; rfl
            rw [Algebra.mul_smul_comm, ← smul_mul_assoc, h2, smul_mul_assoc, one_mul,
              ← smul_mul_assoc, smul_smul]
            norm_num
  let d : ℕ → ℝ := fun m => PowerSeries.coeff m (F * F)
  have hd_def : ∀ m : ℕ,
      d m = ∑ k ∈ Finset.range (m + 1), sqrtOneSubCoeff k * sqrtOneSubCoeff (m - k) := by
    intro m
    dsimp only [d]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF_coeff, hF_coeff]
  rw [← hd_def n]
  have hd0 : d 0 = 1 := by rw [hd_def 0]; simp [sqrtOneSubCoeff]
  have hd1 : d 1 = -1 := by
    rw [hd_def 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [sqrtOneSubCoeff]; norm_num
  have hd_rec : ∀ m : ℕ, ((m : ℝ) + 1) * d (m + 1) = ((m : ℝ) - 1) * d m := by
    intro m
    have h_m := congrArg (PowerSeries.coeff m) h_sq_eq
    rw [sub_mul, one_mul, map_sub, map_neg, PowerSeries.coeff_derivative] at h_m
    rcases m with _ | k
    · simp [d, hd0, hd1]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h_m
      dsimp only [d] at h_m ⊢
      push_cast at h_m ⊢
      linarith
  have hd_ge2 : ∀ m : ℕ, 2 ≤ m → d m = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le hm with h2 | hk
        · have h1 := hd_rec 1
          norm_num at h1
          rw [show k + 1 = 2 by omega]
          exact h1
        · have hk2 : 2 ≤ k := by omega
          have h1 := hd_rec k
          rw [ih hk2, mul_zero] at h1
          have hk_pos : ((k : ℝ) + 1) ≠ 0 := by positivity
          exact (mul_eq_zero.mp h1).resolve_left hk_pos
  rcases n with _ | _ | n
  · simp [hd0]
  · simp [hd1]
  · simp [hd_ge2 (n + 2) (by omega)]

/-- Surjectivity of the Cayley contraction `S ↦ 2 S (1 + S²)⁻¹` onto `{T ∈ ℳ_sa | ‖T‖ < 1}`
for any norm-closed `*-subalgebra` `ℳ ⊆ B(H)`. -/
theorem cayleyContraction_surjective_unitBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ℳ : StarSubalgebra ℂ (H →L[ℂ] H))
    (hℳ_closed : IsClosed (ℳ : Set (H →L[ℂ] H))) {T : H →L[ℂ] H} (hT : T ∈ ℳ)
    (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ < 1) :
    ∃ S ∈ ℳ, IsSelfAdjoint S ∧ (2 : ℂ) • S * Ring.inverse (1 + S ^ 2) = T := by
  let T2 : H →L[ℂ] H := T ^ 2
  have hT2_norm : ‖T2‖ < 1 := by
    calc ‖T ^ 2‖ ≤ ‖T‖ ^ 2 := norm_pow_le' T (by norm_num)
      _ < 1 ^ 2 := sq_lt_sq' (by linarith [norm_nonneg T]) hT_norm
      _ = 1 := one_pow 2
  have h_sum_norm : Summable (fun n : ℕ => |sqrtOneSubCoeff n| * ‖T2‖ ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg T2) hT2_norm)
    calc |sqrtOneSubCoeff n| * ‖T2‖ ^ n ≤ 1 * ‖T2‖ ^ n :=
          mul_le_mul_of_nonneg_right (abs_sqrtOneSubCoeff_le_one n) (pow_nonneg (norm_nonneg _) _)
      _ = ‖T2‖ ^ n := one_mul _
  have h_sum_R_norm : Summable (fun n : ℕ => ‖(sqrtOneSubCoeff n : ℂ) • T2 ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h_sum_norm
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases n with _ | n
    · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' T2 (Nat.succ_pos n)
  have h_sum_R : Summable (fun n : ℕ => (sqrtOneSubCoeff n : ℂ) • T2 ^ n) :=
    h_sum_R_norm.of_norm
  let R : H →L[ℂ] H := ∑' n : ℕ, (sqrtOneSubCoeff n : ℂ) • T2 ^ n
  have hR_mem : R ∈ ℳ := by
    have h_lim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n)
        Filter.atTop (nhds R) := h_sum_R.hasSum.tendsto_sum_nat
    refine hℳ_closed.mem_of_tendsto h_lim (Filter.Eventually.of_forall fun N => ?_)
    exact ℳ.sum_mem fun n _ => ℳ.smul_mem (ℳ.pow_mem (ℳ.pow_mem hT 2) n) _
  have hR_sa : IsSelfAdjoint R := by
    have hT2_sa : IsSelfAdjoint T2 := by
      dsimp only [T2]
      rw [IsSelfAdjoint, sq, star_mul, hT_sa.star_eq]
    have h_term_sa : ∀ n : ℕ, IsSelfAdjoint ((sqrtOneSubCoeff n : ℂ) • T2 ^ n) := fun n => by
      rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, star_pow, hT2_sa.star_eq]
    have h_lim_star : Filter.Tendsto
        (fun N : ℕ => star (∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n))
        Filter.atTop (nhds (star R)) :=
      (continuous_star.continuousAt.tendsto.comp h_sum_R.hasSum.tendsto_sum_nat)
    have h_eq_N : ∀ N : ℕ,
        star (∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n) =
        ∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n := fun N => by
      rw [star_sum]
      exact Finset.sum_congr rfl fun n _ => (h_term_sa n).star_eq
    simp_rw [h_eq_N] at h_lim_star
    exact tendsto_nhds_unique h_lim_star h_sum_R.hasSum.tendsto_sum_nat
  have hR_sq : R * R = 1 - T2 := by
    have h_cauchy : R * R = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((sqrtOneSubCoeff k : ℂ) • T2 ^ k) * ((sqrtOneSubCoeff (n - k) : ℂ) • T2 ^ (n - k)) := by
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h_sum_R_norm h_sum_R_norm]
      refine tsum_congr fun n => ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h_term : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          ((sqrtOneSubCoeff k : ℂ) • T2 ^ k) * ((sqrtOneSubCoeff (n - k) : ℂ) • T2 ^ (n - k))) =
        (if n = 0 then (1 : H →L[ℂ] H) else if n = 1 then -T2 else 0) := by
      intro n
      have h_eq1 : (∑ k ∈ Finset.range (n + 1),
          ((sqrtOneSubCoeff k : ℂ) • T2 ^ k) * ((sqrtOneSubCoeff (n - k) : ℂ) • T2 ^ (n - k))) =
          ((∑ k ∈ Finset.range (n + 1), sqrtOneSubCoeff k * sqrtOneSubCoeff (n - k) : ℝ) : ℂ) •
            T2 ^ n := by
        rw [Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← pow_add,
          Nat.add_sub_cancel' hkn, smul_smul, Complex.ofReal_mul]
      rw [h_eq1, sqrtOneSubCoeff_sq_sum n]
      rcases n with _ | _ | n
      · simp
      · simp
      · simp
    rw [h_cauchy]
    simp_rw [h_term]
    have h_fin_sum : Summable (fun n : ℕ =>
        if n = 0 then (1 : H →L[ℂ] H) else if n = 1 then -T2 else 0) := by
      refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2]
    rw [tsum_eq_sum (s := {0, 1}) (fun n hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2])]
    simp [sub_eq_add_neg]
  have h_one_sub_R_norm : ‖1 - R‖ < 1 := by
    let r : ℝ := ‖T2‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_lt : r < 1 := hT2_norm
    have h_one_sub_eq : 1 - R =
        ∑' n : ℕ, (-sqrtOneSubCoeff (n + 1) : ℂ) • T2 ^ (n + 1) := by
      have h0 := h_sum_R.tsum_eq_zero_add
      change R = (sqrtOneSubCoeff 0 : ℂ) • T2 ^ 0 +
        ∑' n : ℕ, (sqrtOneSubCoeff (n + 1) : ℂ) • T2 ^ (n + 1) at h0
      rw [sqrtOneSubCoeff, pow_zero, Complex.ofReal_one, one_smul] at h0
      rw [h0, sub_add_eq_sub_sub, sub_self, zero_sub, ← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [← neg_smul, ← Complex.ofReal_neg]
    have h_sum_neg : Summable (fun n : ℕ => (-sqrtOneSubCoeff (n + 1)) * r ^ (n + 1)) := by
      have h := (summable_nat_add_iff 1).mpr h_sum_norm
      refine h.congr fun n => ?_
      have h_neg : sqrtOneSubCoeff (n + 1) < 0 := sqrtOneSubCoeff_neg (Nat.succ_pos n)
      rw [abs_of_neg h_neg]
    have h_norm_le : ‖1 - R‖ ≤ ∑' n : ℕ, (-sqrtOneSubCoeff (n + 1)) * r ^ (n + 1) := by
      rw [h_one_sub_eq]
      have h_sum_R1_norm : Summable (fun n : ℕ =>
          ‖(-sqrtOneSubCoeff (n + 1) : ℂ) • T2 ^ (n + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h_sum_neg
        have h_neg : 0 ≤ -sqrtOneSubCoeff (n + 1) :=
          neg_nonneg.mpr (sqrtOneSubCoeff_neg (Nat.succ_pos n)).le
        rw [norm_smul, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_of_nonneg h_neg]
        exact mul_le_mul_of_nonneg_left (norm_pow_le' T2 (Nat.succ_pos n)) h_neg
      refine (norm_tsum_le_tsum_norm h_sum_R1_norm).trans ?_
      refine h_sum_R1_norm.tsum_le_tsum (fun n => ?_) h_sum_neg
      have h_neg : 0 ≤ -sqrtOneSubCoeff (n + 1) :=
        neg_nonneg.mpr (sqrtOneSubCoeff_neg (Nat.succ_pos n)).le
      rw [norm_smul, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_of_nonneg h_neg]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' T2 (Nat.succ_pos n)) h_neg
    let f : ℝ → ℝ := fun t => ∑' n : ℕ, sqrtOneSubCoeff n * t ^ n
    have hf_sum : ∀ t ∈ Set.Icc (0 : ℝ) r,
        Summable (fun n : ℕ => sqrtOneSubCoeff n * t ^ n) := by
      intro t ht
      refine Summable.of_norm_bounded h_sum_norm fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n) (abs_nonneg _)
    have hf_sq : ∀ t ∈ Set.Icc (0 : ℝ) r, f t * f t = 1 - t := by
      intro t ht
      have h_s := hf_sum t ht
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h_s.norm h_s.norm]
      have h_t : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
          (sqrtOneSubCoeff k * t ^ k) * (sqrtOneSubCoeff (n - k) * t ^ (n - k))) =
          (if n = 0 then (1 : ℝ) else if n = 1 then -t else 0) := by
        intro n
        have h_eq : (∑ k ∈ Finset.range (n + 1),
            (sqrtOneSubCoeff k * t ^ k) * (sqrtOneSubCoeff (n - k) * t ^ (n - k))) =
            (∑ k ∈ Finset.range (n + 1), sqrtOneSubCoeff k * sqrtOneSubCoeff (n - k)) * t ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc (sqrtOneSubCoeff k * t ^ k) * (sqrtOneSubCoeff (n - k) * t ^ (n - k))
              = (sqrtOneSubCoeff k * sqrtOneSubCoeff (n - k)) * (t ^ k * t ^ (n - k)) := by ring
            _ = (sqrtOneSubCoeff k * sqrtOneSubCoeff (n - k)) * t ^ n := by
                rw [← pow_add, Nat.add_sub_cancel' hkn]
        rw [h_eq, sqrtOneSubCoeff_sq_sum n]
        rcases n with _ | _ | n <;> simp
      simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, h_t]
      rw [tsum_eq_sum (s := {0, 1}) (fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2])]
      simp [sub_eq_add_neg]
    have hf_cont : ContinuousOn f (Set.Icc 0 r) := by
      refine continuousOn_tsum (u := fun n => |sqrtOneSubCoeff n| * r ^ n) ?_ h_sum_norm ?_
      · intro n
        exact (continuous_const.mul (continuous_pow n)).continuousOn
      · intro n t ht
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n) (abs_nonneg _)
    have hf_pos : 0 < f r := by
      by_contra h_le
      push Not at h_le
      have hf0 : f 0 = 1 := by
        dsimp only [f]
        rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
        simp [sqrtOneSubCoeff]
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr_nn hf_cont ⟨h_le, by linarith⟩
      have h_sq_c := hf_sq c hc
      rw [hfc, zero_mul] at h_sq_c
      linarith [hc.2]
    have hf_r : f r = 1 - ∑' n : ℕ, (-sqrtOneSubCoeff (n + 1)) * r ^ (n + 1) := by
      dsimp only [f]
      rw [(hf_sum r ⟨hr_nn, le_refl r⟩).tsum_eq_zero_add, pow_zero, sqrtOneSubCoeff, mul_one]
      rw [sub_eq_add_neg, ← tsum_neg]
      congr 2
      ext n
      ring
    linarith
  let W : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • (1 - R)
  have hW_mem : W ∈ ℳ := ℳ.smul_mem (ℳ.sub_mem ℳ.one_mem hR_mem) _
  have hW_norm : ‖W‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hW_sum : Summable (fun n : ℕ => W ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖W‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg W) hW_norm) (fun n => ?_)
    rcases n with _ | n
    · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' W (Nat.succ_pos n)
  let inv1R : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • ∑' n : ℕ, W ^ n
  have h_inv1R_mem : inv1R ∈ ℳ := by
    have h_lim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, W ^ n) Filter.atTop
        (nhds (∑' n : ℕ, W ^ n)) := hW_sum.hasSum.tendsto_sum_nat
    have h_sum_mem : (∑' n : ℕ, W ^ n) ∈ ℳ :=
      hℳ_closed.mem_of_tendsto h_lim (Filter.Eventually.of_forall fun N =>
        ℳ.sum_mem fun n _ => ℳ.pow_mem hW_mem n)
    exact ℳ.smul_mem h_sum_mem _
  have h_one_sub_W : 1 - W = ((1 / 2 : ℝ) : ℂ) • (1 + R) := by
    dsimp only [W]
    rw [smul_sub, ← sub_add]
    ext x
    change x - ((1 / 2 : ℝ) : ℂ) • x + ((1 / 2 : ℝ) : ℂ) • R x =
      ((1 / 2 : ℝ) : ℂ) • (x + R x)
    rw [smul_add]
    module
  have hW_succ : Summable (fun n : ℕ => W ^ (n + 1)) := (summable_nat_add_iff 1).mpr hW_sum
  have hW_tel : (∑' n : ℕ, W ^ n) - (∑' n : ℕ, W ^ (n + 1)) = 1 := by
    rw [hW_sum.tsum_eq_zero_add, pow_zero]; abel
  have h_inv1R_left : (1 + R) * inv1R = 1 := by
    have h_mul : (1 - W) * (∑' n : ℕ, W ^ n) = 1 := by
      have h_m : (1 - W) * (∑' n : ℕ, W ^ n) = ∑' n : ℕ, (1 - W) * W ^ n :=
        (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (1 - W)).map_tsum hW_sum
      have h_t : (fun n : ℕ => (1 - W) * W ^ n) = (fun n : ℕ => W ^ n - W ^ (n + 1)) := by
        ext n; rw [sub_mul, one_mul, ← pow_succ']
      rw [h_m, h_t, hW_sum.tsum_sub hW_succ, hW_tel]
    calc (1 + R) * inv1R = (((1 / 2 : ℝ) : ℂ) • (1 + R)) * (∑' n : ℕ, W ^ n) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (1 - W) * (∑' n : ℕ, W ^ n) := by rw [← h_one_sub_W]
      _ = 1 := h_mul
  have h_inv1R_right : inv1R * (1 + R) = 1 := by
    have h_mul : (∑' n : ℕ, W ^ n) * (1 - W) = 1 := by
      have h_m : (∑' n : ℕ, W ^ n) * (1 - W) = ∑' n : ℕ, W ^ n * (1 - W) :=
        ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (1 - W)).map_tsum hW_sum
      have h_t : (fun n : ℕ => W ^ n * (1 - W)) = (fun n : ℕ => W ^ n - W ^ (n + 1)) := by
        ext n; rw [mul_sub, mul_one, ← pow_succ]
      rw [h_m, h_t, hW_sum.tsum_sub hW_succ, hW_tel]
    calc inv1R * (1 + R) = (∑' n : ℕ, W ^ n) * (((1 / 2 : ℝ) : ℂ) • (1 + R)) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (∑' n : ℕ, W ^ n) * (1 - W) := by rw [← h_one_sub_W]
      _ = 1 := h_mul
  have h_comm_TR : Commute T R := by
    rw [Commute, SemiconjBy]
    have h_lim1 : Filter.Tendsto (fun N : ℕ => T * ∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n)
        Filter.atTop (nhds (T * R)) :=
      ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H) T).continuous.continuousAt.tendsto.comp
        h_sum_R.hasSum.tendsto_sum_nat)
    have h_lim2 : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n) * T)
        Filter.atTop (nhds (R * T)) :=
      (((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip T).continuous.continuousAt.tendsto.comp
        h_sum_R.hasSum.tendsto_sum_nat)
    have h_eq : ∀ N : ℕ,
        T * ∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n =
        (∑ n ∈ Finset.range N, (sqrtOneSubCoeff n : ℂ) • T2 ^ n) * T := by
      intro N
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1
      dsimp only [T2]
      rw [← pow_mul, ← pow_succ', ← pow_succ]
    simp_rw [h_eq] at h_lim1
    exact tendsto_nhds_unique h_lim1 h_lim2
  have h_comm_T_inv1R : Commute T inv1R := by
    have hc : Commute T (1 + R) := by
      rw [Commute, SemiconjBy, mul_add, add_mul, mul_one, one_mul, h_comm_TR.eq]
    rw [Commute, SemiconjBy]
    calc T * inv1R = (inv1R * (1 + R)) * T * inv1R := by rw [h_inv1R_right, one_mul]
      _ = inv1R * (T * (1 + R)) * inv1R := by rw [hc.eq]; noncomm_ring
      _ = inv1R * T * ((1 + R) * inv1R) := by noncomm_ring
      _ = inv1R * T := by rw [h_inv1R_left, mul_one]
  have h_inv1R_sa : IsSelfAdjoint inv1R := by
    have h1R_sa : IsSelfAdjoint (1 + R) := by
      rw [IsSelfAdjoint, star_add, star_one, hR_sa.star_eq]
    have h_mul1 : star inv1R * (1 + R) = 1 := by
      have := congrArg star h_inv1R_left
      rw [star_mul, star_one, h1R_sa.star_eq] at this
      exact this
    calc star inv1R = star inv1R * ((1 + R) * inv1R) := by rw [h_inv1R_left, mul_one]
      _ = (star inv1R * (1 + R)) * inv1R := by rw [mul_assoc]
      _ = inv1R := by rw [h_mul1, one_mul]
  let S : H →L[ℂ] H := T * inv1R
  have hS_mem : S ∈ ℳ := ℳ.mul_mem hT h_inv1R_mem
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, star_mul, hT_sa.star_eq, h_inv1R_sa.star_eq, ← h_comm_T_inv1R.eq]
  refine ⟨S, hS_mem, hS_sa, ?_⟩
  have hS_mul_1R : S * (1 + R) = T := by
    dsimp only [S]; rw [mul_assoc, h_inv1R_right, mul_one]
  have hS2_mul_1R2 : (1 + S ^ 2) * (1 + R) ^ 2 = (2 : ℂ) • (1 + R) := by
    have h_comm_S_1R : Commute S (1 + R) := by
      rw [Commute, SemiconjBy, hS_mul_1R]
      dsimp only [S]
      rw [h_comm_T_inv1R.eq, ← mul_assoc, h_inv1R_left, one_mul]
    have hS2 : S ^ 2 * (1 + R) ^ 2 = T ^ 2 := by
      calc S ^ 2 * (1 + R) ^ 2 = (S * (1 + R)) ^ 2 := by
              rw [sq, sq, sq]
              calc S * S * ((1 + R) * (1 + R))
                  = S * (S * (1 + R)) * (1 + R) := by noncomm_ring
                _ = S * ((1 + R) * S) * (1 + R) := by rw [h_comm_S_1R.eq]
                _ = (S * (1 + R)) * (S * (1 + R)) := by noncomm_ring
        _ = T ^ 2 := by rw [hS_mul_1R]
    rw [add_mul, one_mul, hS2]
    have h1R_sq : (1 + R) ^ 2 = 1 + (2 : ℂ) • R + R * R := by
      rw [sq, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, ← add_assoc, add_assoc 1 R R,
        ← two_smul ℂ R]
    rw [h1R_sq, hR_sq]
    change 1 + (2 : ℂ) • R + (1 - T ^ 2) + T ^ 2 = (2 : ℂ) • (1 + R)
    rw [smul_add]
    module
  have h_1S2_left : (1 + S ^ 2) * (((1 / 2 : ℝ) : ℂ) • (1 + R)) = 1 := by
    have h1 : (1 + S ^ 2) * (1 + R) = (2 : ℂ) • 1 := by
      calc (1 + S ^ 2) * (1 + R)
          = (1 + S ^ 2) * (1 + R) * ((1 + R) * inv1R) := by rw [h_inv1R_left, mul_one]
        _ = ((1 + S ^ 2) * (1 + R) ^ 2) * inv1R := by rw [sq]; noncomm_ring
        _ = ((2 : ℂ) • (1 + R)) * inv1R := by rw [hS2_mul_1R2]
        _ = (2 : ℂ) • 1 := by rw [Algebra.smul_mul_assoc, h_inv1R_left]
    rw [Algebra.mul_smul_comm, h1, smul_smul]
    norm_num
  have h_1S2_right : (((1 / 2 : ℝ) : ℂ) • (1 + R)) * (1 + S ^ 2) = 1 := by
    have h_comm_S2_1R : Commute (1 + S ^ 2) (1 + R) := by
      have hc : Commute S (1 + R) := by
        rw [Commute, SemiconjBy, hS_mul_1R]
        dsimp only [S]
        rw [h_comm_T_inv1R.eq, ← mul_assoc, h_inv1R_left, one_mul]
      rw [Commute, SemiconjBy, add_mul, mul_add, mul_one, one_mul, (hc.pow_left 2).eq]
      rw [mul_add, mul_one, add_assoc]
    rw [Algebra.smul_mul_assoc, ← h_comm_S2_1R.eq, ← Algebra.mul_smul_comm]
    exact h_1S2_left
  let uS : (H →L[ℂ] H)ˣ :=
    ⟨1 + S ^ 2, ((1 / 2 : ℝ) : ℂ) • (1 + R), h_1S2_left, h_1S2_right⟩
  have h_invS : Ring.inverse (1 + S ^ 2) = ((1 / 2 : ℝ) : ℂ) • (1 + R) :=
    Ring.inverse_unit uS
  rw [h_invS, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  norm_num
  exact hS_mul_1R

/-- **Kaplansky density theorem (self-adjoint unit ball)**: if `𝒜 ≤ ℳ` are norm-closed
`*-subalgebras` of `B(H)` (`H →L[ℂ] H`) and `𝒜` is SOT-dense in `ℳ`, then the closed unit ball
of `𝒜_sa` is SOT-dense in the closed unit ball of `ℳ_sa`. -/
theorem kaplansky_selfAdjoint_ball_sot_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (𝒜 ℳ : StarSubalgebra ℂ (H →L[ℂ] H))
    (h𝒜_closed : IsClosed (𝒜 : Set (H →L[ℂ] H))) (hℳ_closed : IsClosed (ℳ : Set (H →L[ℂ] H)))
    (h_sot : ∀ T ∈ ℳ, ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ A ∈ 𝒜, ∀ x ∈ s, ‖(A - T) x‖ < ε) :
    ∀ T ∈ ℳ, IsSelfAdjoint T → ‖T‖ ≤ 1 → ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ A ∈ 𝒜, IsSelfAdjoint A ∧ ‖A‖ ≤ 1 ∧ ∀ x ∈ s, ‖(A - T) x‖ < ε := by
  classical
  intro T hT hT_sa hT_norm s ε hε
  let M : ℝ := ∑ x ∈ s, ‖x‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ : ℝ := min (1 / 2) (ε / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (2 * (M + 1)) := min_le_right _ _
  let T' : H →L[ℂ] H := ((1 - δ : ℝ) : ℂ) • T
  have hT'_mem : T' ∈ ℳ := ℳ.smul_mem hT _
  have hT'_sa : IsSelfAdjoint T' := by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, Complex.conj_ofReal, hT_sa.star_eq]
  have hT'_norm : ‖T'‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc (1 - δ) * ‖T‖ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left hT_norm (by linarith)
      _ = 1 - δ := mul_one _
      _ < 1 := by linarith
  have hT'_diff : ∀ x ∈ s, ‖(T' - T) x‖ < ε / 2 := by
    intro x hx
    have hx_le : ‖x‖ ≤ M := Finset.single_le_sum (fun y _ => norm_nonneg y) hx
    have h_eq : (T' - T) x = (-δ : ℂ) • T x := by
      change ((1 - δ : ℝ) : ℂ) • T x - T x = (-δ : ℂ) • T x
      nth_rw 2 [← one_smul ℂ (T x)]
      rw [← sub_smul, Complex.ofReal_sub, Complex.ofReal_one]
      congr 1
      ring
    rw [h_eq, norm_smul, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hδ_pos.le]
    calc δ * ‖T x‖ ≤ δ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) hδ_pos.le
      _ ≤ δ * (1 * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg x)) hδ_pos.le
      _ = δ * ‖x‖ := by rw [one_mul]
      _ ≤ δ * M := mul_le_mul_of_nonneg_left hx_le hδ_pos.le
      _ ≤ (ε / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hδ_le_eps hM_nn
      _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  obtain ⟨S, hS_mem, hS_sa, hS_eq⟩ :=
    cayleyContraction_surjective_unitBall ℳ hℳ_closed hT'_mem hT'_sa hT'_norm
  let RS : H →L[ℂ] H := Ring.inverse (1 + S ^ 2)
  let s' : Finset H := s.image (fun x => RS x) ∪ s.image (fun x => S (RS x))
  obtain ⟨A₀, hA₀_mem, hA₀_sa, hA₀_sot⟩ :=
    kaplansky_selfAdjoint_sot_dense 𝒜 ℳ h_sot S hS_mem hS_sa s' (ε / 6) (by positivity)
  let A : H →L[ℂ] H := (2 : ℂ) • A₀ * Ring.inverse (1 + A₀ ^ 2)
  have hA_inv_mem : Ring.inverse (1 + A₀ ^ 2) ∈ 𝒜 :=
    (invOneAddSq_isUnit_and_mem 𝒜 h𝒜_closed hA₀_mem hA₀_sa).2
  have hA_mem : A ∈ 𝒜 := 𝒜.mul_mem (𝒜.smul_mem hA₀_mem _) hA_inv_mem
  obtain ⟨_, hA_norm, hA_sa⟩ := cayleyContraction_prop hA₀_sa
  refine ⟨A, hA_mem, hA_sa, hA_norm, fun x hx => ?_⟩
  have h1 : ‖(A₀ - S) (RS x)‖ < ε / 6 :=
    hA₀_sot (RS x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have h2 : ‖(A₀ - S) (S (RS x))‖ < ε / 6 :=
    hA₀_sot (S (RS x)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have h_cayley_lt : ‖(A - T') x‖ < ε / 2 := by
    have h_bound := cayleyContraction_sot_bound hA₀_sa hS_sa x
    rw [hS_eq] at h_bound
    exact lt_of_le_of_lt h_bound (by linarith)
  have h_tri : (A - T) x = (A - T') x + (T' - T) x := by
    change A x - T x = (A x - T' x) + (T' x - T x)
    abel
  rw [h_tri]
  exact (norm_add_le _ _).trans_lt (by linarith [h_cayley_lt, hT'_diff x hx])

private lemma prod_lp_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : WithLp 2 (H × H)) : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
  have h_c : (‖p‖ ^ 2 : ℂ) = ⟪p, p⟫ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p).symm
  rw [WithLp.prod_inner_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_c
  have h_re := congrArg Complex.re h_c
  simp [sq] at h_re
  simpa [sq] using h_re

private lemma prod_lp_fst_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : WithLp 2 (H × H)) : ‖p.ofLp.1‖ ≤ ‖p‖ := by
  have h : ‖p.ofLp.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [prod_lp_norm_sq]; linarith [sq_nonneg ‖p.ofLp.2‖]
  exact le_of_sq_le_sq h (norm_nonneg p)

private lemma prod_lp_snd_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : WithLp 2 (H × H)) : ‖p.ofLp.2‖ ≤ ‖p‖ := by
  have h : ‖p.ofLp.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [prod_lp_norm_sq]; linarith [sq_nonneg ‖p.ofLp.1‖]
  exact le_of_sq_le_sq h (norm_nonneg p)

private lemma prod_lp_norm_le_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : ‖WithLp.toLp 2 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have h : ‖WithLp.toLp 2 (u, v)‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [prod_lp_norm_sq]
    nlinarith [norm_nonneg u, norm_nonneg v]
  exact le_of_sq_le_sq h (add_nonneg (norm_nonneg u) (norm_nonneg v))

private noncomputable def blockOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b c d : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (a p.ofLp.1 + b p.ofLp.2, c p.ofLp.1 + d p.ofLp.2)
      map_add' := fun p q => by
        apply WithLp.ofLp_injective
        ext <;> simp [map_add] <;> abel
      map_smul' := fun r p => by
        apply WithLp.ofLp_injective
        ext <;> simp [map_smul, smul_add] }
    (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖)
    (fun p => by
      calc ‖WithLp.toLp 2 (a p.ofLp.1 + b p.ofLp.2, c p.ofLp.1 + d p.ofLp.2)‖
          ≤ ‖a p.ofLp.1 + b p.ofLp.2‖ + ‖c p.ofLp.1 + d p.ofLp.2‖ := prod_lp_norm_le_add _ _
        _ ≤ (‖a p.ofLp.1‖ + ‖b p.ofLp.2‖) + (‖c p.ofLp.1‖ + ‖d p.ofLp.2‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ (‖a‖ * ‖p‖ + ‖b‖ * ‖p‖) + (‖c‖ * ‖p‖ + ‖d‖ * ‖p‖) := by
            gcongr
            · exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (prod_lp_fst_norm_le p) (norm_nonneg _))
            · exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_left (prod_lp_snd_norm_le p) (norm_nonneg _))
            · exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (prod_lp_fst_norm_le p) (norm_nonneg _))
            · exact (d.le_opNorm _).trans (mul_le_mul_of_nonneg_left (prod_lp_snd_norm_le p) (norm_nonneg _))
        _ = (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * ‖p‖ := by ring)

private lemma star_blockOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a b c d : H →L[ℂ] H) :
    star (blockOp a b c d) = blockOp (star a) (star c) (star b) (star d) := by
  refine ContinuousLinearMap.ext fun p => ext_inner_right ℂ fun q => ?_
  change ⟪(ContinuousLinearMap.adjoint (blockOp a b c d)) p, q⟫ = ⟪blockOp (star a) (star c) (star b) (star d) p, q⟫
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have h_op1 : blockOp a b c d q =
      WithLp.toLp 2 (a q.ofLp.1 + b q.ofLp.2, c q.ofLp.1 + d q.ofLp.2) := rfl
  have h_op2 : blockOp (star a) (star c) (star b) (star d) p =
      WithLp.toLp 2 ((star a) p.ofLp.1 + (star c) p.ofLp.2,
        (star b) p.ofLp.1 + (star d) p.ofLp.2) := rfl
  rw [h_op1, h_op2]
  simp only [inner_add_right, inner_add_left]
  have ha := ContinuousLinearMap.adjoint_inner_left a q.ofLp.1 p.ofLp.1
  have hb := ContinuousLinearMap.adjoint_inner_left b q.ofLp.2 p.ofLp.1
  have hc := ContinuousLinearMap.adjoint_inner_left c q.ofLp.1 p.ofLp.2
  have hd := ContinuousLinearMap.adjoint_inner_left d q.ofLp.2 p.ofLp.2
  change ⟪(star a) p.ofLp.1, q.ofLp.1⟫ = ⟪p.ofLp.1, a q.ofLp.1⟫ at ha
  change ⟪(star b) p.ofLp.1, q.ofLp.2⟫ = ⟪p.ofLp.1, b q.ofLp.2⟫ at hb
  change ⟪(star c) p.ofLp.2, q.ofLp.1⟫ = ⟪p.ofLp.2, c q.ofLp.1⟫ at hc
  change ⟪(star d) p.ofLp.2, q.ofLp.2⟫ = ⟪p.ofLp.2, d q.ofLp.2⟫ at hd
  rw [← ha, ← hb, ← hc, ← hd]
  ring

/-- **Kaplansky density theorem**: if `𝒜 ≤ ℳ` are norm-closed `*-subalgebras` of `B(H)`
(`H →L[ℂ] H`) and `𝒜` is dense in `ℳ` in the strong operator topology (SOT), then the closed unit
ball of `𝒜` is SOT-dense in the closed unit ball of `ℳ`. -/
theorem kaplansky_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (𝒜 ℳ : StarSubalgebra ℂ (H →L[ℂ] H))
    (h𝒜_closed : IsClosed (𝒜 : Set (H →L[ℂ] H))) (hℳ_closed : IsClosed (ℳ : Set (H →L[ℂ] H)))
    (h_sot : ∀ T ∈ ℳ, ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ A ∈ 𝒜, ∀ x ∈ s, ‖(A - T) x‖ < ε) :
    ∀ T ∈ ℳ, ‖T‖ ≤ 1 → ∀ (s : Finset H) (ε : ℝ), 0 < ε →
      ∃ A ∈ 𝒜, ‖A‖ ≤ 1 ∧ ∀ x ∈ s, ‖(A - T) x‖ < ε := by
  classical
  intro T hT hT_norm s ε hε
  let H₂ := WithLp 2 (H × H)
  let inl : H →L[ℂ] H₂ :=
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (x, 0)
        map_add' := fun x y => by apply WithLp.ofLp_injective; rw [WithLp.ofLp_add]; simp
        map_smul' := fun r x => by apply WithLp.ofLp_injective; rw [WithLp.ofLp_smul]; simp }
      1
      (fun x => by
        rw [one_mul]
        have h : ‖WithLp.toLp 2 (x, (0 : H))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [prod_lp_norm_sq]; simp
        exact le_of_sq_le_sq h.le (norm_nonneg x))
  let inr : H →L[ℂ] H₂ :=
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (0, x)
        map_add' := fun x y => by apply WithLp.ofLp_injective; rw [WithLp.ofLp_add]; simp
        map_smul' := fun r x => by apply WithLp.ofLp_injective; rw [WithLp.ofLp_smul]; simp }
      1
      (fun x => by
        rw [one_mul]
        have h : ‖WithLp.toLp 2 ((0 : H), x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [prod_lp_norm_sq]; simp
        exact le_of_sq_le_sq h.le (norm_nonneg x))
  let fst : H₂ →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun p => p.ofLp.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun p => by rw [one_mul]; exact prod_lp_fst_norm_le p)
  let snd : H₂ →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun p => p.ofLp.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun p => by rw [one_mul]; exact prod_lp_snd_norm_le p)
  let mkAlg : ∀ (ℬ : StarSubalgebra ℂ (H →L[ℂ] H)), IsClosed (ℬ : Set (H →L[ℂ] H)) →
      StarSubalgebra ℂ (H₂ →L[ℂ] H₂) :=
    fun ℬ _ =>
    { carrier := { M | fst ∘L M ∘L inl ∈ ℬ ∧ fst ∘L M ∘L inr ∈ ℬ ∧
        snd ∘L M ∘L inl ∈ ℬ ∧ snd ∘L M ∘L inr ∈ ℬ }
      zero_mem' := by simp
      one_mem' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h : fst ∘L (1 : H₂ →L[ℂ] H₂) ∘L inl = 1 := by ext x; rfl
          rw [h]; exact ℬ.one_mem
        · have h : fst ∘L (1 : H₂ →L[ℂ] H₂) ∘L inr = 0 := by ext x; rfl
          rw [h]; exact ℬ.zero_mem
        · have h : snd ∘L (1 : H₂ →L[ℂ] H₂) ∘L inl = 0 := by ext x; rfl
          rw [h]; exact ℬ.zero_mem
        · have h : snd ∘L (1 : H₂ →L[ℂ] H₂) ∘L inr = 1 := by ext x; rfl
          rw [h]; exact ℬ.one_mem
      add_mem' := fun {M N} hM hN => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h_eq : fst ∘L (M + N) ∘L inl = fst ∘L M ∘L inl + fst ∘L N ∘L inl := by
            ext x; simp
          rw [h_eq]; exact ℬ.add_mem hM.1 hN.1
        · have h_eq : fst ∘L (M + N) ∘L inr = fst ∘L M ∘L inr + fst ∘L N ∘L inr := by
            ext x; simp
          rw [h_eq]; exact ℬ.add_mem hM.2.1 hN.2.1
        · have h_eq : snd ∘L (M + N) ∘L inl = snd ∘L M ∘L inl + snd ∘L N ∘L inl := by
            ext x; simp
          rw [h_eq]; exact ℬ.add_mem hM.2.2.1 hN.2.2.1
        · have h_eq : snd ∘L (M + N) ∘L inr = snd ∘L M ∘L inr + snd ∘L N ∘L inr := by
            ext x; simp
          rw [h_eq]; exact ℬ.add_mem hM.2.2.2 hN.2.2.2
      mul_mem' := fun {M N} hM hN => by
        have h_eq : ∀ p : H₂, p = inl (fst p) + inr (snd p) := fun p => by
          apply WithLp.ofLp_injective
          rw [WithLp.ofLp_add]
          ext <;> simp [inl, inr, fst, snd]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h : fst ∘L (M * N) ∘L inl =
              (fst ∘L M ∘L inl) * (fst ∘L N ∘L inl) + (fst ∘L M ∘L inr) * (snd ∘L N ∘L inl) := by
            ext x
            change fst (M (N (inl x))) = fst (M (inl (fst (N (inl x))))) + fst (M (inr (snd (N (inl x)))))
            nth_rw 1 [h_eq (N (inl x)), map_add, map_add]
          rw [h]; exact ℬ.add_mem (ℬ.mul_mem hM.1 hN.1) (ℬ.mul_mem hM.2.1 hN.2.2.1)
        · have h : fst ∘L (M * N) ∘L inr =
              (fst ∘L M ∘L inl) * (fst ∘L N ∘L inr) + (fst ∘L M ∘L inr) * (snd ∘L N ∘L inr) := by
            ext x
            change fst (M (N (inr x))) = fst (M (inl (fst (N (inr x))))) + fst (M (inr (snd (N (inr x)))))
            nth_rw 1 [h_eq (N (inr x)), map_add, map_add]
          rw [h]; exact ℬ.add_mem (ℬ.mul_mem hM.1 hN.2.1) (ℬ.mul_mem hM.2.1 hN.2.2.2)
        · have h : snd ∘L (M * N) ∘L inl =
              (snd ∘L M ∘L inl) * (fst ∘L N ∘L inl) + (snd ∘L M ∘L inr) * (snd ∘L N ∘L inl) := by
            ext x
            change snd (M (N (inl x))) = snd (M (inl (fst (N (inl x))))) + snd (M (inr (snd (N (inl x)))))
            nth_rw 1 [h_eq (N (inl x)), map_add, map_add]
          rw [h]; exact ℬ.add_mem (ℬ.mul_mem hM.2.2.1 hN.1) (ℬ.mul_mem hM.2.2.2 hN.2.2.1)
        · have h : snd ∘L (M * N) ∘L inr =
              (snd ∘L M ∘L inl) * (fst ∘L N ∘L inr) + (snd ∘L M ∘L inr) * (snd ∘L N ∘L inr) := by
            ext x
            change snd (M (N (inr x))) = snd (M (inl (fst (N (inr x))))) + snd (M (inr (snd (N (inr x)))))
            nth_rw 1 [h_eq (N (inr x)), map_add, map_add]
          rw [h]; exact ℬ.add_mem (ℬ.mul_mem hM.2.2.1 hN.2.1) (ℬ.mul_mem hM.2.2.2 hN.2.2.2)
      algebraMap_mem' := fun c => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · convert ℬ.algebraMap_mem c; ext x; rfl
        · have h0 : fst ∘L algebraMap ℂ (H₂ →L[ℂ] H₂) c ∘L inr = 0 := by
            ext x; simp [Algebra.algebraMap_eq_smul_one, inr, fst]
          rw [h0]; exact ℬ.zero_mem
        · have h0 : snd ∘L algebraMap ℂ (H₂ →L[ℂ] H₂) c ∘L inl = 0 := by
            ext x; simp [Algebra.algebraMap_eq_smul_one, inl, snd]
          rw [h0]; exact ℬ.zero_mem
        · convert ℬ.algebraMap_mem c; ext x; rfl
      star_mem' := fun {M} hM => by
        have hM_eq : M = blockOp (fst ∘L M ∘L inl) (fst ∘L M ∘L inr)
            (snd ∘L M ∘L inl) (snd ∘L M ∘L inr) := by
          ext p
          have hp : p = inl p.ofLp.1 + inr p.ofLp.2 := by
            apply WithLp.ofLp_injective
            rw [WithLp.ofLp_add]
            ext <;> simp [inl, inr]
          conv_lhs => rw [hp, map_add]
          rfl
        rw [hM_eq, star_blockOp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · convert (star_mem hM.1 : star (fst ∘L M ∘L inl) ∈ ℬ); ext x; simp [blockOp, inl, fst]
        · convert (star_mem hM.2.2.1 : star (snd ∘L M ∘L inl) ∈ ℬ); ext x; simp [blockOp, inr, fst]
        · convert (star_mem hM.2.1 : star (fst ∘L M ∘L inr) ∈ ℬ); ext x; simp [blockOp, inl, snd]
        · convert (star_mem hM.2.2.2 : star (snd ∘L M ∘L inr) ∈ ℬ); ext x; simp [blockOp, inr, snd] }
  let 𝒜₂ := mkAlg 𝒜 h𝒜_closed
  let ℳ₂ := mkAlg ℳ hℳ_closed
  have h_mk_closed : ∀ (ℬ : StarSubalgebra ℂ (H →L[ℂ] H)) (hℬ : IsClosed (ℬ : Set (H →L[ℂ] H))),
      IsClosed (mkAlg ℬ hℬ : Set (H₂ →L[ℂ] H₂)) := by
    intro ℬ hℬ
    have hc : ∀ (L : H₂ →L[ℂ] H) (R : H →L[ℂ] H₂),
        Continuous (fun M : H₂ →L[ℂ] H₂ => L ∘L M ∘L R) := fun L R =>
      (ContinuousLinearMap.compL ℂ H H₂ H L).continuous.comp
        ((ContinuousLinearMap.compL ℂ H H₂ H₂).flip R |>.continuous)
    exact (hℬ.preimage (hc fst inl)).inter ((hℬ.preimage (hc fst inr)).inter
      ((hℬ.preimage (hc snd inl)).inter (hℬ.preimage (hc snd inr))))
  have h𝒜₂_closed : IsClosed (𝒜₂ : Set (H₂ →L[ℂ] H₂)) := h_mk_closed 𝒜 h𝒜_closed
  have hℳ₂_closed : IsClosed (ℳ₂ : Set (H₂ →L[ℂ] H₂)) := h_mk_closed ℳ hℳ_closed
  have h_sot₂ : ∀ M ∈ ℳ₂, ∀ (s₂ : Finset H₂) (ε₂ : ℝ), 0 < ε₂ →
      ∃ A₂ ∈ 𝒜₂, ∀ p ∈ s₂, ‖(A₂ - M) p‖ < ε₂ := by
    intro M hM s₂ ε₂ hε₂
    let s₁ : Finset H := s₂.image (fun p => p.ofLp.1) ∪ s₂.image (fun p => p.ofLp.2)
    obtain ⟨a, ha, ha_sot⟩ := h_sot (fst ∘L M ∘L inl) hM.1 s₁ (ε₂ / 4) (by positivity)
    obtain ⟨b, hb, hb_sot⟩ := h_sot (fst ∘L M ∘L inr) hM.2.1 s₁ (ε₂ / 4) (by positivity)
    obtain ⟨c, hc, hc_sot⟩ := h_sot (snd ∘L M ∘L inl) hM.2.2.1 s₁ (ε₂ / 4) (by positivity)
    obtain ⟨d, hd, hd_sot⟩ := h_sot (snd ∘L M ∘L inr) hM.2.2.2 s₁ (ε₂ / 4) (by positivity)
    refine ⟨blockOp a b c d, ⟨?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
    · convert ha; ext x; simp [blockOp, inl, fst]
    · convert hb; ext x; simp [blockOp, inr, fst]
    · convert hc; ext x; simp [blockOp, inl, snd]
    · convert hd; ext x; simp [blockOp, inr, snd]
    · have hp1 : p.ofLp.1 ∈ s₁ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      have hp2 : p.ofLp.2 ∈ s₁ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
      have hM_eq : M = blockOp (fst ∘L M ∘L inl) (fst ∘L M ∘L inr)
          (snd ∘L M ∘L inl) (snd ∘L M ∘L inr) := by
        ext q
        have hq : q = inl q.ofLp.1 + inr q.ofLp.2 := by
          apply WithLp.ofLp_injective
          rw [WithLp.ofLp_add]
          ext <;> simp [inl, inr]
        conv_lhs => rw [hq, map_add]
        rfl
      have h_diff_eq : (blockOp a b c d - M) p = WithLp.toLp 2
          ((a - fst ∘L M ∘L inl) p.ofLp.1 + (b - fst ∘L M ∘L inr) p.ofLp.2,
           (c - snd ∘L M ∘L inl) p.ofLp.1 + (d - snd ∘L M ∘L inr) p.ofLp.2) := by
        nth_rw 1 [hM_eq]
        apply WithLp.ofLp_injective
        change ((blockOp a b c d) p -
          (blockOp (fst ∘L M ∘L inl) (fst ∘L M ∘L inr)
            (snd ∘L M ∘L inl) (snd ∘L M ∘L inr)) p).ofLp = _
        rw [WithLp.ofLp_sub]
        ext <;> simp [blockOp] <;> abel
      rw [h_diff_eq]
      calc ‖WithLp.toLp 2
            ((a - fst ∘L M ∘L inl) p.ofLp.1 + (b - fst ∘L M ∘L inr) p.ofLp.2,
             (c - snd ∘L M ∘L inl) p.ofLp.1 + (d - snd ∘L M ∘L inr) p.ofLp.2)‖
          ≤ ‖(a - fst ∘L M ∘L inl) p.ofLp.1 + (b - fst ∘L M ∘L inr) p.ofLp.2‖ +
            ‖(c - snd ∘L M ∘L inl) p.ofLp.1 + (d - snd ∘L M ∘L inr) p.ofLp.2‖ :=
            prod_lp_norm_le_add _ _
        _ ≤ (‖(a - fst ∘L M ∘L inl) p.ofLp.1‖ + ‖(b - fst ∘L M ∘L inr) p.ofLp.2‖) +
            (‖(c - snd ∘L M ∘L inl) p.ofLp.1‖ + ‖(d - snd ∘L M ∘L inr) p.ofLp.2‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ < (ε₂ / 4 + ε₂ / 4) + (ε₂ / 4 + ε₂ / 4) := by
            gcongr
            · exact ha_sot _ hp1
            · exact hb_sot _ hp2
            · exact hc_sot _ hp1
            · exact hd_sot _ hp2
        _ = ε₂ := by ring
  let T_tilde : H₂ →L[ℂ] H₂ := blockOp 0 T (star T) 0
  have hT_tilde_mem : T_tilde ∈ ℳ₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : fst ∘L T_tilde ∘L inl = 0 := by ext x; simp [T_tilde, blockOp, inl, fst]
      rw [h0]; exact ℳ.zero_mem
    · convert hT; ext x; simp [T_tilde, blockOp, inr, fst]
    · convert (star_mem hT : star T ∈ ℳ); ext x; simp [T_tilde, blockOp, inl, snd]
    · have h0 : snd ∘L T_tilde ∘L inr = 0 := by ext x; simp [T_tilde, blockOp, inr, snd]
      rw [h0]; exact ℳ.zero_mem
  have hT_tilde_sa : IsSelfAdjoint T_tilde := by
    dsimp only [T_tilde]
    rw [IsSelfAdjoint, star_blockOp, star_zero, star_star]
  have hT_tilde_norm : ‖T_tilde‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    have h_sq : ‖T_tilde p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      dsimp only [T_tilde]
      have h_eq : blockOp 0 T (star T) 0 p = WithLp.toLp 2 (T p.ofLp.2, (star T) p.ofLp.1) := by
        apply WithLp.ofLp_injective
        ext <;> simp [blockOp]
      rw [h_eq, prod_lp_norm_sq, prod_lp_norm_sq]
      have h1 : ‖T p.ofLp.2‖ ≤ ‖p.ofLp.2‖ :=
        (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)).trans (one_mul _).le)
      have h2 : ‖(star T) p.ofLp.1‖ ≤ ‖p.ofLp.1‖ := by
        have h_st : ‖star T‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
          rw [one_mul]
          by_cases hx : (star T) x = 0
          · simp [hx]
          have h_pos : 0 < ‖(star T) x‖ := norm_pos_iff.mpr hx
          have h_sq_st : ‖(star T) x‖ ^ 2 ≤ ‖x‖ * ‖(star T) x‖ := by
            have h_in : ⟪(star T) x, (star T) x⟫ = ⟪x, T ((star T) x)⟫ :=
              ContinuousLinearMap.adjoint_inner_left T ((star T) x) x
            have h_le : ‖(star T) x‖ ^ 2 ≤ ‖x‖ * ‖T ((star T) x)‖ := by
              have h_n := congrArg (‖·‖) h_in
              rw [inner_self_eq_norm_sq_to_K, norm_pow] at h_n
              simp at h_n
              rw [h_n]
              exact norm_inner_le_norm x (T ((star T) x))
            have hT_le : ‖T ((star T) x)‖ ≤ ‖(star T) x‖ :=
              (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)).trans (one_mul _).le)
            nlinarith [norm_nonneg x]
          rw [sq] at h_sq_st
          exact le_of_mul_le_mul_right h_sq_st h_pos
        exact ((star T).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right h_st (norm_nonneg _)).trans (one_mul _).le)
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (T p.ofLp.2), norm_nonneg p.ofLp.2]) h1,
        sq_le_sq' (by linarith [norm_nonneg ((star T) p.ofLp.1), norm_nonneg p.ofLp.1]) h2]
    exact le_of_sq_le_sq h_sq (norm_nonneg p)
  obtain ⟨A₂, hA₂_mem, _, hA₂_norm, hA₂_sot⟩ :=
    kaplansky_selfAdjoint_ball_sot_dense 𝒜₂ ℳ₂ h𝒜₂_closed hℳ₂_closed h_sot₂
      T_tilde hT_tilde_mem hT_tilde_sa hT_tilde_norm (s.image fun x => inr x) ε hε
  let A : H →L[ℂ] H := fst ∘L A₂ ∘L inr
  have hA_mem : A ∈ 𝒜 := hA₂_mem.2.1
  have hA_norm : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    calc ‖A x‖ = ‖(A₂ (inr x)).ofLp.1‖ := rfl
      _ ≤ ‖A₂ (inr x)‖ := prod_lp_fst_norm_le _
      _ ≤ ‖A₂‖ * ‖inr x‖ := A₂.le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul hA₂_norm (inr.le_opNorm x |>.trans (by
            have : ‖inr‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
            nlinarith [norm_nonneg x])) (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _
  refine ⟨A, hA_mem, hA_norm, fun x hx => ?_⟩
  have h_sot_x := hA₂_sot (inr x) (Finset.mem_image_of_mem _ hx)
  have h_sub_eq : (A - T) x = ((A₂ - T_tilde) (inr x)).ofLp.1 := by
    have hT1 : (T_tilde (inr x)).ofLp.1 = T x := by simp [T_tilde, blockOp, inr]
    change A x - T x = (A₂ (inr x) - T_tilde (inr x)).ofLp.1
    rw [WithLp.ofLp_sub, Prod.fst_sub, ← hT1]
    rfl
  calc ‖(A - T) x‖ = ‖((A₂ - T_tilde) (inr x)).ofLp.1‖ := by rw [h_sub_eq]
    _ ≤ ‖(A₂ - T_tilde) (inr x)‖ := prod_lp_fst_norm_le _
    _ < ε := h_sot_x

end KaplanskyDensity

end section

