module

public import Mathlib

/-!
# The Beurling-Lax Theorem (Wold-Beurling Shift-Invariant Subspaces)

This file formalizes the Beurling-Lax theorem on the Hardy/sequence Hilbert space
`H² = lp (fun _ : ℕ => ℂ) 2` with the unilateral right shift `S`.

## Main results

* `BeurlingLax.shift`: the unilateral right shift `S : H² →ₗᵢ[ℂ] H²`.
* `BeurlingLax.wandering_subspace_one_dim`: for any nonzero closed `S`-invariant subspace `M`,
  the wandering subspace `W = M ⊓ (M.map S.toLinearMap)ᗮ` is 1-dimensional, spanned by a unit
  vector `φ ∈ W` satisfying `⟪S^[j] φ, S^[k] φ⟫_ℂ = if j = k then 1 else 0`.
* `BeurlingLax.beurling_orthogonal_decomp`: `M` equals the closed linear span of
  `{S^[k] φ | k : ℕ}`, and every `f ∈ M` has the orthogonal expansion `f = ∑' k, c_k • S^[k] φ`
  with `‖f‖^2 = ∑' k, ‖c_k‖^2`.
* `BeurlingLax.toeplitzMul`: the isometric Toeplitz / Cauchy-product multiplier
  `T_φ : H² →ₗᵢ[ℂ] H²` commuting with `S`.
* `BeurlingLax.beurling_lax`: `T_φ` commutes with `S`, acts coordinatewise as the Cauchy product
  `(T_φ f) n = ∑ k ∈ Finset.range (n + 1), f k * φ (n - k)`, and has range equal to `M`.
-/

@[expose] public section

namespace BeurlingLax

open scoped InnerProductSpace ENNReal Topology
open MeasureTheory AddCircle

/-- The Hardy/sequence Hilbert space `H² = ℓ²(ℕ, ℂ)`. -/
abbrev H2 : Type := lp (fun _ : ℕ => ℂ) 2

lemma shift_memLp (f : H2) :
    Memℓp (fun n : ℕ => match n with | 0 => (0 : ℂ) | m + 1 => f m) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [← summable_nat_add_iff 1]
  simpa using hf

/-- The unilateral right shift `S : H² →ₗᵢ[ℂ] H²`, given by `(S f) 0 = 0` and
`(S f) (n + 1) = f n`. -/
def shift : H2 →ₗᵢ[ℂ] H2 where
  toFun f := ⟨fun n => match n with | 0 => 0 | m + 1 => f m, shift_memLp f⟩
  map_add' f g := by
    ext n
    change (⟨fun n => match n with | 0 => (0 : ℂ) | m + 1 => (f + g) m, shift_memLp (f + g)⟩ : H2) n =
      (⟨fun n => match n with | 0 => (0 : ℂ) | m + 1 => f m, shift_memLp f⟩ : H2) n +
      (⟨fun n => match n with | 0 => (0 : ℂ) | m + 1 => g m, shift_memLp g⟩ : H2) n
    cases n <;> simp
  map_smul' c f := by
    ext n
    change (⟨fun n => match n with | 0 => (0 : ℂ) | m + 1 => (c • f) m, shift_memLp (c • f)⟩ : H2) n =
      c • (⟨fun n => match n with | 0 => (0 : ℂ) | m + 1 => f m, shift_memLp f⟩ : H2) n
    cases n <;> simp
  norm_map' f := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let sf : H2 := ⟨fun n => match n with | 0 => (0 : ℂ) | m + 1 => f m, shift_memLp f⟩
    suffices ‖sf‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal from
      Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) this
    rw [lp.norm_rpow_eq_tsum h2 sf, lp.norm_rpow_eq_tsum h2 f]
    have hsum : Summable (fun n : ℕ => ‖sf n‖ ^ (2 : ℝ≥0∞).toReal) := (shift_memLp f).summable h2
    rw [hsum.tsum_eq_zero_add]
    simp [sf]

@[simp]
lemma shift_zero (f : H2) : shift f 0 = 0 := by
  dsimp [shift]

@[simp]
lemma shift_succ (f : H2) (n : ℕ) : shift f (n + 1) = f n := by
  dsimp [shift]

lemma shift_iterate_apply (f : H2) (k n : ℕ) :
    (shift^[k] f) n = if k ≤ n then f (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp
    | succ n =>
      rw [shift_succ, ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

lemma shift_iterate_inner (f g : H2) (k : ℕ) :
    ⟪shift^[k] f, shift^[k] g⟫_ℂ = ⟪f, g⟫_ℂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shift.inner_map_map, ih]

/-! ### Embedding `H²` into `L²(𝕋)` via `AddCircle.fourierBasis` -/

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private def toZFun (f : H2) (n : ℤ) : ℂ :=
  match n with
  | Int.ofNat m => f m
  | Int.negSucc _ => 0

private lemma toZFun_memLp (f : H2) : Memℓp (toZFun f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hinj : Function.Injective Int.ofNat := fun _ _ h => Int.ofNat.inj h
  rw [← hinj.summable_iff (f := fun n : ℤ => ‖toZFun f n‖ ^ (2 : ℝ≥0∞).toReal)]
  · simpa [toZFun, Function.comp_def] using hf
  · intro z hz
    cases z with
    | ofNat m => exact (hz ⟨m, rfl⟩).elim
    | negSucc m => simp [toZFun]

private def toZ : H2 →ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2 where
  toFun f := ⟨toZFun f, toZFun_memLp f⟩
  map_add' f g := by
    ext z
    change toZFun (f + g) z = toZFun f z + toZFun g z
    cases z <;> simp [toZFun]
  map_smul' c f := by
    ext z
    change toZFun (c • f) z = c • toZFun f z
    cases z <;> simp [toZFun]
  norm_map' f := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let zf : lp (fun _ : ℤ => ℂ) 2 := ⟨toZFun f, toZFun_memLp f⟩
    suffices ‖zf‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal from
      Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) this
    rw [lp.norm_rpow_eq_tsum h2 zf, lp.norm_rpow_eq_tsum h2 f]
    have hinj : Function.Injective Int.ofNat := fun _ _ h => Int.ofNat.inj h
    rw [← hinj.tsum_eq (f := fun z : ℤ => ‖zf z‖ ^ (2 : ℝ≥0∞).toReal)]
    · simp [zf, toZFun]
    · intro z hz
      cases z with
      | ofNat m => exact Set.mem_range_self m
      | negSucc m => simp [zf, toZFun] at hz

private noncomputable def toCircle : H2 →ₗᵢ[ℂ] Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))) :=
  (AddCircle.fourierBasis (T := (1 : ℝ))).repr.symm.toLinearIsometry.comp toZ

private lemma toCircle_shift_ae (f : H2) (k : ℕ) :
    (toCircle (shift^[k] f) : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun t => AddCircle.fourier (T := (1 : ℝ)) (k : ℤ) t *
        (toCircle f : AddCircle (1 : ℝ) → ℂ) t := by
  let g : Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))) :=
    MemLp.toLp (fun t => AddCircle.fourier (T := (1 : ℝ)) (k : ℤ) t *
      (toCircle f : AddCircle (1 : ℝ) → ℂ) t) (by
        have hF : MemLp (toCircle f : AddCircle (1 : ℝ) → ℂ) 2 haarAddCircle :=
          Lp.memLp (toCircle f)
        have h_eq : (fun t => AddCircle.fourier (T := (1 : ℝ)) (k : ℤ) t *
            (toCircle f : AddCircle (1 : ℝ) → ℂ) t) =
            fun t => (AddCircle.fourier (T := (1 : ℝ)) (k : ℤ) t) •
              (toCircle f : AddCircle (1 : ℝ) → ℂ) t := rfl
        refine MemLp.of_le_mul hF ?_ (c := 1) ?_
        · exact ((AddCircle.fourier (T := (1 : ℝ)) (k : ℤ)).continuous.aestronglyMeasurable.mul
            hF.aestronglyMeasurable)
        · filter_upwards with t
          simp [AddCircle.fourier_apply])
  have hg_coe : (g : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun t => AddCircle.fourier (T := (1 : ℝ)) (k : ℤ) t *
        (toCircle f : AddCircle (1 : ℝ) → ℂ) t := MemLp.coeFn_toLp _
  suffices toCircle (shift^[k] f) = g by
    filter_upwards [hg_coe] with t ht
    rw [this, ht]
  apply (AddCircle.fourierBasis (T := (1 : ℝ))).repr.injective
  ext n
  rw [show (AddCircle.fourierBasis (T := (1 : ℝ))).repr (toCircle (shift^[k] f)) n =
      toZ (shift^[k] f) n by
    dsimp [toCircle]
    simp]
  rw [AddCircle.fourierBasis_repr]
  have hfc : AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) n =
      AddCircle.fourierCoeff (toCircle f : AddCircle (1 : ℝ) → ℂ) (n - k) := by
    rw [AddCircle.fourierCoeff_congr_ae hg_coe]
    change ∫ t : AddCircle (1 : ℝ), AddCircle.fourier (-n) t •
        (AddCircle.fourier (k : ℤ) t * (toCircle f : AddCircle (1 : ℝ) → ℂ) t) ∂haarAddCircle =
      ∫ t : AddCircle (1 : ℝ), AddCircle.fourier (-(n - k)) t •
        (toCircle f : AddCircle (1 : ℝ) → ℂ) t ∂haarAddCircle
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← AddCircle.fourier_add]
    congr 2
    ring_nf
  rw [hfc, ← AddCircle.fourierBasis_repr]
  have hfc2 : (AddCircle.fourierBasis (T := (1 : ℝ))).repr (toCircle f) (n - k) =
      toZ f (n - k) := by
    dsimp [toCircle]
    simp
  rw [hfc2]
  cases n with
  | ofNat m =>
    change toZFun (shift^[k] f) (m : ℤ) = toZFun f ((m : ℤ) - (k : ℤ))
    simp only [toZFun, shift_iterate_apply]
    by_cases hkm : k ≤ m
    · have h_eq : ((m : ℤ) - (k : ℤ)) = ((m - k : ℕ) : ℤ) := by omega
      simp only [hkm, ↓reduceIte, h_eq]
    · have h_neg : ((m : ℤ) - (k : ℤ)) = Int.negSucc (k - m - 1) := by omega
      simp only [hkm, ↓reduceIte, h_neg]
  | negSucc m =>
    change toZFun (shift^[k] f) (Int.negSucc m) = toZFun f (Int.negSucc m - (k : ℤ))
    have h_neg : (Int.negSucc m - (k : ℤ)) = Int.negSucc (m + k) := by omega
    rw [h_neg]
    rfl

private lemma inner_shift_iterate_eq_fourierCoeff (f g : H2) (k : ℕ) :
    ⟪shift^[k] f, g⟫_ℂ =
      AddCircle.fourierCoeff (fun t : AddCircle (1 : ℝ) =>
        star ((toCircle f : AddCircle (1 : ℝ) → ℂ) t) *
          (toCircle g : AddCircle (1 : ℝ) → ℂ) t) (k : ℤ) := by
  rw [← toCircle.inner_map_map, MeasureTheory.L2.inner_def]
  rw [AddCircle.fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [toCircle_shift_ae f k] with t ht
  rw [ht]
  simp only [RCLike.inner_apply', star_mul', starRingEnd_apply, smul_eq_mul,
    AddCircle.fourier_neg]
  ring

private lemma inner_eq_fourierCoeff_neg (f g : H2) (k : ℕ) :
    ⟪f, shift^[k] g⟫_ℂ =
      AddCircle.fourierCoeff (fun t : AddCircle (1 : ℝ) =>
        star ((toCircle f : AddCircle (1 : ℝ) → ℂ) t) *
          (toCircle g : AddCircle (1 : ℝ) → ℂ) t) (-(k : ℤ)) := by
  rw [← toCircle.inner_map_map, MeasureTheory.L2.inner_def]
  rw [AddCircle.fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [toCircle_shift_ae g k] with t ht
  rw [ht]
  simp only [RCLike.inner_apply', starRingEnd_apply, smul_eq_mul, neg_neg]
  ring

private lemma integrable_star_mul_toCircle (f g : H2) :
    Integrable (fun t : AddCircle (1 : ℝ) =>
      star ((toCircle f : AddCircle (1 : ℝ) → ℂ) t) *
        (toCircle g : AddCircle (1 : ℝ) → ℂ) t) haarAddCircle := by
  exact (MeasureTheory.L2.integrable_inner (toCircle f) (toCircle g)).congr
    (Filter.Eventually.of_forall fun t => by simp [mul_comm])

private lemma ae_eq_zero_of_forall_fourierCoeff_eq_zero {h : AddCircle (1 : ℝ) → ℂ}
    (hint : Integrable h haarAddCircle)
    (hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff h k = 0) :
    h =ᵐ[haarAddCircle] 0 := by
  have h_span : ∀ p ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))),
      ∫ t : AddCircle (1 : ℝ), p t * h t ∂haarAddCircle = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      simpa [AddCircle.fourierCoeff, smul_eq_mul] using hcoeff (-k)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      have h_int : ∀ z : C(AddCircle (1 : ℝ), ℂ),
          Integrable (fun t => z t * h t) haarAddCircle := fun z =>
        hint.bdd_mul z.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm z t)
      rw [integral_add (h_int x) (h_int y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hx, mul_zero]
  have h_cont : ∀ g : C(AddCircle (1 : ℝ), ℂ),
      ∫ t : AddCircle (1 : ℝ), g t * h t ∂haarAddCircle = 0 := by
    intro g
    have hg_mem : g ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ)))).topologicalClosure := by
      rw [AddCircle.span_fourier_closure_eq_top]
      trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hg_mem
    have h_eps : ∀ ε : ℝ, 0 < ε →
        ‖∫ t : AddCircle (1 : ℝ), g t * h t ∂haarAddCircle‖ ≤ ε * (1 + ∫ t, ‖h t‖ ∂haarAddCircle) := by
      intro ε hε
      rcases hg_mem ε hε with ⟨p, hp, hdist⟩
      have h_int : ∀ z : C(AddCircle (1 : ℝ), ℂ),
          Integrable (fun t => z t * h t) haarAddCircle := fun z =>
        hint.bdd_mul z.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm z t)
      have h_eq : ∫ t : AddCircle (1 : ℝ), g t * h t ∂haarAddCircle =
          ∫ t : AddCircle (1 : ℝ), (g t - p t) * h t ∂haarAddCircle := by
        calc ∫ t, g t * h t ∂haarAddCircle
            = ∫ t, g t * h t ∂haarAddCircle - ∫ t, p t * h t ∂haarAddCircle := by
              rw [h_span p hp, sub_zero]
          _ = ∫ t, (g t - p t) * h t ∂haarAddCircle := by
              rw [← integral_sub (h_int g) (h_int p)]
              congr 1; ext t; ring
      rw [h_eq]
      calc ‖∫ t, (g t - p t) * h t ∂haarAddCircle‖
          ≤ ∫ t, ‖(g t - p t) * h t‖ ∂haarAddCircle := norm_integral_le_integral_norm _
        _ ≤ ∫ t, ε * ‖h t‖ ∂haarAddCircle := by
            refine integral_mono (h_int (g - p)).norm (hint.norm.const_mul ε) ?_
            intro t
            dsimp only
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hpt : dist (g t) (p t) ≤ dist g p := by
              rw [dist_eq_norm, dist_eq_norm]
              exact ContinuousMap.norm_coe_le_norm (g - p) t
            rw [dist_eq_norm] at hpt
            linarith
        _ = ε * ∫ t, ‖h t‖ ∂haarAddCircle := integral_const_mul _ _
        _ ≤ ε * (1 + ∫ t, ‖h t‖ ∂haarAddCircle) := by
            gcongr; linarith
    by_contra hne
    have hpos : 0 < ‖∫ t : AddCircle (1 : ℝ), g t * h t ∂haarAddCircle‖ := norm_pos_iff.mpr hne
    have hden : 0 < 1 + ∫ t, ‖h t‖ ∂haarAddCircle := by
      have : 0 ≤ ∫ t, ‖h t‖ ∂haarAddCircle := integral_nonneg fun _ => norm_nonneg _
      linarith
    have h1 := h_eps (‖∫ t, g t * h t ∂haarAddCircle‖ / (2 * (1 + ∫ t, ‖h t‖ ∂haarAddCircle)))
      (div_pos hpos (by positivity))
    have h2 : ‖∫ t, g t * h t ∂haarAddCircle‖ / (2 * (1 + ∫ t, ‖h t‖ ∂haarAddCircle)) *
        (1 + ∫ t, ‖h t‖ ∂haarAddCircle) = ‖∫ t, g t * h t ∂haarAddCircle‖ / 2 := by
      field_simp [hden.ne']
    linarith
  refine MeasureTheory.ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hint fun s hs => ?_
  by_cases hs_empty : s = ∅
  · subst hs_empty; simp
  · have hs_ne : s.Nonempty := Set.ne_empty_iff_nonempty.mp hs_empty
    let g_seq : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun n =>
      ⟨fun t => ((max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.sub
            (continuous_const.mul (Metric.continuous_infDist_pt s))))⟩
    have h_tendsto : Filter.Tendsto (fun n => ∫ t : AddCircle (1 : ℝ), g_seq n t * h t ∂haarAddCircle)
        Filter.atTop (𝓝 (∫ t : AddCircle (1 : ℝ), s.indicator h t ∂haarAddCircle)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => ‖h t‖) ?_ hint.norm ?_ ?_
      · intro n
        exact (hint.bdd_mul (g_seq n).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm (g_seq n) t)).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        simp only [g_seq, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
        have h0 : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) := le_max_left _ _
        have h1 : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) ≤ 1 := by
          refine max_le zero_le_one ?_
          have hd : 0 ≤ (n : ℝ) * Metric.infDist t s :=
            mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
          linarith
        rw [abs_of_nonneg h0]
        exact h1
      · refine Filter.Eventually.of_forall fun t => ?_
        by_cases ht : t ∈ s
        · have hd0 : Metric.infDist t s = 0 := Metric.infDist_zero_of_mem ht
          simp [g_seq, hd0, Set.indicator_of_mem ht]
        · have hd_pos : 0 < Metric.infDist t s :=
            (hs.notMem_iff_infDist_pos hs_ne).mp ht
          have h_ev : ∀ᶠ n : ℕ in Filter.atTop, g_seq n t * h t = 0 := by
            rw [Filter.eventually_atTop]
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist t s)
            refine ⟨N, fun n hn => ?_⟩
            have hdn : 1 ≤ (n : ℝ) * Metric.infDist t s := by
              have hN' : 1 / Metric.infDist t s < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
              exact (div_lt_iff₀ hd_pos).mp hN' |>.le
            have hmax : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) = 0 :=
              max_eq_left (by linarith)
            simp [g_seq, hmax]
          rw [Set.indicator_of_notMem ht]
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
    have h_zero : (fun n => ∫ t : AddCircle (1 : ℝ), g_seq n t * h t ∂haarAddCircle) = 0 := by
      ext n; exact h_cont (g_seq n)
    rw [h_zero] at h_tendsto
    have h_eq := tendsto_nhds_unique h_tendsto tendsto_const_nhds
    rw [← MeasureTheory.integral_indicator hs.measurableSet]
    exact h_eq

/-! ### Part 1: Wandering subspace and its 1-dimensionality -/

/-- For any nonzero closed `S`-invariant subspace `M ⊆ H²`, the wandering subspace
`W = M ⊓ (M.map S.toLinearMap)ᗮ` is 1-dimensional, containing a unit vector `φ` with
`W = Submodule.span ℂ {φ}` and orthonormal shifts `S^[k] φ`. -/
theorem wandering_subspace_one_dim (M : Submodule ℂ H2) (hM_closed : IsClosed (M : Set H2))
    (hM_ne : M ≠ ⊥) (hM_inv : ∀ f ∈ M, shift.toLinearMap f ∈ M) :
    ∃ φ ∈ M ⊓ (M.map shift.toLinearMap)ᗮ, ‖φ‖ = 1 ∧
      M ⊓ (M.map shift.toLinearMap)ᗮ = Submodule.span ℂ {φ} ∧
      Orthonormal ℂ (fun k : ℕ => shift^[k] φ) := by
  let SM : Submodule ℂ H2 := M.map shift.toLinearMap
  let W : Submodule ℂ H2 := M ⊓ SMᗮ
  have hSM_le : SM ≤ M := by
    rintro _ ⟨f, hf, rfl⟩
    exact hM_inv f hf
  have hSM_closed : IsClosed (SM : Set H2) := by
    have : CompleteSpace M := hM_closed.completeSpace_coe
    have h_range : (SM : Set H2) = Set.range (fun x : M => shift x.1) := by
      ext y
      simp [SM]
    have h_iso : Isometry (fun x : M => shift x.1) := fun x y => shift.isometry x.1 y.1
    rw [h_range]
    exact h_iso.isClosedEmbedding.isClosed_range
  have hW_ne : W ≠ ⊥ := by
    intro hW_bot
    have hSM_eq : SM = M := by
      have : CompleteSpace SM := hSM_closed.completeSpace_coe
      have h_decomp := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (K₁ := SM) (K₂ := M) hSM_le
      rw [inf_comm, show M ⊓ SMᗮ = W from rfl, hW_bot, sup_bot_eq] at h_decomp
      exact h_decomp
    have h_all_shift : ∀ f ∈ M, ∀ n : ℕ, ∃ g ∈ M, f = shift^[n] g := by
      intro f hf n
      induction n generalizing f with
      | zero => exact ⟨f, hf, rfl⟩
      | succ n ih =>
        have hf_sm : f ∈ SM := hSM_eq.symm ▸ hf
        rcases hf_sm with ⟨g, hg, rfl⟩
        obtain ⟨h, hh, rfl⟩ := ih g hg
        exact ⟨h, hh, (Function.iterate_succ_apply' shift n h).symm⟩
    have h_all_zero : ∀ f ∈ M, f = 0 := by
      intro f hf
      ext k
      obtain ⟨g, _, hfg⟩ := h_all_shift f hf (k + 1)
      rw [hfg, shift_iterate_apply]
      simp [show ¬ k + 1 ≤ k by omega]
    exact hM_ne ((Submodule.eq_bot_iff _).mpr h_all_zero)
  obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let φ : H2 := (‖u‖⁻¹ : ℂ) • u
  have hφW : φ ∈ W := W.smul_mem _ huW
  have hφ_norm : ‖φ‖ = 1 := by
    simp [φ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ) := by
    rw [orthonormal_iff_ite]
    intro j k
    wlog hjk : j ≤ k generalizing j k
    · have h_sym := this k j (le_of_not_ge hjk)
      split_ifs at h_sym with hkj
      · exact absurd hkj (by omega)
      · rw [← inner_conj_symm, h_sym, map_zero]
        split_ifs with hjk'
        · exact absurd hjk' (by omega)
        · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
      rw [Function.iterate_add_apply, shift_iterate_inner]
      cases m with
      | zero =>
        simp [inner_self_eq_norm_sq_to_K, hφ_norm]
      | succ m =>
        simp only [Nat.left_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hSm_mem : shift^[m + 1] φ ∈ SM := by
          rw [Function.iterate_succ_apply']
          refine ⟨shift^[m] φ, ?_, rfl⟩
          clear hjk
          induction m with
          | zero => exact hφW.1
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact hM_inv _ ihm
        exact inner_eq_zero_symm.mp (hφW.2 _ hSm_mem)
  have hW_span : W = Submodule.span ℂ {φ} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hφW))
    intro v hvW
    let c : ℂ := ⟪φ, v⟫_ℂ
    let ψ : H2 := v - c • φ
    have hψW : ψ ∈ W := W.sub_mem hvW (W.smul_mem c hφW)
    have hψ_orth : ⟪φ, ψ⟫_ℂ = 0 := by
      simp [ψ, c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ_norm]
    have h_phi_unit_ae : (fun t : AddCircle (1 : ℝ) =>
        star ((toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
          (toCircle φ : AddCircle (1 : ℝ) → ℂ) t - 1) =ᵐ[haarAddCircle] 0 := by
      refine ae_eq_zero_of_forall_fourierCoeff_eq_zero ?_ ?_
      · exact (integrable_star_mul_toCircle φ φ).sub (integrable_const 1)
      · intro k
        have h_sub : AddCircle.fourierCoeff (fun t : AddCircle (1 : ℝ) =>
            star ((toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
              (toCircle φ : AddCircle (1 : ℝ) → ℂ) t - 1) k =
            AddCircle.fourierCoeff (fun t : AddCircle (1 : ℝ) =>
              star ((toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
                (toCircle φ : AddCircle (1 : ℝ) → ℂ) t) k -
              AddCircle.fourierCoeff (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) k := by
          dsimp [AddCircle.fourierCoeff]
          rw [← integral_sub]
          · congr 1; ext t; simp [mul_sub]
          · exact (integrable_star_mul_toCircle φ φ).bdd_mul
              (AddCircle.fourier (-k)).continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun t =>
                ContinuousMap.norm_coe_le_norm (AddCircle.fourier (-k)) t)
          · exact (integrable_const (1 : ℂ)).bdd_mul
              (AddCircle.fourier (-k)).continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun t =>
                ContinuousMap.norm_coe_le_norm (AddCircle.fourier (-k)) t)
        rw [h_sub, AddCircle.fourierCoeff_const]
        cases k with
        | ofNat m =>
          change AddCircle.fourierCoeff _ (m : ℤ) - _ = 0
          rw [← inner_shift_iterate_eq_fourierCoeff]
          cases m with
          | zero =>
            simp [inner_self_eq_norm_sq_to_K, hφ_norm]
          | succ m =>
            have h1 := (orthonormal_iff_ite.mp h_ortho) (m + 1) 0
            simp only [Function.iterate_zero_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte] at h1
            rw [Function.iterate_succ_apply] at h1
            have hne : ((m : ℤ) + 1) ≠ 0 := by omega
            simp [h1, hne]
        | negSucc m =>
          have hk : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
          rw [hk, ← inner_eq_fourierCoeff_neg]
          have h1 := (orthonormal_iff_ite.mp h_ortho) 0 (m + 1)
          simp only [Function.iterate_zero_apply, Nat.zero_ne_add_one, ↓reduceIte] at h1
          rw [Function.iterate_succ_apply] at h1
          have hne : (-1 + -(m : ℤ)) ≠ 0 := by omega
          simp [h1, hne]
    have h_phi_psi_ae : (fun t : AddCircle (1 : ℝ) =>
        star ((toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
          (toCircle ψ : AddCircle (1 : ℝ) → ℂ) t) =ᵐ[haarAddCircle] 0 := by
      refine ae_eq_zero_of_forall_fourierCoeff_eq_zero (integrable_star_mul_toCircle φ ψ) ?_
      intro k
      cases k with
      | ofNat m =>
        change AddCircle.fourierCoeff _ (m : ℤ) = 0
        rw [← inner_shift_iterate_eq_fourierCoeff]
        cases m with
        | zero => simpa using hψ_orth
        | succ m =>
          have hSm : shift^[m + 1] φ ∈ SM := by
            rw [Function.iterate_succ_apply']
            refine ⟨shift^[m] φ, ?_, rfl⟩
            induction m with
            | zero => exact hφW.1
            | succ m ihm => rw [Function.iterate_succ_apply']; exact hM_inv _ ihm
          exact hψW.2 _ hSm
      | negSucc m =>
        have hk : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
        rw [hk, ← inner_eq_fourierCoeff_neg]
        have hSm : shift^[m + 1] ψ ∈ SM := by
          rw [Function.iterate_succ_apply']
          refine ⟨shift^[m] ψ, ?_, rfl⟩
          clear hk
          induction m with
          | zero => exact hψW.1
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hM_inv _ ihm
        exact inner_eq_zero_symm.mp (hφW.2 _ hSm)
    have h_psi_ae : (toCircle ψ : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] 0 := by
      filter_upwards [h_phi_unit_ae, h_phi_psi_ae] with t ht1 ht2
      simp only [Pi.zero_apply, sub_eq_zero] at ht1 ht2
      calc (toCircle ψ : AddCircle (1 : ℝ) → ℂ) t
          = 1 * (toCircle ψ : AddCircle (1 : ℝ) → ℂ) t := (one_mul _).symm
        _ = (star ((toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
              (toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
              (toCircle ψ : AddCircle (1 : ℝ) → ℂ) t := by rw [ht1]
        _ = (toCircle φ : AddCircle (1 : ℝ) → ℂ) t *
              (star ((toCircle φ : AddCircle (1 : ℝ) → ℂ) t) *
                (toCircle ψ : AddCircle (1 : ℝ) → ℂ) t) := by ring
        _ = 0 := by rw [ht2, mul_zero]
    have h_psi_zero : ψ = 0 := by
      apply toCircle.injective
      rw [map_zero]
      exact Lp.ext (h_psi_ae.trans (Lp.coeFn_zero ℂ 2 haarAddCircle).symm)
    have hv_eq : v = c • φ := sub_eq_zero.mp h_psi_zero
    rw [hv_eq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton φ))
  exact ⟨φ, hφW, hφ_norm, hW_span, h_ortho⟩

/-! ### Part 2 & 3: Toeplitz multiplier, orthogonal decomposition, and Beurling-Lax -/

noncomputable def unitVecIsom (v : H2) (hv : ‖v‖ = 1) : ℂ →ₗᵢ[ℂ] H2 where
  toFun c := c • v
  map_add' a b := add_smul a b v
  map_smul' a b := smul_assoc a b v
  norm_map' c := by simp [norm_smul, hv]

lemma orthonormal_to_orthogonalFamily {v : ℕ → H2} (hv : Orthonormal ℂ v) :
    OrthogonalFamily ℂ (fun _ : ℕ => ℂ) (fun k => unitVecIsom (v k) (hv.1 k)) := by
  intro i j hij a b
  simp only [unitVecIsom, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    inner_smul_left, inner_smul_right]
  rw [hv.2 hij, mul_zero, mul_zero]

/-- The isometric Toeplitz / Cauchy-product multiplier `T_φ : H² →ₗᵢ[ℂ] H²` associated to a
vector `φ ∈ H²` with orthonormal shifts `{S^[k] φ | k : ℕ}`, defined by
`T_φ f = ∑' k, f k • S^[k] φ`. -/
noncomputable def toeplitzMul (φ : H2) (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ)) :
    H2 →ₗᵢ[ℂ] H2 :=
  (orthonormal_to_orthogonalFamily h_ortho).linearIsometry

lemma toeplitzMul_hasSum (φ : H2) (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ)) (f : H2) :
    HasSum (fun k : ℕ => f k • shift^[k] φ) (toeplitzMul φ h_ortho f) := by
  have h_sum := (orthonormal_to_orthogonalFamily h_ortho).summable_of_lp f
  simpa [toeplitzMul, OrthogonalFamily.linearIsometry, unitVecIsom] using h_sum.hasSum

lemma toeplitzMul_single (φ : H2) (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ)) (k : ℕ) :
    toeplitzMul φ h_ortho (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) = shift^[k] φ := by
  have h := toeplitzMul_hasSum φ h_ortho (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ))
  have h_eq : (fun j : ℕ => (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) j • shift^[j] φ) =
      fun j : ℕ => if j = k then shift^[k] φ else 0 := by
    ext j
    simp only [lp.coeFn_single]
    split_ifs with hjk
    · subst hjk; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hjk]
  rw [h_eq] at h
  exact ((hasSum_ite_eq k (shift^[k] φ)).unique h).symm

lemma toeplitzMul_comm_shift (φ : H2) (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ))
    (f : H2) :
    toeplitzMul φ h_ortho (shift f) = shift (toeplitzMul φ h_ortho f) := by
  have h1 := toeplitzMul_hasSum φ h_ortho (shift f)
  have h2 := (toeplitzMul_hasSum φ h_ortho f).map shift.toContinuousLinearMap
    shift.continuous
  rw [← hasSum_nat_add_iff' 1] at h1
  have h_eq : (fun k : ℕ => (shift f) (k + 1) • shift^[k + 1] φ) =
      fun k : ℕ => shift (f k • shift^[k] φ) := by
    ext k
    rw [shift_succ, Function.iterate_succ_apply', LinearIsometry.map_smul]
  rw [h_eq] at h1
  simp only [Finset.sum_range_one, shift_zero, zero_smul, sub_zero] at h1
  exact h1.unique h2

lemma toeplitzMul_apply_coord (φ : H2) (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ))
    (f : H2) (n : ℕ) :
    toeplitzMul φ h_ortho f n = ∑ k ∈ Finset.range (n + 1), f k * φ (n - k) := by
  let ev : H2 →L[ℂ] ℂ := (innerSL ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)))
  have hev : ∀ g : H2, ev g = g n := fun g => by
    change ⟪lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ), g⟫_ℂ = g n
    rw [lp.inner_single_left]
    simp
  have h_sum := (toeplitzMul_hasSum φ h_ortho f).map ev ev.continuous
  have h_eq : (fun k : ℕ => ev (f k • shift^[k] φ)) =
      fun k : ℕ => f k * (if k ≤ n then φ (n - k) else 0) := by
    ext k
    rw [hev, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, shift_iterate_apply]
  rw [Function.comp_def, h_eq] at h_sum
  have h_fin : HasSum (fun k : ℕ => f k * (if k ≤ n then φ (n - k) else 0))
      (∑ k ∈ Finset.range (n + 1), f k * (if k ≤ n then φ (n - k) else 0)) := by
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [show ¬ k ≤ n by omega]
  have h_sum_eq : ∑ k ∈ Finset.range (n + 1), f k * (if k ≤ n then φ (n - k) else 0) =
      ∑ k ∈ Finset.range (n + 1), f k * φ (n - k) :=
    Finset.sum_congr rfl fun k hk => by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  rw [← hev]
  exact h_sum.unique (h_sum_eq ▸ h_fin)

private lemma toeplitzMul_inner_shift_iterate (φ : H2)
    (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ)) (c : H2) (j : ℕ) :
    ⟪shift^[j] φ, toeplitzMul φ h_ortho c⟫_ℂ = c j := by
  have h_sum := (toeplitzMul_hasSum φ h_ortho c).map (innerSL ℂ (shift^[j] φ))
    (innerSL ℂ (shift^[j] φ)).continuous
  change HasSum (fun k : ℕ => ⟪shift^[j] φ, c k • shift^[k] φ⟫_ℂ)
    ⟪shift^[j] φ, toeplitzMul φ h_ortho c⟫_ℂ at h_sum
  simp only [inner_smul_right] at h_sum
  have h_eq : (fun k : ℕ => c k * ⟪shift^[j] φ, shift^[k] φ⟫_ℂ) =
      fun k : ℕ => if k = j then c j else 0 := by
    ext k
    rw [(orthonormal_iff_ite.mp h_ortho) j k]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [hjk]; intro h; exact absurd h.symm hjk
  rw [h_eq] at h_sum
  exact (hasSum_ite_eq j (c j)).unique h_sum |>.symm

private lemma toeplitzMul_range_eq_closure (φ : H2)
    (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ)) :
    LinearMap.range (toeplitzMul φ h_ortho).toLinearMap =
      (Submodule.span ℂ (Set.range fun k : ℕ => shift^[k] φ)).topologicalClosure := by
  let N : Submodule ℂ H2 := (Submodule.span ℂ (Set.range fun k : ℕ => shift^[k] φ)).topologicalClosure
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    have h_sum := (toeplitzMul_hasSum φ h_ortho c).tendsto_sum_nat
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h_sum
      (Filter.Eventually.of_forall fun n => Submodule.sum_mem N fun k _ =>
        N.smul_mem (c k) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)))
  · have h_closed : IsClosed (LinearMap.range (toeplitzMul φ h_ortho).toLinearMap : Set H2) :=
      (toeplitzMul φ h_ortho).isometry.isClosedEmbedding.isClosed_range
    refine Submodule.topologicalClosure_minimal _ ?_ h_closed
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ), toeplitzMul_single φ h_ortho k⟩

/-- **The Beurling-Lax theorem**: for any nonzero closed `S`-invariant subspace `M ⊆ H²`, there
exists a unit vector `φ ∈ M ⊓ (M.map S.toLinearMap)ᗮ` with orthonormal shifts `{S^[k] φ | k : ℕ}`
such that:
1. `M = closure (span {S^[k] φ | k : ℕ})`, with orthogonal expansion `f = ∑' k, ⟪S^[k] φ, f⟫_ℂ • S^[k] φ`
   and Parseval identity `‖f‖^2 = ∑' k, ‖⟪S^[k] φ, f⟫_ℂ‖^2` for all `f ∈ M`;
2. `T_φ : H² →ₗᵢ[ℂ] H²` commutes with `S`, acts as the Cauchy product
   `(T_φ f) n = ∑ k ∈ Finset.range (n + 1), f k * φ (n - k)`, and has `range T_φ = M`. -/
theorem beurling_lax (M : Submodule ℂ H2) (hM_closed : IsClosed (M : Set H2))
    (hM_ne : M ≠ ⊥) (hM_inv : ∀ f ∈ M, shift.toLinearMap f ∈ M) :
    ∃ (φ : H2) (h_ortho : Orthonormal ℂ (fun k : ℕ => shift^[k] φ)),
      φ ∈ M ⊓ (M.map shift.toLinearMap)ᗮ ∧ ‖φ‖ = 1 ∧
      M ⊓ (M.map shift.toLinearMap)ᗮ = Submodule.span ℂ {φ} ∧
      M = (Submodule.span ℂ (Set.range fun k : ℕ => shift^[k] φ)).topologicalClosure ∧
      (∀ f ∈ M, HasSum (fun k : ℕ => ⟪shift^[k] φ, f⟫_ℂ • shift^[k] φ) f ∧
        HasSum (fun k : ℕ => ‖⟪shift^[k] φ, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)) ∧
      (∀ f : H2, toeplitzMul φ h_ortho (shift f) = shift (toeplitzMul φ h_ortho f)) ∧
      (∀ f : H2, ∀ n : ℕ, toeplitzMul φ h_ortho f n =
        ∑ k ∈ Finset.range (n + 1), f k * φ (n - k)) ∧
      LinearMap.range (toeplitzMul φ h_ortho).toLinearMap = M := by
  obtain ⟨φ, hφW, hφ_norm, hW_span, h_ortho⟩ :=
    wandering_subspace_one_dim M hM_closed hM_ne hM_inv
  let SM : Submodule ℂ H2 := M.map shift.toLinearMap
  let N : Submodule ℂ H2 := (Submodule.span ℂ (Set.range fun k : ℕ => shift^[k] φ)).topologicalClosure
  have hN_le : N ≤ M := by
    refine Submodule.topologicalClosure_minimal _ ?_ hM_closed
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact hφW.1
    | succ k ih => dsimp only; rw [Function.iterate_succ_apply']; exact hM_inv _ ih
  have hSM_le : SM ≤ M := by
    rintro _ ⟨f, hf, rfl⟩
    exact hM_inv f hf
  have hSM_closed : IsClosed (SM : Set H2) := by
    have : CompleteSpace M := hM_closed.completeSpace_coe
    have h_range : (SM : Set H2) = Set.range (fun x : M => shift x.1) := by
      ext y; simp [SM]
    have h_iso : Isometry (fun x : M => shift x.1) := fun x y => shift.isometry x.1 y.1
    rw [h_range]
    exact h_iso.isClosedEmbedding.isClosed_range
  have h_decomp_SM : M = SM ⊔ (M ⊓ SMᗮ) := by
    have : CompleteSpace SM := hSM_closed.completeSpace_coe
    have h_decomp := (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (K₁ := SM) (K₂ := M) hSM_le).symm
    rwa [inf_comm] at h_decomp
  have h_shift_down : ∀ f ∈ M ⊓ Nᗮ, ∃ g ∈ M ⊓ Nᗮ, f = shift g := by
    intro f hf
    have hfM : f ∈ M := hf.1
    rw [h_decomp_SM, hW_span, Submodule.mem_sup] at hfM
    rcases hfM with ⟨y, hySM, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    have hφ_in_N : φ ∈ N :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩)
    have h_inner_zero : ⟪φ, y + c • φ⟫_ℂ = 0 := hf.2 _ hφ_in_N
    have hy_orth : ⟪φ, y⟫_ℂ = 0 := inner_eq_zero_symm.mp (hφW.2 _ hySM)
    rw [inner_add_right, hy_orth, zero_add, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hφ_norm] at h_inner_zero
    norm_num at h_inner_zero
    subst h_inner_zero
    rw [zero_smul, add_zero]
    rcases hySM with ⟨g, hgM, rfl⟩
    refine ⟨g, ⟨hgM, ?_⟩, rfl⟩
    intro x hxN
    have h_span_orth : ∀ w ∈ Submodule.span ℂ (Set.range fun k : ℕ => shift^[k] φ), ⟪w, g⟫_ℂ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨k, rfl⟩
        rw [← shift.inner_map_map, ← Function.iterate_succ_apply' shift k φ]
        have h_succ_N : shift^[k + 1] φ ∈ N :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k + 1, rfl⟩)
        simpa using hf.2 _ h_succ_N
      | zero => simp
      | add u v _ _ hu hv => simp [inner_add_left, hu, hv]
      | smul a u _ hu => simp [inner_smul_left, hu]
    have h_cont : Continuous (fun w : H2 => ⟪w, g⟫_ℂ) := continuous_id.inner continuous_const
    exact Set.mem_of_mem_of_subset hxN (closure_minimal (fun u hu => h_span_orth u hu)
      (isClosed_eq h_cont continuous_const))
  have hMN_bot : M ⊓ Nᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h_iter : ∀ n : ℕ, ∃ g ∈ M ⊓ Nᗮ, f = shift^[n] g := by
      intro n
      induction n generalizing f with
      | zero => exact ⟨f, hf, rfl⟩
      | succ n ih =>
        obtain ⟨g, hg, rfl⟩ := h_shift_down f hf
        obtain ⟨h, hh, rfl⟩ := ih g hg
        exact ⟨h, hh, (Function.iterate_succ_apply' shift n h).symm⟩
    ext k
    obtain ⟨g, _, hfg⟩ := h_iter (k + 1)
    rw [hfg, shift_iterate_apply]
    simp [show ¬ k + 1 ≤ k by omega]
  have hM_eq_N : M = N := by
    have : CompleteSpace N := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have h_sup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (K₁ := N) (K₂ := M) hN_le
    rw [inf_comm, hMN_bot, sup_bot_eq] at h_sup
    exact h_sup.symm
  have h_range_eq_M : LinearMap.range (toeplitzMul φ h_ortho).toLinearMap = M :=
    (toeplitzMul_range_eq_closure φ h_ortho).trans hM_eq_N.symm
  refine ⟨φ, h_ortho, hφW, hφ_norm, hW_span, hM_eq_N, ?_,
    toeplitzMul_comm_shift φ h_ortho, toeplitzMul_apply_coord φ h_ortho, h_range_eq_M⟩
  intro f hf
  have hf_range : f ∈ LinearMap.range (toeplitzMul φ h_ortho).toLinearMap :=
    h_range_eq_M.symm ▸ hf
  rcases hf_range with ⟨c, rfl⟩
  have hc : ∀ k : ℕ, ⟪shift^[k] φ, toeplitzMul φ h_ortho c⟫_ℂ = c k :=
    toeplitzMul_inner_shift_iterate φ h_ortho c
  refine ⟨?_, ?_⟩
  · simpa only [LinearIsometry.coe_toLinearMap, hc] using toeplitzMul_hasSum φ h_ortho c
  · simp_rw [LinearIsometry.coe_toLinearMap, hc]
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hs := lp.hasSum_norm h2 c
    rw [(toeplitzMul φ h_ortho).norm_map]
    simpa using hs

end BeurlingLax
