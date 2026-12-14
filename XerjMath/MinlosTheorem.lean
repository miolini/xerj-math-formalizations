module

public import Mathlib

/-!
# Minlos-type theorem on a product of lines

Let `ι` be an index set (for instance the coordinates of a nuclear space with respect to a
Hilbertian basis). A *cylindrical characteristic functional* is a family of finite-dimensional
characteristic functions `φ_J (ξ) = ∫ exp (i ∑_{j ∈ J} ξ_j y_j) dP_J (y)` of a projective
family of probability measures `P_J` on `ℝ^J`.

* `minlos_exists`: there is a countably additive Borel probability measure `μ` on `ℝ^ι` whose
  finite-dimensional marginals are the `P_J` and whose characteristic functional on finitely
  supported test vectors `ξ` is `φ_J (ξ)` (Kolmogorov extension; the factors `ℝ` are Polish).
* `minlos_unique_of_charFun`: a probability measure on `ℝ^ι` is determined by its
  characteristic functional on finitely supported test vectors.
* `minlos_tight`: the extension is *tight* in the product topology: for every `δ > 0` there is a
  compact box `∏ [-R_i, R_i]` of `μ`-measure at least `1 - δ` (`ι` countable).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace MinlosTheorem

variable {ι : Type*}

/-- Finite-dimensional characteristic function `φ_J (ξ) = ∫ exp (i ∑ ξ_j y_j) dP_J`. -/
noncomputable def finCharFun (P : ∀ J : Finset ι, Measure (J → ℝ)) (J : Finset ι) (ξ : J → ℝ) :
    ℂ :=
  ∫ y, Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (y j : ℂ)) ∂(P J)

/-- Characteristic functional of a measure on `ℝ^ι` at a test vector supported in `J`. -/
noncomputable def charFunctional (μ : Measure (ι → ℝ)) (J : Finset ι) (ξ : J → ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * ∑ j : J, (ξ j : ℂ) * (x j : ℂ)) ∂μ

lemma measurable_phase (J : Finset ι) (ξ : J → ℝ) :
    Measurable fun y : J → ℝ => Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (y j : ℂ)) := by
  fun_prop

/-- The characteristic functional of a projective limit is the finite-dimensional one. -/
lemma charFunctional_eq_finCharFun {P : ∀ J : Finset ι, Measure (J → ℝ)} {μ : Measure (ι → ℝ)}
    (hμ : IsProjectiveLimit μ P) (J : Finset ι) (ξ : J → ℝ) :
    charFunctional μ J ξ = finCharFun P J ξ := by
  unfold charFunctional finCharFun
  rw [← hμ J, integral_map J.measurable_restrict.aemeasurable
    (measurable_phase J ξ).aestronglyMeasurable]
  rfl

/-- **Minlos-type existence** (Kolmogorov extension): a projective family of probability
measures on the finite products `ℝ^J` has a probability-measure projective limit on `ℝ^ι` whose
characteristic functional is the given family of finite-dimensional characteristic functions. -/
theorem minlos_exists (P : ∀ J : Finset ι, Measure (J → ℝ)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) :
    ∃ μ : Measure (ι → ℝ), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P ∧
      ∀ (J : Finset ι) (ξ : J → ℝ), charFunctional μ J ξ = finCharFun P J ξ := by
  have hlim := isProjectiveLimit_projectiveLimit hP
  exact ⟨projectiveLimit P hP, hlim.isProbabilityMeasure, hlim,
    fun J ξ => charFunctional_eq_finCharFun hlim J ξ⟩

/-- Uniqueness of the projective limit. -/
theorem minlos_unique (P : ∀ J : Finset ι, Measure (J → ℝ)) [∀ J, IsFiniteMeasure (P J)]
    {μ ν : Measure (ι → ℝ)} (hμ : IsProjectiveLimit μ P) (hν : IsProjectiveLimit ν P) :
    μ = ν :=
  hμ.unique hν

/-- A finite measure on `ℝ^J` is determined by `∫ exp (i ∑ ξ_j y_j)`, `ξ : J → ℝ`. -/
lemma ext_of_phase_eq [DecidableEq ι] {J : Finset ι} {m n : Measure (J → ℝ)} [IsFiniteMeasure m]
    [IsFiniteMeasure n]
    (h : ∀ ξ : J → ℝ, ∫ y, Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (y j : ℂ)) ∂m =
      ∫ y, Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (y j : ℂ)) ∂n) : m = n := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : ∀ y : J → ℝ, (L y : ℂ) = ∑ j, ((L (Pi.single j 1) : ℝ) : ℂ) * (y j : ℂ) := by
    intro y
    have : L y = ∑ j, L (Pi.single j 1) * y j := by
      conv_lhs => rw [pi_eq_sum_univ y]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      exact congrArg (fun z => L z * y j) (funext fun k => by simp [Pi.single_apply, eq_comm])
    rw [this]
    push_cast
    rfl
  have key : ∀ q : Measure (J → ℝ), charFunDual q L =
      ∫ y, Complex.exp (Complex.I * ∑ j, ((L (Pi.single j 1) : ℝ) : ℂ) * (y j : ℂ)) ∂q := by
    intro q
    rw [charFunDual_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← hL y, mul_comm]
  rw [key, key]
  exact h _

/-- A probability measure on `ℝ^ι` is determined by its characteristic functional on finitely
supported test vectors. -/
theorem minlos_unique_of_charFun {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (J : Finset ι) (ξ : J → ℝ), charFunctional μ J ξ = charFunctional ν J ξ) :
    μ = ν := by
  classical
  have hmarg : ∀ J : Finset ι, μ.map J.restrict = ν.map J.restrict := by
    intro J
    have : IsFiniteMeasure (μ.map J.restrict) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (ν.map J.restrict) := Measure.isFiniteMeasure_map _ _
    refine ext_of_phase_eq fun ξ => ?_
    have := h J ξ
    unfold charFunctional at this
    rw [integral_map J.measurable_restrict.aemeasurable
        (measurable_phase J ξ).aestronglyMeasurable,
      integral_map J.measurable_restrict.aemeasurable
        (measurable_phase J ξ).aestronglyMeasurable]
    exact this
  have : ∀ J : Finset ι, IsFiniteMeasure (μ.map J.restrict) := fun J =>
    Measure.isFiniteMeasure_map _ _
  exact (show IsProjectiveLimit μ (fun J : Finset ι => μ.map J.restrict) from fun J => rfl).unique
    (fun J => (hmarg J).symm)

/-- **Minlos tightness in the product topology**: for countable `ι`, any probability measure
`μ` on `ℝ^ι` is tight: for every `δ > 0`, there is a compact box `K = ∏ i, [-R i, R i]`
with `1 - ENNReal.ofReal δ ≤ μ K`. -/
theorem minlos_tight [Countable ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (ι → ℝ), IsCompact K ∧ MeasurableSet K ∧ 1 - ENNReal.ofReal δ ≤ μ K := by
  classical
  let e := Encodable.ofCountable ι
  have hcoord : ∀ i : ι, ∃ R : ℝ, 0 ≤ R ∧
      μ {x : ι → ℝ | R < |x i|} ≤ ENNReal.ofReal (δ / 2 ^ (@Encodable.encode ι e i + 1)) := by
    intro i
    let ν := μ.map (fun x : ι → ℝ => x i)
    have hν : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hlim : Tendsto (fun n : ℕ => ν (Set.Icc (-(n : ℝ)) (n : ℝ))) atTop (𝓝 1) := by
      have hunion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ := by
        ext r; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge |r|
        exact ⟨n, by linarith [neg_le_abs r, abs_nonneg r], by linarith [le_abs_self r]⟩
      have hmono : Monotone (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) := by
        intro m n hmn x hx
        exact ⟨by linarith [hx.1, show (m : ℝ) ≤ n by exact_mod_cast hmn],
          by linarith [hx.2, show (m : ℝ) ≤ n by exact_mod_cast hmn]⟩
      have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
      rw [hunion, measure_univ] at ht
      exact ht
    have hlt1 : (1 : ℝ≥0∞) - ENNReal.ofReal (δ / 2 ^ (@Encodable.encode ι e i + 1)) < 1 := by
      refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (Ici_mem_nhds hlt1))
    refine ⟨N, Nat.cast_nonneg N, ?_⟩
    have hcompl : {x : ι → ℝ | (N : ℝ) < |x i|} = (fun x : ι → ℝ => x i) ⁻¹' (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
    rw [hcompl, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl]
    rw [measure_compl measurableSet_Icc (measure_ne_top ν _), measure_univ]
    exact tsub_le_iff_left.mpr (by rw [add_comm]; exact tsub_le_iff_left.mp (hN N le_rfl))
  choose R hR_nn hR_tail using hcoord
  let K : Set (ι → ℝ) := Set.pi Set.univ fun i => Set.Icc (-R i) (R i)
  refine ⟨K, isCompact_univ_pi fun _ => isCompact_Icc, MeasurableSet.univ_pi fun _ => measurableSet_Icc, ?_⟩
  have hK_compl : Kᶜ = ⋃ i : ι, {x : ι → ℝ | R i < |x i|} := by
    ext x
    simp only [K, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_imp_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, not_forall]
    simp_rw [← abs_le, not_le]
  have hmeas_compl : μ Kᶜ ≤ ENNReal.ofReal δ := by
    rw [hK_compl]
    calc μ (⋃ i : ι, {x : ι → ℝ | R i < |x i|})
        ≤ ∑' i : ι, μ {x : ι → ℝ | R i < |x i|} := measure_iUnion_le _
      _ ≤ ∑' i : ι, ENNReal.ofReal (δ / 2 ^ (@Encodable.encode ι e i + 1)) :=
          tsum_le_tsum hR_tail
      _ ≤ ENNReal.ofReal δ := by
          have hsum_nn : Summable (fun n : ℕ => δ / 2 ^ (n + 1)) := by
            have := summable_geometric_two.mul_left (δ / 2)
            refine this.congr fun n => ?_
            rw [pow_succ', one_div, inv_pow]
            ring
          have htsum : (∑' n : ℕ, δ / 2 ^ (n + 1)) = δ := by
            have h2 := tsum_geometric_two
            calc ∑' n : ℕ, δ / 2 ^ (n + 1)
                = ∑' n : ℕ, (δ / 2) * ((1 / 2 : ℝ) ^ n) := by
                  congr 1; ext n; rw [pow_succ', one_div, inv_pow]; ring
              _ = (δ / 2) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
              _ = (δ / 2) * 2 := by rw [h2]
              _ = δ := by ring
          have hinj : Function.Injective (@Encodable.encode ι e) := @Encodable.encode_injective ι e
          calc ∑' i : ι, ENNReal.ofReal (δ / 2 ^ (@Encodable.encode ι e i + 1))
              ≤ ∑' n : ℕ, ENNReal.ofReal (δ / 2 ^ (n + 1)) :=
                tsum_comp_le_tsum_of_injective hinj fun n => ENNReal.ofReal (δ / 2 ^ (n + 1))
            _ = ENNReal.ofReal (∑' n : ℕ, δ / 2 ^ (n + 1)) :=
                (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_nn).symm
            _ = ENNReal.ofReal δ := by rw [htsum]
  rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (measure_ne_top μ _),
    measure_univ] at hmeas_compl
  exact tsub_le_iff_left.mpr (by rw [add_comm]; exact tsub_le_iff_left.mp hmeas_compl)

end MinlosTheorem

end
