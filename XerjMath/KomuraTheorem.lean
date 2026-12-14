module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Komura's Theorem (Almost-Everywhere Differentiability of Hilbert-Valued Lipschitz Maps)

This file formalizes **Komura's theorem** (1967): every Lipschitz function `f : ℝ → H` into a
real Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) is
differentiable almost everywhere on `ℝ`, satisfies `‖deriv f t‖ ≤ K` wherever differentiable
(hence almost everywhere), and satisfies the **Bochner Fundamental Theorem of Calculus**:
`f b - f a = ∫ t in a..b, deriv f t` for all `a, b : ℝ`.

## Main Results
- `norm_deriv_le_of_lipschitzWith`: `‖deriv f t‖ ≤ K` wherever `f` is differentiable.
- `komura_interval_ftc`: on any `[a, b]` (`a < b`), there exists `g ∈ L²(Ioc a b; H)` such that
  `f x - f a = ∫ t in a..x, g t` for all `x ∈ [a, b]`, and `HasDerivAt f (g t) t` a.e. on `(a, b)`.
- `komura_ae_differentiableAt`: `∀ᵐ t : ℝ, DifferentiableAt ℝ f t`.
- `komura_ae_norm_deriv_le`: `∀ᵐ t : ℝ, ‖deriv f t‖ ≤ K`.
- `komura_bochner_ftc`: `∀ a b : ℝ, f b - f a = ∫ t in a..b, deriv f t`.
-/

public section

namespace KomuraTheorem

open MeasureTheory Set Filter

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Wherever a `K`-Lipschitz function `f : ℝ → H` is differentiable, its derivative has norm
at most `K`. -/
theorem norm_deriv_le_of_lipschitzWith {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f)
    {t : ℝ} (hd : DifferentiableAt ℝ f t) : ‖deriv f t‖ ≤ K := by
  have h_tend : Tendsto (fun y : ℝ => ‖slope f t y‖) (nhdsWithin t {t}ᶜ) (nhds ‖deriv f t‖) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).norm
  refine le_of_tendsto h_tend ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy_ne : y - t ≠ 0 := sub_ne_zero.mpr hy
  rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
  have h_lip : ‖f y - f t‖ ≤ (K : ℝ) * |y - t| := by
    simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le_mul y t
  calc |y - t|⁻¹ * ‖f y - f t‖
      ≤ |y - t|⁻¹ * ((K : ℝ) * |y - t|) := mul_le_mul_of_nonneg_left h_lip (by positivity)
    _ = (K : ℝ) := by
        rw [mul_comm (K : ℝ) _, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hy_ne), one_mul]

section DyadicL2

private noncomputable def pt (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / (2 : ℝ) ^ n)

private noncomputable def subIoc (a b : ℝ) (n k : ℕ) : Set ℝ :=
  Ioc (pt a b n k) (pt a b n (k + 1))

private noncomputable def dyadicCoeff (f : ℝ → H) (a b : ℝ) (n k : ℕ) : H :=
  ((b - a) / (2 : ℝ) ^ n)⁻¹ • (f (pt a b n (k + 1)) - f (pt a b n k))

private noncomputable def dyadicDeriv (f : ℝ → H) (a b : ℝ) (n : ℕ) (t : ℝ) : H :=
  ∑ k ∈ Finset.range (2 ^ n), (subIoc a b n k).indicator (fun _ => dyadicCoeff f a b n k) t

private lemma pt_mono {a b : ℝ} (hab : a < b) (n : ℕ) : Monotone (pt a b n) := by
  intro i j hij
  dsimp only [pt]
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ n := by positivity
  gcongr

private lemma pt_zero (a b : ℝ) (n : ℕ) : pt a b n 0 = a := by
  simp [pt]

private lemma pt_pow {a b : ℝ} (n : ℕ) : pt a b n (2 ^ n) = b := by
  dsimp only [pt]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp [h2]
  ring

private lemma pt_refine (a b : ℝ) (n d k : ℕ) :
    pt a b (n + d) (k * 2 ^ d) = pt a b n k := by
  dsimp only [pt]
  push_cast
  rw [pow_add]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2n, h2d]

private lemma subIoc_pairwiseDisjoint {a b : ℝ} (hab : a < b) (n : ℕ) :
    (Finset.range (2 ^ n) : Set ℕ).PairwiseDisjoint (subIoc a b n) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_iff]
  intro t ⟨hti, htj⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h1 : pt a b n (i + 1) ≤ pt a b n j := pt_mono hab n (Nat.succ_le_of_lt hlt)
    linarith [hti.2, htj.1]
  · have h1 : pt a b n (j + 1) ≤ pt a b n i := pt_mono hab n (Nat.succ_le_of_lt hlt)
    linarith [htj.2, hti.1]

private lemma iUnion_subIoc {a b : ℝ} (hab : a < b) (n : ℕ) :
    (⋃ k ∈ Finset.range (2 ^ n), subIoc a b n k) = Ioc a b := by
  ext t
  simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_Ioc]
  constructor
  · rintro ⟨k, hk, htk⟩
    have h1 : a ≤ pt a b n k := by simpa [pt_zero] using pt_mono hab n (Nat.zero_le k)
    have h2 : pt a b n (k + 1) ≤ b := by simpa [pt_pow] using pt_mono hab n hk
    exact ⟨lt_of_le_of_lt h1 htk.1, le_trans htk.2 h2⟩
  · intro ⟨hat, htb⟩
    let hstep := (b - a) / (2 : ℝ) ^ n
    have hh : 0 < hstep := by dsimp only [hstep]; positivity
    have h_pos : 0 < (t - a) / hstep := div_pos (sub_pos.mpr hat) hh
    have h_le : (t - a) / hstep ≤ (2 : ℝ) ^ n := by
      rw [div_le_iff₀ hh]
      dsimp only [hstep]
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      calc t - a ≤ b - a := by linarith
        _ = (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) := by field_simp [h2]
    let c : ℕ := Nat.ceil ((t - a) / hstep)
    have hc_pos : 0 < c := Nat.ceil_pos.mpr h_pos
    have hc_le : c ≤ 2 ^ n := Nat.ceil_le.mpr (by exact_mod_cast h_le)
    refine ⟨c - 1, by omega, ?_, ?_⟩
    · have hlt : ((c - 1 : ℕ) : ℝ) < (t - a) / hstep := Nat.lt_ceil.mp (by omega)
      rw [lt_div_iff₀ hh] at hlt
      dsimp only [pt, hstep]
      linarith
    · have hle : (t - a) / hstep ≤ (c : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hh] at hle
      have hc1 : ((c - 1 + 1 : ℕ) : ℝ) = (c : ℝ) := by
        have : c - 1 + 1 = c := by omega
        rw [this]
      dsimp only [pt, hstep]
      rw [hc1]
      linarith

private lemma iUnion_subIoc_prefix {a b : ℝ} (hab : a < b) {m K0 : ℕ} (_hK : K0 ≤ 2 ^ m) :
    (⋃ j ∈ Finset.range K0, subIoc a b m j) = Ioc a (pt a b m K0) := by
  ext t
  simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_Ioc]
  constructor
  · rintro ⟨j, hj, htj⟩
    have h1 : a ≤ pt a b m j := by simpa [pt_zero] using pt_mono hab m (Nat.zero_le j)
    have h2 : pt a b m (j + 1) ≤ pt a b m K0 := pt_mono hab m hj
    exact ⟨lt_of_le_of_lt h1 htj.1, le_trans htj.2 h2⟩
  · intro ⟨hat, htb⟩
    let hstep := (b - a) / (2 : ℝ) ^ m
    have hh : 0 < hstep := by dsimp only [hstep]; positivity
    have h_pos : 0 < (t - a) / hstep := div_pos (sub_pos.mpr hat) hh
    have h_le : (t - a) / hstep ≤ (K0 : ℝ) := by
      rw [div_le_iff₀ hh]
      dsimp only [pt, hstep] at htb ⊢
      linarith
    let c : ℕ := Nat.ceil ((t - a) / hstep)
    have hc_pos : 0 < c := Nat.ceil_pos.mpr h_pos
    have hc_le : c ≤ K0 := Nat.ceil_le.mpr (by exact_mod_cast h_le)
    refine ⟨c - 1, by omega, ?_, ?_⟩
    · have hlt : ((c - 1 : ℕ) : ℝ) < (t - a) / hstep := Nat.lt_ceil.mp (by omega)
      rw [lt_div_iff₀ hh] at hlt
      dsimp only [pt, hstep]
      linarith
    · have hle : (t - a) / hstep ≤ (c : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hh] at hle
      have hc1 : ((c - 1 + 1 : ℕ) : ℝ) = (c : ℝ) := by
        have : c - 1 + 1 = c := by omega
        rw [this]
      dsimp only [pt, hstep]
      rw [hc1]
      linarith

private lemma subIoc_refine {a b : ℝ} (hab : a < b) (n d k : ℕ) :
    (⋃ j ∈ Finset.Ico (k * 2 ^ d) ((k + 1) * 2 ^ d), subIoc a b (n + d) j) = subIoc a b n k := by
  ext t
  simp only [mem_iUnion, Finset.mem_Ico, exists_prop, subIoc, mem_Ioc]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, htj⟩
    have h1 : pt a b n k ≤ pt a b (n + d) j := by
      rw [← pt_refine a b n d k]
      exact pt_mono hab (n + d) hj1
    have h2 : pt a b (n + d) (j + 1) ≤ pt a b n (k + 1) := by
      rw [← pt_refine a b n d (k + 1)]
      exact pt_mono hab (n + d) hj2
    exact ⟨lt_of_le_of_lt h1 htj.1, le_trans htj.2 h2⟩
  · intro ⟨ht1, ht2⟩
    let hstep := (b - a) / (2 : ℝ) ^ (n + d)
    have hh : 0 < hstep := by dsimp only [hstep]; positivity
    have h1 : pt a b n k = pt a b (n + d) (k * 2 ^ d) := (pt_refine a b n d k).symm
    have h2 : pt a b n (k + 1) = pt a b (n + d) ((k + 1) * 2 ^ d) := (pt_refine a b n d (k + 1)).symm
    have h_gt : ((k * 2 ^ d : ℕ) : ℝ) < (t - a) / hstep := by
      rw [lt_div_iff₀ hh]
      dsimp only [pt, hstep] at h1 ht1 ⊢
      linarith
    have h_le : (t - a) / hstep ≤ (((k + 1) * 2 ^ d : ℕ) : ℝ) := by
      rw [div_le_iff₀ hh]
      dsimp only [pt, hstep] at h2 ht2 ⊢
      linarith
    let c : ℕ := Nat.ceil ((t - a) / hstep)
    have hc_gt : k * 2 ^ d < c := Nat.lt_ceil.mpr (by exact_mod_cast h_gt)
    have hc_le : c ≤ (k + 1) * 2 ^ d := Nat.ceil_le.mpr (by exact_mod_cast h_le)
    refine ⟨c - 1, ⟨by omega, by omega⟩, ?_, ?_⟩
    · have hlt : ((c - 1 : ℕ) : ℝ) < (t - a) / hstep := Nat.lt_ceil.mp (by omega)
      rw [lt_div_iff₀ hh] at hlt
      dsimp only [pt, hstep]
      linarith
    · have hle : (t - a) / hstep ≤ (c : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hh] at hle
      have hc1 : ((c - 1 + 1 : ℕ) : ℝ) = (c : ℝ) := by
        have : c - 1 + 1 = c := by omega
        rw [this]
      dsimp only [pt, hstep]
      rw [hc1]
      linarith

omit [CompleteSpace H] in
private lemma dyadicDeriv_norm_le {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) :
    ‖dyadicDeriv f a b n t‖ ≤ K := by
  by_cases ht : ∃ k ∈ Finset.range (2 ^ n), t ∈ subIoc a b n k
  · obtain ⟨k, hk, htk⟩ := ht
    have h_sum : dyadicDeriv f a b n t = dyadicCoeff f a b n k := by
      dsimp only [dyadicDeriv]
      rw [Finset.sum_eq_single k]
      · simp [htk]
      · intro j hj hjk
        have hdisj := subIoc_pairwiseDisjoint hab n hk hj hjk.symm
        have hnot : t ∉ subIoc a b n j := fun h => hdisj.le_bot ⟨htk, h⟩
        simp [hnot]
      · intro h_abs; exact absurd hk h_abs
    rw [h_sum]
    dsimp only [dyadicCoeff]
    have hh : 0 < (b - a) / (2 : ℝ) ^ n := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    have h_lip : ‖f (pt a b n (k + 1)) - f (pt a b n k)‖ ≤
        (K : ℝ) * ((b - a) / (2 : ℝ) ^ n) := by
      have h_dist := hf.dist_le_mul (pt a b n (k + 1)) (pt a b n k)
      have h_eq : dist (pt a b n (k + 1)) (pt a b n k) = (b - a) / (2 : ℝ) ^ n := by
        rw [Real.dist_eq, abs_of_pos]
        · dsimp only [pt]; push_cast; ring
        · dsimp only [pt]; push_cast; linarith
      rw [h_eq] at h_dist
      simpa [dist_eq_norm] using h_dist
    calc ((b - a) / (2 : ℝ) ^ n)⁻¹ * ‖f (pt a b n (k + 1)) - f (pt a b n k)‖
        ≤ ((b - a) / (2 : ℝ) ^ n)⁻¹ * ((K : ℝ) * ((b - a) / (2 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_left h_lip (by positivity)
      _ = K := by rw [mul_comm (K : ℝ) _, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  · push Not at ht
    have h_zero : dyadicDeriv f a b n t = 0 := by
      dsimp only [dyadicDeriv]
      apply Finset.sum_eq_zero
      intro k hk
      simp [ht k hk]
    rw [h_zero, norm_zero]
    exact K.coe_nonneg

omit [CompleteSpace H] in
private lemma dyadicDeriv_aestronglyMeasurable (f : ℝ → H) (a b : ℝ) (n : ℕ) :
    AEStronglyMeasurable (dyadicDeriv f a b n) volume := by
  unfold dyadicDeriv
  convert Finset.aestronglyMeasurable_sum (μ := volume) (Finset.range (2 ^ n))
    (f := fun k t => (subIoc a b n k).indicator (fun _ => dyadicCoeff f a b n k) t) fun k _ =>
    aestronglyMeasurable_const.indicator measurableSet_Ioc using 1
  ext t
  simp [Finset.sum_apply]

omit [CompleteSpace H] in
private lemma dyadicDeriv_memLp {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    MemLp (dyadicDeriv f a b n) 2 (volume.restrict (Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound (dyadicDeriv_aestronglyMeasurable f a b n).restrict K
    (Eventually.of_forall (dyadicDeriv_norm_le hf hab n))

private lemma dyadicDeriv_setIntegral_single {K : NNReal} {f : ℝ → H} (_hf : LipschitzWith K f)
    {a b : ℝ} (hab : a < b) {m j : ℕ} (hj : j < 2 ^ m) :
    ∫ t in subIoc a b m j, dyadicDeriv f a b m t ∂volume =
      f (pt a b m (j + 1)) - f (pt a b m j) := by
  have h_eq : EqOn (dyadicDeriv f a b m) (fun _ => dyadicCoeff f a b m j)
      (subIoc a b m j) := by
    intro t ht
    dsimp only [dyadicDeriv]
    rw [Finset.sum_eq_single j]
    · simp [ht]
    · intro i hi hij
      have hdisj := subIoc_pairwiseDisjoint hab m (Finset.mem_range.mpr hj) hi hij.symm
      have hnot : t ∉ subIoc a b m i := fun h => hdisj.le_bot ⟨ht, h⟩
      simp [hnot]
    · intro h_abs; exact absurd (Finset.mem_range.mpr hj) h_abs
  have h_meas : MeasurableSet (subIoc a b m j) := measurableSet_Ioc
  rw [setIntegral_congr_fun h_meas h_eq, setIntegral_const]
  have h_vol : volume.real (subIoc a b m j) = (b - a) / (2 : ℝ) ^ m := by
    rw [subIoc, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal]
    · dsimp only [pt]; push_cast; ring
    · dsimp only [pt]; push_cast; linarith [show (0 : ℝ) < (b - a) / (2 : ℝ) ^ m by positivity]
  rw [h_vol]
  dsimp only [dyadicCoeff]
  have hh : (b - a) / (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← mul_smul, mul_inv_cancel₀ hh, one_smul]

private lemma dyadicDeriv_setIntegral_subIoc {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a < b) {n d k : ℕ} (hk : k < 2 ^ n) :
    ∫ t in subIoc a b n k, dyadicDeriv f a b (n + d) t ∂volume =
      f (pt a b n (k + 1)) - f (pt a b n k) := by
  let S := Finset.Ico (k * 2 ^ d) ((k + 1) * 2 ^ d)
  have h_union : (⋃ j ∈ S, subIoc a b (n + d) j) = subIoc a b n k :=
    subIoc_refine hab n d k
  have h_disj : (S : Set ℕ).PairwiseDisjoint (subIoc a b (n + d)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro t ⟨hti, htj⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : pt a b (n + d) (i + 1) ≤ pt a b (n + d) j :=
        pt_mono hab (n + d) (Nat.succ_le_of_lt hlt)
      linarith [hti.2, htj.1]
    · have h1 : pt a b (n + d) (j + 1) ≤ pt a b (n + d) i :=
        pt_mono hab (n + d) (Nat.succ_le_of_lt hlt)
      linarith [htj.2, hti.1]
  have h_int : ∀ j ∈ S,
      IntegrableOn (dyadicDeriv f a b (n + d)) (subIoc a b (n + d) j) volume := fun j _ =>
    IntegrableOn.of_bound measure_Ioc_lt_top
      (dyadicDeriv_aestronglyMeasurable f a b (n + d)).restrict K
      (Eventually.of_forall (dyadicDeriv_norm_le hf hab (n + d)))
  have h_meas : ∀ j, MeasurableSet (subIoc a b (n + d) j) := fun _ => measurableSet_Ioc
  rw [← h_union, integral_biUnion_finset S (fun j _ => h_meas j) h_disj h_int]
  have h_each : ∀ j ∈ S,
      ∫ t in subIoc a b (n + d) j, dyadicDeriv f a b (n + d) t ∂volume =
        f (pt a b (n + d) (j + 1)) - f (pt a b (n + d) j) := by
    intro j hj
    have hj_lt : j < 2 ^ (n + d) := by
      have h1 : j < (k + 1) * 2 ^ d := (Finset.mem_Ico.mp hj).2
      have h2 : (k + 1) * 2 ^ d ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hk
      rw [pow_add]
      omega
    exact dyadicDeriv_setIntegral_single hf hab hj_lt
  rw [Finset.sum_congr rfl h_each]
  have h_le : k * 2 ^ d ≤ (k + 1) * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) (Nat.le_succ k)
  rw [Finset.sum_Ico_sub (fun j => f (pt a b (n + d) j)) h_le,
    pt_refine a b n d (k + 1), pt_refine a b n d k]

private lemma dyadicDeriv_setIntegral_prefix {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a < b) {m K0 : ℕ} (hK : K0 ≤ 2 ^ m) :
    ∫ t in a..(pt a b m K0), dyadicDeriv f a b m t ∂volume = f (pt a b m K0) - f a := by
  have ha_le : a ≤ pt a b m K0 := by simpa [pt_zero] using pt_mono hab m (Nat.zero_le K0)
  rw [intervalIntegral.integral_of_le ha_le, ← iUnion_subIoc_prefix hab hK]
  have h_disj : (Finset.range K0 : Set ℕ).PairwiseDisjoint (subIoc a b m) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro t ⟨hti, htj⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : pt a b m (i + 1) ≤ pt a b m j := pt_mono hab m (Nat.succ_le_of_lt hlt)
      linarith [hti.2, htj.1]
    · have h1 : pt a b m (j + 1) ≤ pt a b m i := pt_mono hab m (Nat.succ_le_of_lt hlt)
      linarith [htj.2, hti.1]
  have h_int : ∀ j ∈ Finset.range K0,
      IntegrableOn (dyadicDeriv f a b m) (subIoc a b m j) volume := fun j _ =>
    IntegrableOn.of_bound measure_Ioc_lt_top
      (dyadicDeriv_aestronglyMeasurable f a b m).restrict K
      (Eventually.of_forall (dyadicDeriv_norm_le hf hab m))
  have h_meas : ∀ j, MeasurableSet (subIoc a b m j) := fun _ => measurableSet_Ioc
  rw [integral_biUnion_finset (Finset.range K0) (fun j _ => h_meas j) h_disj h_int]
  have h_each : ∀ j ∈ Finset.range K0,
      ∫ t in subIoc a b m j, dyadicDeriv f a b m t ∂volume =
        f (pt a b m (j + 1)) - f (pt a b m j) := fun j hj =>
    dyadicDeriv_setIntegral_single hf hab (lt_of_lt_of_le (Finset.mem_range.mp hj) hK)
  rw [Finset.sum_congr rfl h_each, Finset.sum_range_sub (fun j => f (pt a b m j)) K0, pt_zero]

/-- **Interval Bochner FTC for Hilbert-Valued Lipschitz Maps**:
For any `K`-Lipschitz `f : ℝ → H` and `a < b`, there exists `g : ℝ → H` such that
`IntervalIntegrable g volume a b`, `∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, g t`,
and `HasDerivAt f (g t) t` for a.e. `t ∈ Ioo a b`. -/
theorem komura_interval_ftc {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a < b) :
    ∃ g : ℝ → H, IntervalIntegrable g volume a b ∧
      (∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, g t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt f (g t) t) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G : ℕ → (ℝ →₂[μ] H) := fun n => (dyadicDeriv_memLp hf hab n).toLp (dyadicDeriv f a b n)
  have hG_orthog : ∀ n d : ℕ, inner ℝ (G n) (G (n + d) - G n) = 0 := by
    intro n d
    rw [L2.inner_def]
    have h_ae1 : G n =ᵐ[μ] dyadicDeriv f a b n := MemLp.coeFn_toLp _
    have h_ae2 : (G (n + d) - G n : ℝ →₂[μ] H) =ᵐ[μ]
        fun t => dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t := by
      have h1 : G (n + d) =ᵐ[μ] dyadicDeriv f a b (n + d) := MemLp.coeFn_toLp _
      have hsub := Lp.coeFn_sub (G (n + d)) (G n)
      filter_upwards [hsub, h1, h_ae1] with t ht ht1 ht2
      simp only [Pi.sub_apply] at ht ⊢
      rw [ht, ht1, ht2]
    have h_ae_inner : (fun t => inner ℝ ((G n : ℝ → H) t) (((G (n + d) - G n : ℝ →₂[μ] H) : ℝ → H) t)) =ᵐ[μ]
        fun t => inner ℝ (dyadicDeriv f a b n t) (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t) := by
      filter_upwards [h_ae1, h_ae2] with t ht1 ht2
      rw [ht1, ht2]
    rw [integral_congr_ae h_ae_inner]
    change ∫ t in Ioc a b, inner ℝ (dyadicDeriv f a b n t)
        (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t) ∂volume = 0
    have h_int_sub : ∀ k ∈ Finset.range (2 ^ n),
        IntegrableOn (fun t => inner ℝ (dyadicDeriv f a b n t)
          (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t)) (subIoc a b n k) volume := by
      intro k _
      refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ ((K : ℝ) * (2 * (K : ℝ))) ?_
      · exact (continuous_inner.comp_aestronglyMeasurable
          ((dyadicDeriv_aestronglyMeasurable f a b n).prodMk
            ((dyadicDeriv_aestronglyMeasurable f a b (n + d)).sub
              (dyadicDeriv_aestronglyMeasurable f a b n)))).restrict
      · filter_upwards with t
        rw [Real.norm_eq_abs]
        calc |inner ℝ (dyadicDeriv f a b n t) (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t)|
            ≤ ‖dyadicDeriv f a b n t‖ * ‖dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t‖ :=
              abs_real_inner_le_norm (dyadicDeriv f a b n t)
                (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t)
          _ ≤ (K : ℝ) * (‖dyadicDeriv f a b (n + d) t‖ + ‖dyadicDeriv f a b n t‖) :=
              mul_le_mul (dyadicDeriv_norm_le hf hab n t)
                (norm_sub_le (dyadicDeriv f a b (n + d) t) (dyadicDeriv f a b n t))
                (norm_nonneg _) K.coe_nonneg
          _ ≤ (K : ℝ) * (2 * (K : ℝ)) := by
              have h1 := dyadicDeriv_norm_le hf hab (n + d) t
              have h2 := dyadicDeriv_norm_le hf hab n t
              gcongr
              linarith
    have h_meas_n : ∀ k, MeasurableSet (subIoc a b n k) := fun _ => measurableSet_Ioc
    rw [← iUnion_subIoc hab n,
      integral_biUnion_finset (Finset.range (2 ^ n)) (fun k _ => h_meas_n k)
        (subIoc_pairwiseDisjoint hab n) h_int_sub]
    apply Finset.sum_eq_zero
    intro k hk
    have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
    have h_eq_k : EqOn
        (fun t => inner ℝ (dyadicDeriv f a b n t) (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t))
        (fun t => inner ℝ (dyadicCoeff f a b n k) (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t))
        (subIoc a b n k) := by
      intro t ht
      dsimp only [dyadicDeriv]
      rw [Finset.sum_eq_single k]
      · simp [ht]
      · intro j hj hjk
        have hdisj := subIoc_pairwiseDisjoint hab n hk hj hjk.symm
        have hnot : t ∉ subIoc a b n j := fun h => hdisj.le_bot ⟨ht, h⟩
        simp [hnot]
      · intro h_abs; exact absurd hk h_abs
    rw [setIntegral_congr_fun (h_meas_n k) h_eq_k]
    have h_int_diff : IntegrableOn (fun t => dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t)
        (subIoc a b n k) volume := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((dyadicDeriv_aestronglyMeasurable f a b (n + d)).sub
          (dyadicDeriv_aestronglyMeasurable f a b n)).restrict (2 * (K : ℝ)) ?_
      filter_upwards with t
      have h1 := dyadicDeriv_norm_le hf hab (n + d) t
      have h2 := dyadicDeriv_norm_le hf hab n t
      exact (norm_sub_le _ _).trans (by linarith)
    have h_pull := (innerSL ℝ (dyadicCoeff f a b n k)).integral_comp_comm h_int_diff
    change (∫ t in subIoc a b n k, inner ℝ (dyadicCoeff f a b n k)
        (dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t)) =
      inner ℝ (dyadicCoeff f a b n k)
        (∫ t in subIoc a b n k, dyadicDeriv f a b (n + d) t - dyadicDeriv f a b n t) at h_pull
    rw [h_pull]
    have h_int_m : IntegrableOn (dyadicDeriv f a b (n + d)) (subIoc a b n k) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        (dyadicDeriv_aestronglyMeasurable f a b (n + d)).restrict K
        (Eventually.of_forall (dyadicDeriv_norm_le hf hab (n + d)))
    have h_int_n : IntegrableOn (dyadicDeriv f a b n) (subIoc a b n k) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        (dyadicDeriv_aestronglyMeasurable f a b n).restrict K
        (Eventually.of_forall (dyadicDeriv_norm_le hf hab n))
    rw [integral_sub h_int_m h_int_n,
      dyadicDeriv_setIntegral_subIoc hf hab hk_lt,
      show dyadicDeriv f a b n = dyadicDeriv f a b (n + 0) from rfl,
      dyadicDeriv_setIntegral_subIoc hf hab (d := 0) hk_lt,
      sub_self, inner_zero_right]
  have hG_pyth : ∀ n d : ℕ, ‖G (n + d)‖ ^ 2 = ‖G n‖ ^ 2 + ‖G (n + d) - G n‖ ^ 2 := by
    intro n d
    have h_eq : G (n + d) = G n + (G (n + d) - G n) := by abel
    conv_lhs => rw [h_eq]
    rw [norm_add_sq_real, hG_orthog n d]
    ring
  have hG_mono : Monotone (fun n => ‖G n‖ ^ 2) := by
    intro n m hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    linarith [hG_pyth n d, sq_nonneg ‖G (n + d) - G n‖]
  have hG_bdd : ∀ n : ℕ, ‖G n‖ ^ 2 ≤ (K : ℝ) ^ 2 * (b - a) := by
    intro n
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h_ae : (fun t => inner ℝ ((G n : ℝ → H) t) ((G n : ℝ → H) t)) =ᵐ[μ]
        fun t => ‖dyadicDeriv f a b n t‖ ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp (dyadicDeriv_memLp hf hab n)] with t ht
      rw [ht, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae h_ae]
    have h_int1 : Integrable (fun t => ‖dyadicDeriv f a b n t‖ ^ 2) μ := by
      refine Integrable.of_bound
        ((dyadicDeriv_aestronglyMeasurable f a b n).norm.pow 2).restrict ((K : ℝ) ^ 2) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (dyadicDeriv_norm_le hf hab n t) 2
    have h_int2 : Integrable (fun _ : ℝ => (K : ℝ) ^ 2) μ := integrable_const _
    have h_le := integral_mono h_int1 h_int2 (fun t =>
      pow_le_pow_left₀ (norm_nonneg _) (dyadicDeriv_norm_le hf hab n t) 2)
    dsimp only [μ] at h_le
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le] at h_le
    linarith
  have hG_cauchy : CauchySeq G := by
    have h_norm_tend : Tendsto (fun n => ‖G n‖ ^ 2) atTop
        (nhds (⨆ n : ℕ, ‖G n‖ ^ 2)) :=
      tendsto_atTop_ciSup hG_mono ⟨(K : ℝ) ^ 2 * (b - a), by rintro _ ⟨n, rfl⟩; exact hG_bdd n⟩
    have h_norm_cauchy := h_norm_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at h_norm_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_norm_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    have h_le_pair : ∀ m n : ℕ, N ≤ m → N ≤ n → n ≤ m → dist (G m) (G n) < ε := by
      intro m n hm hn hnm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h_dist_sq : dist (G (n + d)) (G n) ^ 2 = |‖G (n + d)‖ ^ 2 - ‖G n‖ ^ 2| := by
        rw [dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr (hG_mono (Nat.le_add_right n d)))]
        linarith [hG_pyth n d]
      rw [← Real.dist_eq] at h_dist_sq
      have h_lt := hN (n + d) (le_trans hn (Nat.le_add_right n d)) n hn
      rw [← h_dist_sq] at h_lt
      have h_nonneg : 0 ≤ dist (G (n + d)) (G n) := dist_nonneg
      nlinarith
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with hnm | hmn
    · exact h_le_pair m n hm hn hnm
    · rw [dist_comm]
      exact h_le_pair n m hn hm hmn
  obtain ⟨G_lim, hG_tend⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  let g : ℝ → H := (G_lim : ℝ → H)
  have hg_memLp : MemLp g 2 μ := Lp.memLp G_lim
  have hg_int : Integrable g μ := hg_memLp.integrable one_le_two
  have hg_ii : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hg_int
  have h_L1_sq : ∀ n : ℕ,
      (∫ t in Ioc a b, ‖dyadicDeriv f a b n t - g t‖ ∂volume) ^ 2 ≤
        (b - a) * ‖G n - G_lim‖ ^ 2 := by
    intro n
    have h_ae : (fun t => ‖dyadicDeriv f a b n t - g t‖) =ᵐ[μ]
        fun t => ‖((G n - G_lim : ℝ →₂[μ] H) : ℝ → H) t‖ := by
      filter_upwards [MemLp.coeFn_toLp (dyadicDeriv_memLp hf hab n),
        Lp.coeFn_sub (G n) G_lim] with t ht1 ht2
      simp only [Pi.sub_apply] at ht2
      rw [ht2, ht1]
    have h_ae_sq : (fun t => ‖dyadicDeriv f a b n t - g t‖ ^ 2) =ᵐ[μ]
        fun t => inner ℝ (((G n - G_lim : ℝ →₂[μ] H) : ℝ → H) t)
          (((G n - G_lim : ℝ →₂[μ] H) : ℝ → H) t) := by
      filter_upwards [h_ae] with t ht
      rw [ht, real_inner_self_eq_norm_sq]
    have h_norm_sq : ‖G n - G_lim‖ ^ 2 = ∫ t in Ioc a b, ‖dyadicDeriv f a b n t - g t‖ ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae h_ae_sq]
    rw [h_norm_sq]
    let u : ℝ → ℝ := fun t => ‖dyadicDeriv f a b n t - g t‖
    have hu_int : Integrable u μ := by
      have h_gn : Integrable (dyadicDeriv f a b n) μ :=
        (dyadicDeriv_memLp hf hab n).integrable one_le_two
      exact (h_gn.sub hg_int).norm
    have hu_sq_int : Integrable (fun t => u t ^ 2) μ := by
      have h_diff_memLp : MemLp (fun t => dyadicDeriv f a b n t - g t) 2 μ :=
        (dyadicDeriv_memLp hf hab n).sub hg_memLp
      exact h_diff_memLp.norm.integrable_sq
    let c : ℝ := (∫ t, u t ∂μ) / (b - a)
    have h_quad : 0 ≤ ∫ t, (u t - c) ^ 2 ∂μ := integral_nonneg (fun t => sq_nonneg _)
    have h_exp : (fun t => (u t - c) ^ 2) = fun t => u t ^ 2 - 2 * c * u t + c ^ 2 := by
      ext t; ring
    rw [h_exp] at h_quad
    have h_int_lin : Integrable (fun t => 2 * c * u t) μ := hu_int.const_mul (2 * c)
    have h_int_c : Integrable (fun _ : ℝ => c ^ 2) μ := integrable_const _
    dsimp only [μ] at h_quad
    rw [integral_add (f := fun t => u t ^ 2 - 2 * c * u t) (g := fun _ => c ^ 2)
        (hu_sq_int.sub h_int_lin) h_int_c,
      integral_sub (f := fun t => u t ^ 2) (g := fun t => 2 * c * u t) hu_sq_int h_int_lin,
      integral_const_mul, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le] at h_quad
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have h_eq : 2 * c * ∫ t, u t ∂μ - c ^ 2 * (b - a) = (∫ t, u t ∂μ) ^ 2 / (b - a) := by
      dsimp only [c]
      field_simp [hba]
      ring
    have h_le : (∫ t, u t ∂μ) ^ 2 / (b - a) ≤ ∫ t, u t ^ 2 ∂μ := by linarith
    rw [div_le_iff₀ (sub_pos.mpr hab), mul_comm] at h_le
    exact h_le
  have h_dyadic_ftc : ∀ n k : ℕ, k ≤ 2 ^ n → f (pt a b n k) - f a = ∫ t in a..(pt a b n k), g t := by
    intro n k hk
    let x := pt a b n k
    have hx_ge : a ≤ x := by simpa [x, pt_zero] using pt_mono hab n (Nat.zero_le k)
    have hx_le : x ≤ b := by simpa [x, pt_pow] using pt_mono hab n hk
    have h_eq_eps : ∀ ε > 0, ‖(f x - f a) - ∫ t in a..x, g t‖ < ε := by
      intro ε hε
      rw [Metric.tendsto_atTop] at hG_tend
      obtain ⟨N, hN⟩ := hG_tend (ε / (Real.sqrt (b - a) + 1))
        (div_pos hε (by positivity))
      let m := max n N
      have h_dist : dist (G m) G_lim < ε / (Real.sqrt (b - a) + 1) := hN m (le_max_right n N)
      have h_K0 : k * 2 ^ (m - n) ≤ 2 ^ m := by
        have h1 : k * 2 ^ (m - n) ≤ 2 ^ n * 2 ^ (m - n) := Nat.mul_le_mul_right _ hk
        rwa [← pow_add, Nat.add_sub_of_le (le_max_left n N)] at h1
      have h_x_eq : pt a b m (k * 2 ^ (m - n)) = x := by
        have hm_eq : n + (m - n) = m := Nat.add_sub_of_le (le_max_left n N)
        simpa [hm_eq, x] using pt_refine a b n (m - n) k
      have h_approx : ∫ t in a..x, dyadicDeriv f a b m t = f x - f a := by
        rw [← h_x_eq]
        exact dyadicDeriv_setIntegral_prefix hf hab h_K0
      have h_int_gn : IntervalIntegrable (dyadicDeriv f a b m) volume a x := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx_ge]
        exact IntegrableOn.of_bound measure_Ioc_lt_top
          (dyadicDeriv_aestronglyMeasurable f a b m).restrict K
          (Eventually.of_forall (dyadicDeriv_norm_le hf hab m))
      have h_int_g : IntervalIntegrable g volume a x :=
        hg_ii.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hx_ge]; exact Icc_subset_Icc_right hx_le)
      rw [← h_approx, ← intervalIntegral.integral_sub h_int_gn h_int_g,
        intervalIntegral.integral_of_le hx_ge]
      have h_norm_int : ‖∫ t in Ioc a x, (dyadicDeriv f a b m t - g t)‖ ≤
          ∫ t in Ioc a b, ‖dyadicDeriv f a b m t - g t‖ ∂volume := by
        have h1 := norm_integral_le_integral_norm (fun t => dyadicDeriv f a b m t - g t)
          (μ := volume.restrict (Ioc a x))
        have h_nonneg_int : IntegrableOn (fun t => ‖dyadicDeriv f a b m t - g t‖) (Ioc a b) volume := by
          have h_gn : Integrable (dyadicDeriv f a b m) μ :=
            (dyadicDeriv_memLp hf hab m).integrable one_le_two
          exact (h_gn.sub hg_int).norm
        have h2 := setIntegral_mono_set h_nonneg_int (Eventually.of_forall fun _ => norm_nonneg _)
          (ae_of_all _ fun _ h => Ioc_subset_Ioc_right hx_le h)
        exact h1.trans h2
      have h_cs : ∫ t in Ioc a b, ‖dyadicDeriv f a b m t - g t‖ ∂volume ≤
          Real.sqrt (b - a) * ‖G m - G_lim‖ := by
        have h_sq := h_L1_sq m
        have h_nonneg : 0 ≤ Real.sqrt (b - a) * ‖G m - G_lim‖ := by positivity
        have h_sq' : (∫ t in Ioc a b, ‖dyadicDeriv f a b m t - g t‖ ∂volume) ^ 2 ≤
            (Real.sqrt (b - a) * ‖G m - G_lim‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hab).le]
          exact h_sq
        exact le_of_sq_le_sq h_sq' h_nonneg
      have h_lt : Real.sqrt (b - a) * ‖G m - G_lim‖ < ε := by
        rw [← dist_eq_norm]
        have h_sqrt_lt : Real.sqrt (b - a) * dist (G m) G_lim ≤
            Real.sqrt (b - a) * (ε / (Real.sqrt (b - a) + 1)) := by
          gcongr
        have h2 : Real.sqrt (b - a) * (ε / (Real.sqrt (b - a) + 1)) <
            (Real.sqrt (b - a) + 1) * (ε / (Real.sqrt (b - a) + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith [Real.sqrt_nonneg (b - a)]))
        rw [mul_div_cancel₀ _ (by linarith [Real.sqrt_nonneg (b - a)])] at h2
        linarith
      exact lt_of_le_of_lt (h_norm_int.trans h_cs) h_lt
    have h0 : ‖(f x - f a) - ∫ t in a..x, g t‖ = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact (h_eq_eps ε hε).le)
        (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have h_all_ftc : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, g t := by
    intro x hx
    let φ : ℝ → H := fun y => (f y - f a) - ∫ t in a..y, g t
    have hφ_cont : ContinuousOn φ (Icc a b) := by
      have hf_cont : ContinuousOn (fun y => f y - f a) (Icc a b) :=
        (hf.continuous.sub continuous_const).continuousOn
      have hg_prim : ContinuousOn (fun y => ∫ t in a..y, g t) (Icc a b) := by
        rw [← uIcc_of_le hab.le]
        exact intervalIntegral.continuousOn_primitive_interval' hg_ii left_mem_uIcc
      exact hf_cont.sub hg_prim
    have h_zero : ‖φ x‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousOn_iff.mp hφ_cont x hx ε hε
      let hstep := fun n : ℕ => (b - a) / (2 : ℝ) ^ n
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (sub_pos.mpr hab))
        (by norm_num : (1 / 2 : ℝ) < 1)
      rw [one_div, inv_pow] at hn
      have h_step_lt : (b - a) / (2 : ℝ) ^ n < δ := by
        rw [div_eq_mul_inv]
        calc (b - a) * ((2 : ℝ) ^ n)⁻¹ < (b - a) * (δ / (b - a)) :=
              mul_lt_mul_of_pos_left hn (sub_pos.mpr hab)
          _ = δ := mul_div_cancel₀ δ (sub_pos.mpr hab).ne'
      let k : ℕ := Nat.floor ((x - a) / ((b - a) / (2 : ℝ) ^ n))
      have hh : 0 < (b - a) / (2 : ℝ) ^ n := by positivity
      have hk_le : k ≤ 2 ^ n := by
        have h_le : (x - a) / ((b - a) / (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ n := by
          rw [div_le_iff₀ hh]
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          calc x - a ≤ b - a := by linarith [hx.2]
            _ = (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) := by field_simp [h2]
        exact Nat.floor_le_of_le (by exact_mod_cast h_le)
      have h_pt_mem : pt a b n k ∈ Icc a b :=
        ⟨by simpa [pt_zero] using pt_mono hab n (Nat.zero_le k),
         by simpa [pt_pow] using pt_mono hab n hk_le⟩
      have h_pt_dist : dist (pt a b n k) x < δ := by
        have hlo : (k : ℝ) ≤ (x - a) / ((b - a) / (2 : ℝ) ^ n) :=
          Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh.le)
        have hhi : (x - a) / ((b - a) / (2 : ℝ) ^ n) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hh] at hhi
        rw [le_div_iff₀ hh] at hlo
        rw [Real.dist_eq, abs_lt]
        dsimp only [pt]
        constructor <;> linarith
      have h_close := hδ_cont (pt a b n k) h_pt_mem h_pt_dist
      have h_dy0 : φ (pt a b n k) = 0 := sub_eq_zero.mpr (h_dyadic_ftc n k hk_le)
      rw [h_dy0, dist_zero_left] at h_close
      exact h_close.le
    exact sub_eq_zero.mp (norm_eq_zero.mp h_zero)
  refine ⟨g, hg_ii, h_all_ftc, ?_⟩
  have h_ldt := hg_ii.ae_hasDerivAt_integral
  rw [uIcc_of_le hab.le] at h_ldt
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h_ldt] with t ht_ldt ht_mem
  have h_deriv_int := ht_ldt (Ioo_subset_Icc_self ht_mem) a (left_mem_Icc.mpr hab.le)
  have h_ev : (fun x => ∫ s in a..x, g s) =ᶠ[nhds t] (fun x => f x - f a) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with x hx
    exact (h_all_ftc x (Ioo_subset_Icc_self hx)).symm
  have h_deriv_sub : HasDerivAt (fun x => f x - f a) (g t) t := h_deriv_int.congr_of_eventuallyEq h_ev.symm
  simpa using h_deriv_sub.add_const (f a)

end DyadicL2

/-- **Komura's Theorem (Almost-Everywhere Differentiability)**:
Every Lipschitz function `f : ℝ → H` into a real Hilbert space `H` is differentiable
almost everywhere on `ℝ`. -/
theorem komura_ae_differentiableAt {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ f t := by
  have h_loc : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))),
      DifferentiableAt ℝ f t := by
    intro n
    have hlt : -(n : ℝ) - 1 < (n : ℝ) + 1 := by linarith
    obtain ⟨g, _, _, hg⟩ := komura_interval_ftc hf hlt
    filter_upwards [hg] with t ht using ht.differentiableAt
  have h_mem : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) →
      DifferentiableAt ℝ f t := fun n =>
    (ae_restrict_iff' measurableSet_Ioo).mp (h_loc n)
  filter_upwards [ae_all_iff.mpr h_mem] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  have ht_mem : t ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    rw [abs_lt] at hn
    exact ⟨by linarith, by linarith⟩
  exact ht n ht_mem

/-- **Komura's Theorem (a.e. Derivative Norm Bound)**:
For any `K`-Lipschitz function `f : ℝ → H` into a real Hilbert space `H`,
`‖deriv f t‖ ≤ K` for almost every `t : ℝ`. -/
theorem komura_ae_norm_deriv_le {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f) :
    ∀ᵐ t : ℝ, ‖deriv f t‖ ≤ K := by
  filter_upwards [komura_ae_differentiableAt hf] with t ht
  exact norm_deriv_le_of_lipschitzWith hf ht

/-- **Komura's Theorem (Bochner Fundamental Theorem of Calculus)**:
For any `K`-Lipschitz function `f : ℝ → H` into a real Hilbert space `H` and any `a, b : ℝ`,
`deriv f` is interval integrable on `a..b` and `f b - f a = ∫ t in a..b, deriv f t`. -/
theorem komura_bochner_ftc {K : NNReal} {f : ℝ → H} (hf : LipschitzWith K f) (a b : ℝ) :
    IntervalIntegrable (deriv f) volume a b ∧ f b - f a = ∫ t in a..b, deriv f t := by
  wlog hab : a ≤ b
  · obtain ⟨h_int, h_eq⟩ := this hf b a (le_of_not_ge hab)
    refine ⟨h_int.symm, ?_⟩
    rw [intervalIntegral.integral_symm, ← h_eq]
    abel
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨g, hg_ii, hg_ftc, hg_deriv⟩ := komura_interval_ftc hf hlt
    have h_ae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioo a b)), deriv f t = g t := by
      filter_upwards [hg_deriv] with t ht using ht.deriv
    have h_ae_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc a b)), deriv f t = g t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have h_Ioo := (ae_restrict_iff' measurableSet_Ioo).mp h_ae_Ioo
      have h_ne : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [h_Ioo, h_ne] with t ht htb ⟨hat, htb_le⟩
      exact ht ⟨hat, lt_of_le_of_ne htb_le htb⟩
    have h_deriv_ii : IntervalIntegrable (deriv f) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le |>.mp hg_ii).congr_fun_ae
        (h_ae_Ioc.mono fun _ h => h.symm)
    refine ⟨h_deriv_ii, ?_⟩
    rw [hg_ftc b (right_mem_Icc.mpr hlt.le)]
    exact (intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hlt.le]
      exact (ae_restrict_iff' measurableSet_Ioc).mp h_ae_Ioc)).symm

end

end KomuraTheorem
