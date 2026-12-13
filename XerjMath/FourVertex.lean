module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace FourVertex

open MeasureTheory intervalIntegral

/-- Periodicity of `f` with period `L`. -/
def IsPeriodic (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, f (s + L) = f s

lemma integral_period_shift {f : ℝ → ℝ} {L a : ℝ} (hL : IsPeriodic L f)
    (hf : ∀ x y, IntervalIntegrable f volume x y) :
    ∫ s in a..(a + L), f s = ∫ s in (0 : ℝ)..L, f s := by
  have h1 : (∫ s in (0 : ℝ)..L, f s) = (∫ s in (0 : ℝ)..a, f s) + ∫ s in a..L, f s :=
    (intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a L)).symm
  have h2 : (∫ s in a..(a + L), f s) = (∫ s in a..L, f s) + ∫ s in L..(a + L), f s :=
    (intervalIntegral.integral_add_adjacent_intervals (hf a L) (hf L (a + L))).symm
  have h_shift : (∫ s in L..(a + L), f s) = ∫ s in (0 : ℝ)..a, f s := by
    have hcomp := intervalIntegral.integral_comp_add_right f L (a := 0) (b := a)
    simp only [zero_add] at hcomp
    have heq : (fun x => f (x + L)) = f := funext hL
    rw [heq] at hcomp
    exact hcomp.symm
  rw [h2, h_shift, add_comm, ← h1]

/-- **Herglotz integral identity**:
For an `L`-periodic plane curve `γ(s) = (x(s), y(s))` with tangent `(x'(s), y'(s))` and
signed curvature `κ(s)` satisfying the Frenet equations `x'' = -κ y'` and `y'' = κ x'`,
we have `∫ s in 0..L, κ'(s) * (a * x(s) + b * y(s) + c) = 0` for all `a, b, c ∈ ℝ`. -/
theorem herglotz_identity
    {L a b c : ℝ}
    {x x' x'' y y' y'' κ κ' : ℝ → ℝ}
    (hx_per : IsPeriodic L x) (hy_per : IsPeriodic L y)
    (hx'_per : IsPeriodic L x') (hy'_per : IsPeriodic L y')
    (hκ_per : IsPeriodic L κ)
    (hx_d : ∀ s, HasDerivAt x (x' s) s) (hy_d : ∀ s, HasDerivAt y (y' s) s)
    (hx'_d : ∀ s, HasDerivAt x' (x'' s) s) (hy'_d : ∀ s, HasDerivAt y' (y'' s) s)
    (hκ_d : ∀ s, HasDerivAt κ (κ' s) s)
    (hfrenet_x : ∀ s, x'' s = -(κ s * y' s))
    (hfrenet_y : ∀ s, y'' s = κ s * x' s)
    (h_int1 : IntervalIntegrable (fun s => κ' s * (a * x s + b * y s + c)) volume 0 L)
    (h_int2 : IntervalIntegrable (fun s => κ s * (a * x' s + b * y' s)) volume 0 L) :
    ∫ s in (0 : ℝ)..L, κ' s * (a * x s + b * y s + c) = 0 := by
  let φ : ℝ → ℝ := fun s => a * x s + b * y s + c
  let φ' : ℝ → ℝ := fun s => a * x' s + b * y' s
  have hφ_d : ∀ s, HasDerivAt φ (φ' s) s := fun s =>
    (((hx_d s).const_mul a).fun_add ((hy_d s).const_mul b)).fun_add (hasDerivAt_const s c)
      |>.congr_deriv (by simp [φ'])
  have hprod_d : ∀ s, HasDerivAt (fun r => κ r * φ r) (κ' s * φ s + κ s * φ' s) s := fun s =>
    (hκ_d s).mul (hφ_d s)
  have h_sum_int : IntervalIntegrable (fun s => κ' s * φ s + κ s * φ' s) volume 0 L :=
    h_int1.add h_int2
  have h_ibp := integral_eq_sub_of_hasDerivAt (fun s _ => hprod_d s) h_sum_int
  have h_per0 : κ L * φ L - κ 0 * φ 0 = 0 := by
    have hκL : κ L = κ 0 := by simpa using hκ_per 0
    have hxL : x L = x 0 := by simpa using hx_per 0
    have hyL : y L = y 0 := by simpa using hy_per 0
    simp only [φ, hκL, hxL, hyL, sub_self]
  rw [h_per0, intervalIntegral.integral_add h_int1 h_int2] at h_ibp
  have h_frenet_int : ∫ s in (0 : ℝ)..L, κ s * φ' s = 0 := by
    have heq : (fun s => κ s * φ' s) = fun s => a * y'' s - b * x'' s := by
      ext s
      simp only [φ', hfrenet_x s, hfrenet_y s]
      ring
    rw [heq]
    have hψ_d : ∀ s, HasDerivAt (fun r => a * y' r - b * x' r) (a * y'' s - b * x'' s) s := fun s =>
      ((hy'_d s).const_mul a).sub ((hx'_d s).const_mul b)
    have h_int_rhs : IntervalIntegrable (fun s => a * y'' s - b * x'' s) volume 0 L := by
      rw [← heq]
      exact h_int2
    have h_ftc := integral_eq_sub_of_hasDerivAt (fun s _ => hψ_d s) h_int_rhs
    have hx'L : x' L = x' 0 := by simpa using hx'_per 0
    have hy'L : y' L = y' 0 := by simpa using hy'_per 0
    rw [h_ftc, hx'L, hy'L, sub_self]
  rw [h_frenet_int, add_zero] at h_ibp
  exact h_ibp

/-- **No-two-vertices lemma**:
If `κ'` is non-negative on `[s₁, s₂]` and non-positive on `[s₂, s₁ + L]` (and not
identically zero), then the chord through `(x(s₁), y(s₁))` and `(x(s₂), y(s₂))` cannot
strictly separate the two open arcs `(s₁, s₂)` and `(s₂, s₁ + L)`. -/
theorem no_two_vertices
    {L s₁ s₂ : ℝ} (hs : s₁ < s₂) (hsL : s₂ < s₁ + L)
    {x x' x'' y y' y'' κ κ' : ℝ → ℝ}
    (hx_per : IsPeriodic L x) (hy_per : IsPeriodic L y)
    (hx'_per : IsPeriodic L x') (hy'_per : IsPeriodic L y')
    (hκ_per : IsPeriodic L κ) (hκ'_per : IsPeriodic L κ')
    (hx_d : ∀ s, HasDerivAt x (x' s) s) (hy_d : ∀ s, HasDerivAt y (y' s) s)
    (hx'_d : ∀ s, HasDerivAt x' (x'' s) s) (hy'_d : ∀ s, HasDerivAt y' (y'' s) s)
    (hκ_d : ∀ s, HasDerivAt κ (κ' s) s)
    (hκ'_cont : Continuous κ')
    (hfrenet_x : ∀ s, x'' s = -(κ s * y' s))
    (hfrenet_y : ∀ s, y'' s = κ s * x' s)
    (h_int_κ_x' : ∀ u v, IntervalIntegrable (fun s => κ s * x' s) volume u v)
    (h_int_κ_y' : ∀ u v, IntervalIntegrable (fun s => κ s * y' s) volume u v)
    (h_nonneg : ∀ s ∈ Set.Icc s₁ s₂, 0 ≤ κ' s)
    (h_nonpos : ∀ s ∈ Set.Icc s₂ (s₁ + L), κ' s ≤ 0)
    (h_nontriv : ∃ s₀ ∈ Set.Ioo s₁ s₂, κ' s₀ ≠ 0)
    (h_sep : ∀ s ∈ Set.Ioo s₁ s₂,
      0 < -(y s₂ - y s₁) * x s + (x s₂ - x s₁) * y s -
        (-(y s₂ - y s₁) * x s₁ + (x s₂ - x s₁) * y s₁))
    (h_sep2 : ∀ s ∈ Set.Ioo s₂ (s₁ + L),
      -(y s₂ - y s₁) * x s + (x s₂ - x s₁) * y s -
        (-(y s₂ - y s₁) * x s₁ + (x s₂ - x s₁) * y s₁) < 0) :
    False := by
  let a : ℝ := -(y s₂ - y s₁)
  let b : ℝ := x s₂ - x s₁
  let c : ℝ := -(a * x s₁ + b * y s₁)
  let φ : ℝ → ℝ := fun s => a * x s + b * y s + c
  let f : ℝ → ℝ := fun s => κ' s * φ s
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx_d s).continuousAt
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s => (hy_d s).continuousAt
  have hφ_cont : Continuous φ :=
    ((continuous_const.mul hx_cont).add (continuous_const.mul hy_cont)).add continuous_const
  have hf_cont : Continuous f := hκ'_cont.mul hφ_cont
  have hf_per : IsPeriodic L f := by
    intro s
    simp only [f, φ, hκ'_per s, hx_per s, hy_per s]
  have hf_int_all : ∀ u v, IntervalIntegrable f volume u v := fun u v =>
    hf_cont.intervalIntegrable u v
  have h_herg : ∫ s in (0 : ℝ)..L, f s = 0 := by
    refine herglotz_identity hx_per hy_per hx'_per hy'_per hκ_per hx_d hy_d hx'_d hy'_d hκ_d
      hfrenet_x hfrenet_y (hf_int_all 0 L) ?_
    have heq : (fun s => κ s * (a * x' s + b * y' s)) =
        fun s => a * (κ s * x' s) + b * (κ s * y' s) := by
      ext s; ring
    rw [heq]
    exact ((h_int_κ_x' 0 L).const_mul a).add ((h_int_κ_y' 0 L).const_mul b)
  have h_shift : ∫ s in s₁..(s₁ + L), f s = 0 := by
    rw [integral_period_shift hf_per hf_int_all, h_herg]
  have hf_nonneg : ∀ s ∈ Set.Icc s₁ (s₁ + L), 0 ≤ f s := by
    intro s hs_mem
    rcases le_or_gt s s₂ with hs_le | hs_gt
    · have hκ' : 0 ≤ κ' s := h_nonneg s ⟨hs_mem.1, hs_le⟩
      have hφ : 0 ≤ φ s := by
        rcases eq_or_lt_of_le hs_mem.1 with rfl | hs_gt1
        · simp [φ, c]
        · rcases eq_or_lt_of_le hs_le with rfl | hs_lt2
          · simp [φ, a, b, c]; ring_nf; rfl
          · exact (h_sep s ⟨hs_gt1, hs_lt2⟩).le
      exact mul_nonneg hκ' hφ
    · have hκ' : κ' s ≤ 0 := h_nonpos s ⟨hs_gt.le, hs_mem.2⟩
      have hφ : φ s ≤ 0 := by
        rcases eq_or_lt_of_le hs_mem.2 with hs_eq | hs_ltL
        · rw [hs_eq]
          simp [φ, hx_per s₁, hy_per s₁, c]
        · exact (h_sep2 s ⟨hs_gt, hs_ltL⟩).le
      exact mul_nonneg_of_nonpos_of_nonpos hκ' hφ
  have hf_ae_zero : f =ᵐ[volume.restrict (Set.Ioc s₁ (s₁ + L))] 0 := by
    have hle : s₁ ≤ s₁ + L := le_of_lt (hs.trans hsL)
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc s₁ (s₁ + L))] f := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun s hs_m => hf_nonneg s ⟨hs_m.1.le, hs_m.2⟩
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle hnn_ae
      (hf_int_all s₁ (s₁ + L))).mp h_shift
  rcases h_nontriv with ⟨s₀, hs₀_mem, hs₀_ne⟩
  have hφ0 : 0 < φ s₀ := h_sep s₀ hs₀_mem
  have hf0_ne : f s₀ ≠ 0 := mul_ne_zero hs₀_ne hφ0.ne'
  have h_open_ne : IsOpen {s | f s ≠ 0} := isOpen_ne.preimage hf_cont
  let U := {s | f s ≠ 0} ∩ Set.Ioo s₁ (s₁ + L)
  have hU_open : IsOpen U := h_open_ne.inter isOpen_Ioo
  have hs₀_U : s₀ ∈ U := ⟨hf0_ne, hs₀_mem.1, hs₀_mem.2.trans hsL⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨s₀, hs₀_U⟩
  have hU_zero : volume U = 0 := by
    have h_sub : U ⊆ Set.Ioc s₁ (s₁ + L) := fun s hs_u => ⟨hs_u.2.1, hs_u.2.2.le⟩
    have h_ae : ∀ᵐ s ∂volume, s ∈ U → f s = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hf_ae_zero
      filter_upwards [hf_ae_zero] with s hs_z hs_u
      exact hs_z (h_sub hs_u)
    exact measure_mono_null
      (show U ⊆ {s | s ∈ U → f s = 0}ᶜ from fun s hs_u h_imp => hs_u.1 (h_imp hs_u))
      (ae_iff.mp h_ae)
  exact hU_pos.ne' hU_zero

/-- **Four-vertex theorem**:
For a non-constant `C³` `L`-periodic plane curve `γ(s) = (x(s), y(s))` satisfying the Frenet
equations and the chord-separation property (e.g. any strictly convex simple closed curve),
any finite partition `t : Fin k → ℝ` of `[0, L)` into intervals where `κ'` alternates sign
(non-negative on even intervals, non-positive on odd intervals, and not identically zero on
the first interval) must have `k ≥ 4` (and `k` even). -/
theorem four_vertex_theorem
    {L : ℝ} {k : ℕ} (t : Fin k → ℝ)
    {x x' x'' y y' y'' κ κ' : ℝ → ℝ}
    (hx_per : IsPeriodic L x) (hy_per : IsPeriodic L y)
    (hx'_per : IsPeriodic L x') (hy'_per : IsPeriodic L y')
    (hκ_per : IsPeriodic L κ) (hκ'_per : IsPeriodic L κ')
    (hx_d : ∀ s, HasDerivAt x (x' s) s) (hy_d : ∀ s, HasDerivAt y (y' s) s)
    (hx'_d : ∀ s, HasDerivAt x' (x'' s) s) (hy'_d : ∀ s, HasDerivAt y' (y'' s) s)
    (hκ_d : ∀ s, HasDerivAt κ (κ' s) s)
    (hκ'_cont : Continuous κ')
    (hfrenet_x : ∀ s, x'' s = -(κ s * y' s))
    (hfrenet_y : ∀ s, y'' s = κ s * x' s)
    (h_int_κ_x' : ∀ u v, IntervalIntegrable (fun s => κ s * x' s) volume u v)
    (h_int_κ_y' : ∀ u v, IntervalIntegrable (fun s => κ s * y' s) volume u v)
    (hk_pos : 0 < k)
    (ht_mono : StrictMono t)
    (ht_lt : ∀ i : Fin k, t i < t ⟨0, hk_pos⟩ + L)
    (h_even : Even k)
    (h_nontriv : ∃ s₀ ∈ Set.Ioo (t ⟨0, hk_pos⟩) (t ⟨1 % k, Nat.mod_lt 1 hk_pos⟩), κ' s₀ ≠ 0)
    (h_alt_pos : ∀ hk2 : k = 2, ∀ s ∈ Set.Icc (t ⟨0, hk_pos⟩) (t ⟨1, hk2 ▸ Nat.one_lt_two⟩), 0 ≤ κ' s)
    (h_alt_neg : ∀ hk2 : k = 2, ∀ s ∈ Set.Icc (t ⟨1, hk2 ▸ Nat.one_lt_two⟩) (t ⟨0, hk_pos⟩ + L), κ' s ≤ 0)
    (h_sep : ∀ i j : Fin k, t i < t j →
      (∀ s ∈ Set.Ioo (t i) (t j),
        0 < -(y (t j) - y (t i)) * x s + (x (t j) - x (t i)) * y s -
          (-(y (t j) - y (t i)) * x (t i) + (x (t j) - x (t i)) * y (t i))) ∧
      (∀ s ∈ Set.Ioo (t j) (t i + L),
        -(y (t j) - y (t i)) * x s + (x (t j) - x (t i)) * y s -
          (-(y (t j) - y (t i)) * x (t i) + (x (t j) - x (t i)) * y (t i)) < 0)) :
    4 ≤ k := by
  by_contra hk_lt
  have hk_ne_0 : k ≠ 0 := hk_pos.ne'
  have hk_eq_2 : k = 2 := by
    rcases h_even with ⟨m, hm⟩
    omega
  subst hk_eq_2
  have hs : t ⟨0, by omega⟩ < t ⟨1, by omega⟩ := ht_mono (Fin.mk_lt_mk.mpr (by decide))
  have hsL : t ⟨1, by omega⟩ < t ⟨0, by omega⟩ + L := ht_lt ⟨1, by omega⟩
  have hsep_01 := h_sep ⟨0, by omega⟩ ⟨1, by omega⟩ hs
  exact no_two_vertices hs hsL hx_per hy_per hx'_per hy'_per hκ_per hκ'_per
    hx_d hy_d hx'_d hy'_d hκ_d hκ'_cont hfrenet_x hfrenet_y
    h_int_κ_x' h_int_κ_y' (h_alt_pos rfl) (h_alt_neg rfl)
    h_nontriv hsep_01.1 hsep_01.2

end FourVertex
