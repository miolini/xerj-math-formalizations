module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace LumerPhillips

open Filter Topology

/-- Dissipativity of a linear operator `A : D →ₗ[𝕜] H` on a Hilbert space (`𝕜 = ℝ` or `ℂ`):
`Re ⟪A x, x⟫ ≤ 0` for all `x ∈ D`. -/
def IsDissipativeHilbert {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {D : Submodule 𝕜 H} (A : D →ₗ[𝕜] H) : Prop :=
  ∀ x : D, RCLike.re (inner 𝕜 (A x) (x : H)) ≤ 0

/-- Norm-dissipativity of a linear operator `A : D →ₗ[𝕜] E` on a normed space:
`λ ‖x‖ ≤ ‖λ x - A x‖` for all `λ > 0` and `x ∈ D`. -/
def IsDissipativeNorm {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ x : D, lam * ‖(x : E)‖ ≤ ‖(lam : 𝕜) • (x : E) - A x‖

/-- Normalized duality set `J(x) = {φ ∈ E* | φ x = ‖x‖^2 ∧ ‖φ‖ = ‖x‖}` in a real Banach space. -/
def dualitySet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Set (StrongDual ℝ E) :=
  {φ | φ x = ‖x‖ ^ 2 ∧ ‖φ‖ = ‖x‖}

/-- Dissipativity in a general real Banach space via the duality set: for each `x ∈ D`,
there exists `φ ∈ J(x)` with `φ (A x) ≤ 0`. -/
def IsDissipativeBanach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} (A : D →ₗ[ℝ] E) : Prop :=
  ∀ x : D, ∃ φ ∈ dualitySet (x : E), φ (A x) ≤ 0

/-- Banach-space duality dissipativity implies norm-dissipativity `λ ‖x‖ ≤ ‖λ x - A x‖`. -/
theorem isDissipativeBanach_implies_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (hA : IsDissipativeBanach A) :
    IsDissipativeNorm A := by
  intro lam hlam x
  obtain ⟨φ, ⟨hφ_eval, hφ_norm⟩, hφ_neg⟩ := hA x
  by_cases hx : ‖(x : E)‖ = 0
  · simp [hx]
  have hx_pos : 0 < ‖(x : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have h_le : lam * ‖(x : E)‖ ^ 2 ≤ ‖(x : E)‖ * ‖(lam : ℝ) • (x : E) - A x‖ := by
    calc lam * ‖(x : E)‖ ^ 2
        = lam * φ (x : E) := by rw [hφ_eval]
      _ = φ (lam • (x : E)) := by rw [map_smul, smul_eq_mul]
      _ ≤ φ (lam • (x : E)) - φ (A x) := by linarith
      _ = φ (lam • (x : E) - A x) := (map_sub φ _ _).symm
      _ ≤ ‖φ (lam • (x : E) - A x)‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖lam • (x : E) - A x‖ := φ.le_opNorm _
      _ = ‖(x : E)‖ * ‖(lam : ℝ) • (x : E) - A x‖ := by rw [hφ_norm]
  have h_mul : ‖(x : E)‖ * (lam * ‖(x : E)‖) ≤ ‖(x : E)‖ * ‖(lam : ℝ) • (x : E) - A x‖ := by
    linarith [h_le]
  exact le_of_mul_le_mul_left h_mul hx_pos

/-- Equivalence between inner-product dissipativity and norm-dissipativity on a Hilbert space. -/
theorem isDissipativeHilbert_iff_norm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {D : Submodule 𝕜 H} (A : D →ₗ[𝕜] H) :
    IsDissipativeHilbert A ↔ IsDissipativeNorm A := by
  constructor
  · intro hA lam hlam x
    have h_sq : (lam * ‖(x : H)‖) ^ 2 ≤ ‖(lam : 𝕜) • (x : H) - A x‖ ^ 2 := by
      rw [mul_pow, norm_sub_sq (𝕜 := 𝕜), norm_smul, RCLike.norm_ofReal, abs_of_pos hlam,
        inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      have h_re : RCLike.re (inner 𝕜 (x : H) (A x)) = RCLike.re (inner 𝕜 (A x) (x : H)) := by
        rw [← inner_conj_symm (𝕜 := 𝕜) (A x) (x : H), RCLike.conj_re]
      rw [h_re]
      have h_d := hA x
      nlinarith [sq_nonneg (‖A x‖)]
    have h_sqrt := Real.sqrt_le_sqrt h_sq
    rwa [Real.sqrt_sq (mul_nonneg hlam.le (norm_nonneg _)),
      Real.sqrt_sq (norm_nonneg _)] at h_sqrt
  · intro h_norm x
    have h_quad : ∀ t : ℝ, 0 < t →
        2 * RCLike.re (inner 𝕜 (A x) (x : H)) ≤ t * ‖A x‖ ^ 2 := by
      intro t ht
      have h1 := h_norm (1 / t) (one_div_pos.mpr ht) x
      have h_mul : ‖(x : H)‖ ≤ ‖(x : H) - (t : 𝕜) • A x‖ := by
        have h_t := mul_le_mul_of_nonneg_left h1 ht.le
        have h_lhs : t * ((1 / t) * ‖(x : H)‖) = ‖(x : H)‖ := by
          field_simp
        have h_rhs : t * ‖((1 / t : ℝ) : 𝕜) • (x : H) - A x‖ = ‖(x : H) - (t : 𝕜) • A x‖ := by
          have h_n : ‖(t : 𝕜)‖ = t := by rw [RCLike.norm_ofReal, abs_of_pos ht]
          conv_lhs => enter [1]; rw [← h_n]
          rw [← norm_smul, smul_sub, smul_smul, ← RCLike.ofReal_mul,
            mul_one_div_cancel ht.ne', RCLike.ofReal_one, one_smul]
        rwa [h_lhs, h_rhs] at h_t
      have h_sq : ‖(x : H)‖ ^ 2 ≤ ‖(x : H) - (t : 𝕜) • A x‖ ^ 2 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) h_mul 2
      rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, norm_smul,
        RCLike.norm_ofReal, abs_of_pos ht] at h_sq
      have h_re : RCLike.re (inner 𝕜 (x : H) (A x)) = RCLike.re (inner 𝕜 (A x) (x : H)) := by
        rw [← inner_conj_symm (𝕜 := 𝕜) (A x) (x : H), RCLike.conj_re]
      rw [h_re] at h_sq
      nlinarith
    by_contra h_pos
    push Not at h_pos
    by_cases hA0 : ‖A x‖ = 0
    · have h1 := h_quad 1 zero_lt_one
      rw [hA0] at h1
      linarith
    · have hA_pos : 0 < ‖A x‖ ^ 2 := sq_pos_of_ne_zero hA0
      have h_t := h_quad (RCLike.re (inner 𝕜 (A x) (x : H)) / ‖A x‖ ^ 2) (div_pos h_pos hA_pos)
      rw [div_mul_cancel₀ _ hA_pos.ne'] at h_t
      linarith

private lemma neumann_right_inv {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    ∃ S : E →L[𝕜] E, (1 - T) * S = 1 := by
  have h_sum : Summable (fun n : ℕ => T ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg T) hT) fun n => ?_
    rcases n with _ | n
    · by_cases hE : Nontrivial E
      · simp
      · rw [not_nontrivial_iff_subsingleton] at hE
        simp [Subsingleton.elim T 0]
    · exact norm_pow_le' T (Nat.succ_pos n)
  refine ⟨∑' n : ℕ, T ^ n, ?_⟩
  have h_mul : T * (∑' n : ℕ, T ^ n) = ∑' n : ℕ, T ^ (n + 1) := by
    have h_has := h_sum.hasSum.mul_left T
    simpa [pow_succ'] using h_has.tsum_eq.symm
  have h_shift : (∑' n : ℕ, T ^ n) = 1 + ∑' n : ℕ, T ^ (n + 1) := by
    rw [h_sum.tsum_eq_zero_add, pow_zero]
  rw [sub_mul, one_mul, h_mul, h_shift, add_sub_cancel_right]

private lemma resolvent_local_extension {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {D : Submodule 𝕜 E} {A : D →ₗ[𝕜] E}
    (h_norm : IsDissipativeNorm A) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_surj : ∀ y : E, ∃ x : D, (lam₀ : 𝕜) • (x : E) - A x = y)
    {μ : ℝ} (hμ : |μ - lam₀| < lam₀) :
    ∀ y : E, ∃ x : D, (μ : 𝕜) • (x : E) - A x = y := by
  let L₀ : D →ₗ[𝕜] E := (lam₀ : 𝕜) • D.subtype - A
  have hL₀_inj : Function.Injective L₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := h_norm lam₀ hlam₀ x
    have h2 : (lam₀ : 𝕜) • (x : E) - A x = 0 := hx
    rw [h2, norm_zero] at h1
    have hx0 : ‖(x : E)‖ = 0 := by
      have : ‖(x : E)‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 hlam₀
      exact le_antisymm this (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp hx0)
  have hL₀_surj : Function.Surjective L₀ := h_surj
  let e₀ : D ≃ₗ[𝕜] E := LinearEquiv.ofBijective L₀ ⟨hL₀_inj, hL₀_surj⟩
  let R₀_lin : E →ₗ[𝕜] E := D.subtype.comp e₀.symm.toLinearMap
  have hR₀_bdd : ∀ y : E, ‖R₀_lin y‖ ≤ (1 / lam₀) * ‖y‖ := by
    intro y
    set x := e₀.symm y
    have hx_eq : (lam₀ : 𝕜) • (x : E) - A x = y := e₀.apply_symm_apply y
    have h1 := h_norm lam₀ hlam₀ x
    rw [hx_eq] at h1
    change ‖(x : E)‖ ≤ (1 / lam₀) * ‖y‖
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam₀]
    exact h1
  let R₀ : E →L[𝕜] E := R₀_lin.mkContinuous (1 / lam₀) hR₀_bdd
  have hR₀_norm : ‖R₀‖ ≤ 1 / lam₀ := LinearMap.mkContinuous_norm_le _ (by positivity) hR₀_bdd
  let T : E →L[𝕜] E := ((lam₀ - μ : ℝ) : 𝕜) • R₀
  have hT_norm : ‖T‖ < 1 := by
    calc ‖T‖ = ‖((lam₀ - μ : ℝ) : 𝕜)‖ * ‖R₀‖ := norm_smul _ _
      _ = |lam₀ - μ| * ‖R₀‖ := by rw [RCLike.norm_ofReal]
      _ ≤ |lam₀ - μ| * (1 / lam₀) := mul_le_mul_of_nonneg_left hR₀_norm (abs_nonneg _)
      _ = |μ - lam₀| / lam₀ := by rw [abs_sub_comm, mul_one_div]
      _ < lam₀ / lam₀ := div_lt_div_of_pos_right hμ hlam₀
      _ = 1 := div_self hlam₀.ne'
  obtain ⟨S, hS⟩ := neumann_right_inv hT_norm
  intro y
  let z : E := S y
  refine ⟨e₀.symm z, ?_⟩
  have hz : (lam₀ : 𝕜) • ((e₀.symm z : D) : E) - A (e₀.symm z) = z := e₀.apply_symm_apply z
  have hR₀z : R₀ z = ((e₀.symm z : D) : E) := rfl
  have hTS : ((1 - T) * S) y = y := by rw [hS]; rfl
  have hTz : z - T z = y := by
    simpa [z] using hTS
  calc (μ : 𝕜) • ((e₀.symm z : D) : E) - A (e₀.symm z)
      = ((lam₀ : 𝕜) • ((e₀.symm z : D) : E) - A (e₀.symm z)) -
          ((lam₀ - μ : ℝ) : 𝕜) • R₀ z := by
        rw [hR₀z]; simp only [RCLike.ofReal_sub, sub_smul]; abel
    _ = z - T z := by rw [hz]; rfl
    _ = y := hTz

/-- **Resolvent-extension lemma**: if a norm-dissipative operator `A` on a Banach space `E`
satisfies `range (λ₀ I - A) = E` for one `λ₀ > 0`, then `range (λ I - A) = E` for ALL `λ > 0`. -/
theorem resolvent_extension {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {D : Submodule 𝕜 E} {A : D →ₗ[𝕜] E}
    (h_norm : IsDissipativeNorm A) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_surj : ∀ y : E, ∃ x : D, (lam₀ : 𝕜) • (x : E) - A x = y) :
    ∀ lam : ℝ, 0 < lam → ∀ y : E, ∃ x : D, (lam : 𝕜) • (x : E) - A x = y := by
  have h_up : ∀ n : ℕ, ∀ y : E,
      ∃ x : D, ((lam₀ * (3 / 2 : ℝ) ^ n : ℝ) : 𝕜) • (x : E) - A x = y := by
    intro n
    induction n with
    | zero => simpa using h_surj
    | succ n ih =>
      have h_pos : 0 < lam₀ * (3 / 2 : ℝ) ^ n := by positivity
      refine resolvent_local_extension h_norm h_pos ih ?_
      rw [pow_succ, ← mul_assoc]
      have : lam₀ * (3 / 2) ^ n * (3 / 2) - lam₀ * (3 / 2) ^ n =
          (1 / 2) * (lam₀ * (3 / 2) ^ n) := by ring
      rw [this, abs_of_pos (by positivity)]
      linarith
  have h_down : ∀ n : ℕ, ∀ y : E,
      ∃ x : D, ((lam₀ * (1 / 2 : ℝ) ^ n : ℝ) : 𝕜) • (x : E) - A x = y := by
    intro n
    induction n with
    | zero => simpa using h_surj
    | succ n ih =>
      have h_pos : 0 < lam₀ * (1 / 2 : ℝ) ^ n := by positivity
      refine resolvent_local_extension h_norm h_pos ih ?_
      rw [pow_succ, ← mul_assoc]
      have : lam₀ * (1 / 2) ^ n * (1 / 2) - lam₀ * (1 / 2) ^ n =
          -(1 / 2) * (lam₀ * (1 / 2) ^ n) := by ring
      rw [this, abs_of_neg (by linarith)]
      linarith
  intro lam hlam
  by_cases h_ge : lam₀ ≤ lam
  · have h_tend : Tendsto (fun n : ℕ => lam₀ * (3 / 2 : ℝ) ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hlam₀
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp h_tend) (lam + 1) |>.exists
    have h_exists : ∃ n : ℕ, lam < lam₀ * (3 / 2 : ℝ) ^ n := ⟨N, by linarith⟩
    let n := Nat.find h_exists
    have hn_gt : lam < lam₀ * (3 / 2 : ℝ) ^ n := Nat.find_spec h_exists
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, pow_zero, mul_one] at hn_gt
      linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rw [hm] at hn_gt
      change lam < lam₀ * (3 / 2 : ℝ) ^ (m + 1) at hn_gt
      have hm_le : lam₀ * (3 / 2 : ℝ) ^ m ≤ lam :=
        not_lt.mp (Nat.find_min h_exists (show m < n from hm ▸ Nat.lt_succ_self m))
      have hm_pos : 0 < lam₀ * (3 / 2 : ℝ) ^ m := by positivity
      refine resolvent_local_extension h_norm hm_pos (h_up m) ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hm_le)]
      have hn_eq : lam₀ * (3 / 2 : ℝ) ^ (m + 1) = (3 / 2 : ℝ) * (lam₀ * (3 / 2 : ℝ) ^ m) := by
        rw [pow_succ]; ring
      linarith
  · push Not at h_ge
    have h_tend : Tendsto (fun n : ℕ => lam₀ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul lam₀
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_tend (Iio_mem_nhds hlam))
    have h_exists : ∃ n : ℕ, lam₀ * (1 / 2 : ℝ) ^ n < lam := ⟨N, hN N le_rfl⟩
    let n := Nat.find h_exists
    have hn_lt : lam₀ * (1 / 2 : ℝ) ^ n < lam := Nat.find_spec h_exists
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, pow_zero, mul_one] at hn_lt
      linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rw [hm] at hn_lt
      change lam₀ * (1 / 2 : ℝ) ^ (m + 1) < lam at hn_lt
      have hm_ge : lam ≤ lam₀ * (1 / 2 : ℝ) ^ m :=
        not_lt.mp (Nat.find_min h_exists (show m < n from hm ▸ Nat.lt_succ_self m))
      have hm_pos : 0 < lam₀ * (1 / 2 : ℝ) ^ m := by positivity
      refine resolvent_local_extension h_norm hm_pos (h_down m) ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hm_ge)]
      linarith

/-- The Hille-Yosida contraction-semigroup resolvent condition for a linear operator `A`
on a Hilbert space `H`: for every `λ > 0`, `λ I - A` is bijective onto `H` with
`λ ‖x‖ ≤ ‖(λ I - A) x‖` (equivalently `‖(λ I - A)⁻¹‖ ≤ 1/λ`). -/
def HilleYosidaResolvent {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {D : Submodule 𝕜 H} (A : D →ₗ[𝕜] H) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    (∀ y : H, ∃! x : D, (lam : 𝕜) • (x : H) - A x = y) ∧
    (∀ x : D, lam * ‖(x : H)‖ ≤ ‖(lam : 𝕜) • (x : H) - A x‖)

/-- **Lumer-Phillips theorem**: a linear operator `A : D →ₗ[𝕜] H` on a Hilbert space `H`
satisfies the Hille-Yosida contraction-semigroup resolvent condition if and only if
`A` is dissipative (`Re ⟪A x, x⟫ ≤ 0`) and `range (I - A) = H`. -/
theorem lumer_phillips {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {D : Submodule 𝕜 H} (A : D →ₗ[𝕜] H) :
    HilleYosidaResolvent A ↔
      IsDissipativeHilbert A ∧ (∀ y : H, ∃ x : D, (x : H) - A x = y) := by
  constructor
  · intro h_hy
    refine ⟨(isDissipativeHilbert_iff_norm A).mpr (fun lam hlam => (h_hy lam hlam).2), ?_⟩
    intro y
    obtain ⟨x, hx, _⟩ := (h_hy 1 zero_lt_one).1 y
    exact ⟨x, by simpa using hx⟩
  · rintro ⟨h_diss, h_range⟩
    have h_norm : IsDissipativeNorm A := (isDissipativeHilbert_iff_norm A).mp h_diss
    have h_surj1 : ∀ y : H, ∃ x : D, ((1 : ℝ) : 𝕜) • (x : H) - A x = y := by
      simpa using h_range
    have h_surj_all := resolvent_extension h_norm zero_lt_one h_surj1
    intro lam hlam
    refine ⟨fun y => ?_, h_norm lam hlam⟩
    obtain ⟨x, hx⟩ := h_surj_all lam hlam y
    refine ⟨x, hx, fun x' hx' => ?_⟩
    have hx'' : (lam : 𝕜) • (x' : H) - A x' = y := hx'
    have h_diff : (lam : 𝕜) • ((x' - x : D) : H) - A (x' - x) = 0 := by
      calc (lam : 𝕜) • ((x' - x : D) : H) - A (x' - x)
          = ((lam : 𝕜) • (x' : H) - A x') - ((lam : 𝕜) • (x : H) - A x) := by
            simp only [Submodule.coe_sub, map_sub, smul_sub]; abel
        _ = y - y := by rw [hx'', hx]
        _ = 0 := sub_self y
    have h1 := h_norm lam hlam (x' - x)
    rw [h_diff, norm_zero] at h1
    have hx0 : ‖((x' - x : D) : H)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hlam) (norm_nonneg _)
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hx0))

end LumerPhillips
