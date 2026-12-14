module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Spin-Statistics Theorem

Wightman / axiomatic QFT formulation of the spin-statistics theorem (Lüders-Zumino,
Streater-Wightman):

For a quantum field `φ` with adjoint `φ*` on a complex Hilbert space `H` with vacuum `Ω`:
1. Positivity of the inner product (`⟪φ(x) Ω, φ(x) Ω⟫_ℂ = ‖φ(x) Ω‖^2 ≥ 0`, vanishing iff
   `φ(x) Ω = 0`).
2. Lorentz / CPT reflection symmetry of the two-point function at spacelike separation:
   `W(x, y) = (-1)^(2s) * W'(y, x)`.
3. Wrong-statistics microcausality at spacelike separation:
   - for integer spin (`Even two_s`), the anticommutator vanishes: `{φ(x), φ*(y)} = 0`;
   - for half-integer spin (`Odd two_s`), the commutator vanishes: `[φ(x), φ*(y)] = 0`.

Combining (2) and (3) forces the two-point function to vanish at spacelike separation.
When `x` lies in the closure of spacelike-separated points (which holds everywhere in
4D Minkowski spacetime) and `y ↦ φ(y) Ω` is continuous, positivity forces `φ(x) Ω = 0`.
-/

@[expose] public section

namespace SpinStatistics

open scoped InnerProductSpace Topology

section Abstract

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Wrong-statistics microcausality condition at spacelike separation on the vacuum `Ω`:
for integer spin (`Even two_s`), the anticommutator `{φ(x), φ*(y)} Ω = 0`;
for half-integer spin (`Odd two_s`), the commutator `[φ(x), φ*(y)] Ω = 0`. -/
def WrongStatistics (φ φ_adj : X → H →ₗ[ℂ] H) (Ω : H) (two_s : ℕ)
    (Spacelike : X → X → Prop) : Prop :=
  ∀ x y : X, Spacelike x y →
    if Even two_s then φ x (φ_adj y Ω) + φ_adj y (φ x Ω) = 0
    else φ x (φ_adj y Ω) - φ_adj y (φ x Ω) = 0

/-- **Two-point vanishing under wrong statistics**:
if `φ` and `φ_adj` are formal adjoints (`⟪φ x u, v⟫_ℂ = ⟪u, φ_adj x v⟫_ℂ`), satisfy
Lorentz/CPT reflection symmetry `⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = (-1)^two_s * ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ`
at spacelike separation, and satisfy wrong-statistics microcausality, then both two-point
functions `⟪φ_adj x Ω, φ_adj y Ω⟫_ℂ` and `⟪φ y Ω, φ x Ω⟫_ℂ` vanish at spacelike separation. -/
theorem spin_statistics_two_point_vanish
    (φ φ_adj : X → H →ₗ[ℂ] H) (Ω : H) (two_s : ℕ)
    (Spacelike : X → X → Prop)
    (hadj : ∀ (x : X) (u v : H), ⟪φ x u, v⟫_ℂ = ⟪u, φ_adj x v⟫_ℂ)
    (hcpt : ∀ x y : X, Spacelike x y →
      ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = ((-1 : ℂ) ^ two_s) * ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ)
    (hmicro : WrongStatistics φ φ_adj Ω two_s Spacelike) :
    ∀ x y : X, Spacelike x y →
      ⟪φ_adj x Ω, φ_adj y Ω⟫_ℂ = 0 ∧ ⟪φ y Ω, φ x Ω⟫_ℂ = 0 := by
  intro x y hxy
  have h1 : ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = ⟪φ_adj x Ω, φ_adj y Ω⟫_ℂ :=
    calc ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ
        = (starRingEnd ℂ) ⟪φ x (φ_adj y Ω), Ω⟫_ℂ := (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) ⟪φ_adj y Ω, φ_adj x Ω⟫_ℂ := by rw [hadj x (φ_adj y Ω) Ω]
      _ = ⟪φ_adj x Ω, φ_adj y Ω⟫_ℂ := inner_conj_symm _ _
  have h2 : ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ = ⟪φ y Ω, φ x Ω⟫_ℂ := (hadj y Ω (φ x Ω)).symm
  have hcpt_xy := hcpt x y hxy
  have hmicro_xy := hmicro x y hxy
  by_cases heven : Even two_s
  · simp only [heven, ↓reduceIte] at hmicro_xy
    have hpow : (-1 : ℂ) ^ two_s = 1 := heven.neg_one_pow
    rw [hpow, one_mul] at hcpt_xy
    have hsum : ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ + ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ = 0 := by
      rw [← inner_add_right, hmicro_xy, inner_zero_right]
    have hzero1 : ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = 0 := by
      have h2w : (2 : ℂ) * ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = 0 := by
        linear_combination hsum + hcpt_xy
      exact (mul_eq_zero.mp h2w).resolve_left (by norm_num)
    have hzero2 : ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ = 0 := by
      linear_combination hsum - hzero1
    exact ⟨h1 ▸ hzero1, h2 ▸ hzero2⟩
  · simp only [heven, ↓reduceIte] at hmicro_xy
    have hodd : Odd two_s := Nat.not_even_iff_odd.mp heven
    have hpow : (-1 : ℂ) ^ two_s = -1 := hodd.neg_one_pow
    rw [hpow] at hcpt_xy
    have hdiff : ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ - ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ = 0 := by
      rw [← inner_sub_right, hmicro_xy, inner_zero_right]
    have hzero1 : ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = 0 := by
      have h2w : (2 : ℂ) * ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = 0 := by
        linear_combination hdiff + hcpt_xy
      exact (mul_eq_zero.mp h2w).resolve_left (by norm_num)
    have hzero2 : ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ = 0 := by
      linear_combination -hdiff + hzero1
    exact ⟨h1 ▸ hzero1, h2 ▸ hzero2⟩

/-- **Hermitian field specialization**:
when `φ` is symmetric (`φ_adj = φ`), the two-point function `W(x, y) := ⟪φ x Ω, φ y Ω⟫_ℂ`
satisfies `W(x, y) = (-1)^two_s * W(y, x)` at spacelike separation; wrong-statistics
microcausality forces `W(x, y) = 0` at spacelike separation. -/
theorem spin_statistics_hermitian_two_point_vanish
    (φ : X → H →ₗ[ℂ] H) (Ω : H) (two_s : ℕ)
    (Spacelike : X → X → Prop)
    (hsymm : ∀ (x : X) (u v : H), ⟪φ x u, v⟫_ℂ = ⟪u, φ x v⟫_ℂ)
    (hcpt : ∀ x y : X, Spacelike x y →
      ⟪φ x Ω, φ y Ω⟫_ℂ = ((-1 : ℂ) ^ two_s) * ⟪φ y Ω, φ x Ω⟫_ℂ)
    (hmicro : WrongStatistics φ φ Ω two_s Spacelike) :
    ∀ x y : X, Spacelike x y → ⟪φ x Ω, φ y Ω⟫_ℂ = 0 := by
  intro x y hxy
  have hcpt' : ∀ a b : X, Spacelike a b →
      ⟪Ω, φ a (φ b Ω)⟫_ℂ = ((-1 : ℂ) ^ two_s) * ⟪Ω, φ b (φ a Ω)⟫_ℂ := by
    intro a b hab
    rw [← hsymm a Ω (φ b Ω), ← hsymm b Ω (φ a Ω)]
    exact hcpt a b hab
  exact (spin_statistics_two_point_vanish φ φ Ω two_s Spacelike hsymm hcpt' hmicro x y hxy).1

/-- **Vacuum annihilation from positivity and spacelike closure**:
if `y ↦ φ y Ω` is continuous at `x`, `x` lies in `closure {y | Spacelike x y}`, and
`⟪φ y Ω, φ x Ω⟫_ℂ = 0` on `{y | Spacelike x y}`, then positivity of the Hilbert space
inner product forces `φ x Ω = 0`. -/
theorem vacuum_annihilation_of_closure [TopologicalSpace X]
    (φ : X → H →ₗ[ℂ] H) (Ω : H) (Spacelike : X → X → Prop) (x : X)
    (hcont : ContinuousAt (fun y => φ y Ω) x)
    (hclos : x ∈ closure {y : X | Spacelike x y})
    (hvanish : ∀ y : X, Spacelike x y → ⟪φ y Ω, φ x Ω⟫_ℂ = 0) :
    φ x Ω = 0 := by
  by_contra hne
  have hnorm_pos : 0 < ‖φ x Ω‖ := norm_pos_iff.mpr hne
  have hball_mem : (fun y : X => φ y Ω) ⁻¹' Metric.ball (φ x Ω) ‖φ x Ω‖ ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hnorm_pos)
  obtain ⟨y, hy_ball, hy_space⟩ := mem_closure_iff_nhds.mp hclos _ hball_mem
  have hy_norm : ‖φ y Ω - φ x Ω‖ < ‖φ x Ω‖ := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hy_ball
  have hvan_y : ⟪φ y Ω, φ x Ω⟫_ℂ = 0 := hvanish y hy_space
  have hself_norm : ‖⟪φ x Ω, φ x Ω⟫_ℂ‖ = ‖φ x Ω‖ * ‖φ x Ω‖ := by
    simp [inner_self_eq_norm_sq_to_K, sq]
  have hdiff_eq : ⟪φ x Ω - φ y Ω, φ x Ω⟫_ℂ = ⟪φ x Ω, φ x Ω⟫_ℂ := by
    rw [inner_sub_left, hvan_y, sub_zero]
  have hle : ‖⟪φ x Ω, φ x Ω⟫_ℂ‖ ≤ ‖φ x Ω - φ y Ω‖ * ‖φ x Ω‖ := by
    rw [← hdiff_eq]
    exact norm_inner_le_norm (φ x Ω - φ y Ω) (φ x Ω)
  have hlt : ‖φ x Ω - φ y Ω‖ * ‖φ x Ω‖ < ‖φ x Ω‖ * ‖φ x Ω‖ := by
    rw [norm_sub_rev]
    exact mul_lt_mul_of_pos_right hy_norm hnorm_pos
  linarith

/-- **Abstract Spin-Statistics Theorem**:
under positivity (`InnerProductSpace ℂ H`), formal adjointness, Lorentz/CPT reflection symmetry
at spacelike separation, wrong-statistics microcausality, continuity of `y ↦ φ y Ω`, and
every point lying in the closure of its spacelike-separated set, `φ` annihilates the vacuum
`φ x Ω = 0` for all `x`. -/
theorem spin_statistics_theorem [TopologicalSpace X]
    (φ φ_adj : X → H →ₗ[ℂ] H) (Ω : H) (two_s : ℕ)
    (Spacelike : X → X → Prop)
    (hadj : ∀ (x : X) (u v : H), ⟪φ x u, v⟫_ℂ = ⟪u, φ_adj x v⟫_ℂ)
    (hcpt : ∀ x y : X, Spacelike x y →
      ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = ((-1 : ℂ) ^ two_s) * ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ)
    (hmicro : WrongStatistics φ φ_adj Ω two_s Spacelike)
    (hcont : Continuous (fun y => φ y Ω))
    (hclos : ∀ x : X, x ∈ closure {y : X | Spacelike x y}) :
    ∀ x : X, φ x Ω = 0 := by
  intro x
  have hvan := spin_statistics_two_point_vanish φ φ_adj Ω two_s Spacelike hadj hcpt hmicro x
  exact vacuum_annihilation_of_closure φ Ω Spacelike x hcont.continuousAt (hclos x)
    fun y hxy => (hvan y hxy).2

end Abstract

section Minkowski

/-- Spacelike separation in 4D Minkowski spacetime `Fin 4 → ℝ` with signature `(+, -, -, -)`:
`(x 0 - y 0)^2 < (x 1 - y 1)^2 + (x 2 - y 2)^2 + (x 3 - y 3)^2`. -/
def MinkowskiSpacelike (x y : Fin 4 → ℝ) : Prop :=
  (x 0 - y 0) ^ 2 < (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2

/-- Every point `x` in 4D Minkowski spacetime lies in the closure of the set of points
spacelike-separated from `x`. -/
theorem minkowski_spacelike_closure (x : Fin 4 → ℝ) :
    x ∈ closure {y : Fin 4 → ℝ | MinkowskiSpacelike x y} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y : Fin 4 → ℝ := fun i => if i = 1 then x 1 + ε / 2 else x i
  have hy_space : MinkowskiSpacelike x y := by
    simp [MinkowskiSpacelike, y]
    positivity
  refine ⟨y, hy_space, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  dsimp [y]
  split_ifs with hi
  · subst hi
    rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  · simp [hε]

/-- **4D Minkowski Spin-Statistics Theorem**:
on 4D Minkowski spacetime `Fin 4 → ℝ`, any continuous Wightman field `φ` with adjoint `φ_adj`
satisfying Lorentz/CPT reflection symmetry and wrong-statistics microcausality at spacelike
separation must annihilate the vacuum: `φ x Ω = 0` for all `x : Fin 4 → ℝ`. -/
theorem minkowski_spin_statistics {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (φ φ_adj : (Fin 4 → ℝ) → H →ₗ[ℂ] H) (Ω : H) (two_s : ℕ)
    (hadj : ∀ (x : Fin 4 → ℝ) (u v : H), ⟪φ x u, v⟫_ℂ = ⟪u, φ_adj x v⟫_ℂ)
    (hcpt : ∀ x y : Fin 4 → ℝ, MinkowskiSpacelike x y →
      ⟪Ω, φ x (φ_adj y Ω)⟫_ℂ = ((-1 : ℂ) ^ two_s) * ⟪Ω, φ_adj y (φ x Ω)⟫_ℂ)
    (hmicro : WrongStatistics φ φ_adj Ω two_s MinkowskiSpacelike)
    (hcont : Continuous (fun y => φ y Ω)) :
    ∀ x : Fin 4 → ℝ, φ x Ω = 0 :=
  spin_statistics_theorem φ φ_adj Ω two_s MinkowskiSpacelike hadj hcpt hmicro hcont
    minkowski_spacelike_closure

end Minkowski

end SpinStatistics

end
