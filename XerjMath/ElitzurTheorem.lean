module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ElitzurTheorem

open scoped BigOperators

/-- Local gauge transformation at a single lattice site `v : V` acting on link
configurations `U : E → G` by `(localGauge src tgt v g U) e = l * U e * r⁻¹`,
where `l = g` if `src e = v` (else `1`) and `r = g` if `tgt e = v` (else `1`). -/
def localGauge {V E G : Type*} [DecidableEq V] [Group G]
    (src tgt : E → V) (v : V) (g : G) (U : E → G) : E → G :=
  fun e => (if src e = v then g else 1) * U e * (if tgt e = v then g⁻¹ else 1)

theorem localGauge_one {V E G : Type*} [DecidableEq V] [Group G]
    (src tgt : E → V) (v : V) (U : E → G) :
    localGauge src tgt v 1 U = U := by
  ext e
  simp [localGauge]

theorem localGauge_mul {V E G : Type*} [DecidableEq V] [Group G]
    (src tgt : E → V) (v : V) (g₁ g₂ : G) (U : E → G) :
    localGauge src tgt v g₁ (localGauge src tgt v g₂ U) = localGauge src tgt v (g₁ * g₂) U := by
  ext e
  simp only [localGauge]
  split_ifs with hs ht <;> simp [mul_assoc]

/-- Local gauge transformation at `v` is a bijection on configurations `E → G`. -/
def localGaugeEquiv {V E G : Type*} [DecidableEq V] [Group G]
    (src tgt : E → V) (v : V) (g : G) : (E → G) ≃ (E → G) where
  toFun := localGauge src tgt v g
  invFun := localGauge src tgt v g⁻¹
  left_inv U := by rw [localGauge_mul, inv_mul_cancel, localGauge_one]
  right_inv U := by rw [localGauge_mul, mul_inv_cancel, localGauge_one]

/-- Links not incident to `v` are unchanged by `localGauge src tgt v g`. -/
theorem localGauge_eq_of_not_incident {V E G : Type*} [DecidableEq V] [Group G]
    (src tgt : E → V) (v : V) (g : G) (U : E → G) {e : E}
    (hs : src e ≠ v) (ht : tgt e ≠ v) :
    localGauge src tgt v g U e = U e := by
  simp [localGauge, hs, ht]

/-- Lattice gauge partition function `Z = ∑ U, exp(-S U)`. -/
noncomputable def partitionFn {C : Type*} [Fintype C] (S : C → ℝ) : ℝ :=
  ∑ U : C, Real.exp (-S U)

/-- Lattice gauge ensemble expectation `⟨O⟩ = Z⁻¹ ∑ U, O U * exp(-S U)`. -/
noncomputable def expectation {C : Type*} [Fintype C] (S : C → ℝ) (O : C → ℂ) : ℂ :=
  ((partitionFn S : ℝ)⁻¹ : ℂ) * ∑ U : C, O U * (Real.exp (-S U) : ℂ)

private lemma partitionFn_pos {C : Type*} [Fintype C] [Nonempty C] (S : C → ℝ) :
    0 < partitionFn S :=
  Finset.sum_pos (fun _U _ => Real.exp_pos _) Finset.univ_nonempty

/-- **Elitzur's theorem (zero external field)**:
In a finite lattice gauge theory with gauge-invariant action `S` (`S ∘ act g = S`),
any observable `O` with vanishing local gauge average `∑ g : G, O (act g U) = 0`
has identically zero expectation value: `⟨O⟩ = 0`.
Spontaneous breaking of local gauge symmetry is impossible. -/
theorem elitzur_zero_field {C G : Type*} [Fintype C] [Fintype G] [Nonempty G]
    (act : G → (C ≃ C)) (S : C → ℝ) (O : C → ℂ)
    (hS : ∀ g U, S (act g U) = S U)
    (hO : ∀ U, ∑ g : G, O (act g U) = 0) :
    expectation S O = 0 := by
  have hsum_zero : ∑ U : C, O U * (Real.exp (-S U) : ℂ) = 0 := by
    have havg : (Fintype.card G : ℂ) * ∑ U : C, O U * (Real.exp (-S U) : ℂ) = 0 := by
      have hconst : ∀ g : G,
          (∑ U : C, O U * (Real.exp (-S U) : ℂ)) =
            ∑ U : C, O (act g U) * (Real.exp (-S U) : ℂ) := by
        intro g
        rw [← Fintype.sum_equiv (act g) (fun U => O (act g U) * (Real.exp (-S (act g U)) : ℂ))
          (fun U => O U * (Real.exp (-S U) : ℂ)) (fun _ => rfl)]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [hS g U]
      calc (Fintype.card G : ℂ) * ∑ U : C, O U * (Real.exp (-S U) : ℂ)
          = ∑ _g : G, ∑ U : C, O U * (Real.exp (-S U) : ℂ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ g : G, ∑ U : C, O (act g U) * (Real.exp (-S U) : ℂ) :=
              Finset.sum_congr rfl fun g _ => hconst g
        _ = ∑ U : C, (∑ g : G, O (act g U)) * (Real.exp (-S U) : ℂ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [Finset.sum_mul]
        _ = 0 := by
              simp [hO]
    have hG_ne : (Fintype.card G : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := G)
    exact (mul_eq_zero.mp havg).resolve_left hG_ne
  rw [expectation, hsum_zero, mul_zero]

/-- **Elitzur's theorem (external symmetry-breaking field bound, volume-independent)**:
Even in the presence of a uniform symmetry-breaking field `h` perturbing the action to
`S_h(U) = S(U) - h ∑_e φ(U_e)` with `|φ(g)| ≤ M`, any bounded local gauge-non-singlet
observable `O` at site `v` (`‖O U‖ ≤ B`, `∑_g O(localGauge v g U) = 0`) satisfies
`‖⟨O⟩_h‖ ≤ B * (exp (2 * M * deg(v) * |h|) - 1)`,
independent of the total lattice volume `|V|` and `|E|`.
In particular, `⟨O⟩_h → 0` as `h → 0` uniformly in the lattice size. -/
theorem elitzur_external_field_bound {V E G : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Group G] [Fintype G] [Nonempty G]
    (src tgt : E → V) (v : V)
    (S : (E → G) → ℝ) (φ : G → ℝ) (O : (E → G) → ℂ)
    {M B : ℝ} (hM : ∀ g : G, |φ g| ≤ M) (hB : ∀ U : E → G, ‖O U‖ ≤ B)
    (hS : ∀ g U, S (localGauge src tgt v g U) = S U)
    (hO : ∀ U, ∑ g : G, O (localGauge src tgt v g U) = 0)
    (h : ℝ) :
    let incident := Finset.univ.filter (fun e : E => src e = v ∨ tgt e = v)
    let S_h : (E → G) → ℝ := fun U => S U - h * ∑ e : E, φ (U e)
    ‖expectation S_h O‖ ≤ B * (Real.exp (2 * M * (incident.card : ℝ) * |h|) - 1) := by
  intro incident S_h
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB (fun _ => 1))
  set Δ : ℝ := 2 * M * (incident.card : ℝ) * |h|
  have hΔ0 : 0 ≤ Δ := by positivity
  have hdiff_bound : ∀ g : G, ∀ U : E → G,
      |S_h (localGauge src tgt v g U) - S_h U| ≤ Δ := by
    intro g U
    have hdiff : S_h (localGauge src tgt v g U) - S_h U =
        -h * ∑ e : E, (φ (localGauge src tgt v g U e) - φ (U e)) := by
      simp only [S_h, hS g U, Finset.sum_sub_distrib]
      ring
    have hfilter : ∑ e : E, (φ (localGauge src tgt v g U e) - φ (U e)) =
        ∑ e ∈ incident, (φ (localGauge src tgt v g U e) - φ (U e)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
      simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
      rw [localGauge_eq_of_not_incident src tgt v g U he.1 he.2, sub_self]
    rw [hdiff, hfilter, abs_mul, abs_neg]
    calc |h| * |∑ e ∈ incident, (φ (localGauge src tgt v g U e) - φ (U e))|
        ≤ |h| * ∑ e ∈ incident, |φ (localGauge src tgt v g U e) - φ (U e)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg h)
      _ ≤ |h| * ∑ _e ∈ incident, (2 * M) := by
          gcongr with e _
          calc |φ (localGauge src tgt v g U e) - φ (U e)|
              ≤ |φ (localGauge src tgt v g U e)| + |φ (U e)| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring
      _ = Δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp only [Δ]
          ring
  have hexp_diff : ∀ g : G, ∀ U : E → G,
      |Real.exp (-S_h (localGauge src tgt v g U)) - Real.exp (-S_h U)| ≤
        Real.exp (-S_h U) * (Real.exp Δ - 1) := by
    intro g U
    have hbd := abs_le.mp (hdiff_bound g U)
    have hupper : Real.exp (-S_h (localGauge src tgt v g U)) ≤ Real.exp (-S_h U) * Real.exp Δ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlower : Real.exp (-S_h U) * Real.exp (-Δ) ≤ Real.exp (-S_h (localGauge src tgt v g U)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_inv : 1 - Real.exp (-Δ) ≤ Real.exp Δ - 1 := by
      have h1 : Real.exp (-Δ) * Real.exp Δ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : 0 ≤ (Real.exp Δ - 1) ^ 2 := sq_nonneg _
      have h3 : (1 - Real.exp (-Δ)) * Real.exp Δ = Real.exp Δ - 1 := by
        linear_combination -h1
      have hge1 : 1 ≤ Real.exp Δ := Real.one_le_exp hΔ0
      nlinarith [Real.exp_pos (-Δ)]
    rw [abs_le]
    constructor
    · have hpos := (Real.exp_pos (-S_h U)).le
      nlinarith
    · linarith
  have hsum_eq : (Fintype.card G : ℂ) * ∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ) =
      ∑ g : G, ∑ U : E → G,
        O (localGauge src tgt v g U) *
          ((Real.exp (-S_h (localGauge src tgt v g U)) - Real.exp (-S_h U) : ℝ) : ℂ) := by
    have hreidx : ∀ g : G,
        (∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)) =
          ∑ U : E → G, O (localGauge src tgt v g U) * (Real.exp (-S_h (localGauge src tgt v g U)) : ℂ) :=
      fun g => (Fintype.sum_equiv (localGaugeEquiv src tgt v g)
        (fun U => O (localGauge src tgt v g U) * (Real.exp (-S_h (localGauge src tgt v g U)) : ℂ))
        (fun U => O U * (Real.exp (-S_h U) : ℂ)) (fun _ => rfl)).symm
    have hvanish : ∑ g : G, ∑ U : E → G, O (localGauge src tgt v g U) * (Real.exp (-S_h U) : ℂ) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun U _ => ?_
      rw [← Finset.sum_mul, hO U, zero_mul]
    calc (Fintype.card G : ℂ) * ∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)
        = ∑ _g : G, ∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ g : G, ∑ U : E → G,
            O (localGauge src tgt v g U) * (Real.exp (-S_h (localGauge src tgt v g U)) : ℂ) :=
            Finset.sum_congr rfl fun g _ => hreidx g
      _ = (∑ g : G, ∑ U : E → G,
            O (localGauge src tgt v g U) * (Real.exp (-S_h (localGauge src tgt v g U)) : ℂ)) -
            ∑ g : G, ∑ U : E → G, O (localGauge src tgt v g U) * (Real.exp (-S_h U) : ℂ) := by
            rw [hvanish, sub_zero]
      _ = _ := by
            simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Complex.ofReal_sub]
  have hnorm_sum : (Fintype.card G : ℝ) * ‖∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)‖ ≤
      (Fintype.card G : ℝ) * (B * (Real.exp Δ - 1) * partitionFn S_h) := by
    have h1 : ‖(Fintype.card G : ℂ) * ∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)‖ =
        (Fintype.card G : ℝ) * ‖∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [← h1, hsum_eq]
    calc ‖∑ g : G, ∑ U : E → G, O (localGauge src tgt v g U) *
            ((Real.exp (-S_h (localGauge src tgt v g U)) - Real.exp (-S_h U) : ℝ) : ℂ)‖
        ≤ ∑ g : G, ‖∑ U : E → G, O (localGauge src tgt v g U) *
            ((Real.exp (-S_h (localGauge src tgt v g U)) - Real.exp (-S_h U) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ g : G, ∑ U : E → G, ‖O (localGauge src tgt v g U) *
            ((Real.exp (-S_h (localGauge src tgt v g U)) - Real.exp (-S_h U) : ℝ) : ℂ)‖ := by
          gcongr with g _
          exact norm_sum_le _ _
      _ ≤ ∑ g : G, ∑ U : E → G, B * (Real.exp (-S_h U) * (Real.exp Δ - 1)) := by
          gcongr with g _ U _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hB _) (hexp_diff g U) (abs_nonneg _) hB0
      _ = (Fintype.card G : ℝ) * (B * (Real.exp Δ - 1) * partitionFn S_h) := by
          have hinner : ∀ g : G,
              (∑ U : E → G, B * (Real.exp (-S_h U) * (Real.exp Δ - 1))) =
                B * (Real.exp Δ - 1) * partitionFn S_h := by
            intro g
            simp only [partitionFn, Finset.mul_sum]
            refine Finset.sum_congr rfl fun U _ => by ring
          rw [Finset.sum_congr rfl fun g _ => hinner g, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
  have hZ_pos : 0 < partitionFn S_h := partitionFn_pos S_h
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_bd : ‖∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)‖ ≤
      B * (Real.exp Δ - 1) * partitionFn S_h :=
    le_of_mul_le_mul_left hnorm_sum hG_pos
  rw [expectation, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ_pos.le]
  calc (partitionFn S_h)⁻¹ * ‖∑ U : E → G, O U * (Real.exp (-S_h U) : ℂ)‖
      ≤ (partitionFn S_h)⁻¹ * (B * (Real.exp Δ - 1) * partitionFn S_h) :=
        mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hZ_pos.le)
    _ = B * (Real.exp Δ - 1) := by
        field_simp [hZ_pos.ne']

end ElitzurTheorem
