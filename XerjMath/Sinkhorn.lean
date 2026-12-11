module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sinkhorn's theorem

This file proves **Sinkhorn's theorem** (`Q7524563` in the Xerj Math observatory):
every strictly positive `n × n` real matrix `A` (`n > 0`, `∀ i j, 0 < A i j`) can be scaled by
strictly positive diagonal matrices `Matrix.diagonal r` and `Matrix.diagonal c` to a doubly
stochastic matrix `B = Matrix.diagonal r * A * Matrix.diagonal c`; moreover, `B` is unique and
`(r, c)` is unique up to `(t • r, t⁻¹ • c)` for `t > 0`.

* `Sinkhorn.exists_doubly_stochastic_scaling`: existence of strictly positive vectors `r, c` such
  that `B = Matrix.diagonal r * A * Matrix.diagonal c` has strictly positive entries and all row
  and column sums equal to `1`.
* `Sinkhorn.unique_scaling`: uniqueness of the scaling vectors up to a positive scalar `t > 0`
  and uniqueness of the resulting doubly stochastic matrix `B`.
* `Sinkhorn.sinkhorn`: combined existence and uniqueness statement.
-/

namespace Sinkhorn

section Private

private lemma mulVec_pos_of_mem_simplex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) {y : Fin n → ℝ} (hy_nn : ∀ j, 0 ≤ y j) (hy_sum : ∑ j, y j = 1)
    (i : Fin n) : 0 < (A.mulVec y) i := by
  have hex : ∃ j : Fin n, 0 < y j := by
    by_contra h
    push Not at h
    have h0 : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hy_nn j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : 0 < A i j₀ * y j₀ := mul_pos (hA i j₀) hj₀
  have hle : A i j₀ * y j₀ ≤ ∑ j, A i j * y j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hA i j)) (hy_nn j)) (Finset.mem_univ j₀)
  exact lt_of_lt_of_le hterm hle

private lemma isCompact_simplex (n : ℕ) :
    IsCompact {y : Fin n → ℝ | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1} := by
  have hsub : {y : Fin n → ℝ | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1} ⊆
      Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro y ⟨hnn, hsum⟩ j _
    refine ⟨hnn j, ?_⟩
    have hle : y j ≤ ∑ k, y k :=
      Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
    linarith
  have hclosed : IsClosed {y : Fin n → ℝ | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1} := by
    have h1 : IsClosed {y : Fin n → ℝ | ∀ j, 0 ≤ y j} := by
      have : {y : Fin n → ℝ | ∀ j, 0 ≤ y j} = ⋂ j, {y : Fin n → ℝ | 0 ≤ y j} := by
        ext y; simp
      rw [this]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {y : Fin n → ℝ | ∑ j, y j = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma diagonal_mul_mul_diagonal_apply {n : ℕ} (r c : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.diagonal r * A * Matrix.diagonal c) i j = r i * A i j * c j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

end Private

public section

/-- **Sinkhorn's theorem** (existence): for any strictly positive `n × n` real matrix `A`
(`0 < n`, `∀ i j, 0 < A i j`), there exist strictly positive vectors `r, c : Fin n → ℝ` such that
`B = Matrix.diagonal r * A * Matrix.diagonal c` is strictly positive and doubly stochastic. -/
theorem exists_doubly_stochastic_scaling {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) :
    ∃ r c : Fin n → ℝ,
      (∀ i, 0 < r i) ∧
      (∀ j, 0 < c j) ∧
      (∀ i j, 0 < (Matrix.diagonal r * A * Matrix.diagonal c) i j) ∧
      (∀ i, ∑ j, (Matrix.diagonal r * A * Matrix.diagonal c) i j = 1) ∧
      (∀ j, ∑ i, (Matrix.diagonal r * A * Matrix.diagonal c) i j = 1) := by
  let Δ : Set (Fin n → ℝ) := {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1}
  let y₀ : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy₀_mem : y₀ ∈ Δ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [y₀, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hn_pos)]
  let F : (Fin n → ℝ) → ℝ := fun y => (∏ j, y j) / (∏ i, (A.mulVec y) i)
  have hF_cont : ContinuousOn F Δ := by
    have hnum : Continuous (fun y : Fin n → ℝ => ∏ j, y j) := by fun_prop
    have hden : Continuous (fun y : Fin n → ℝ => ∏ i, (A.mulVec y) i) := by
      have : (fun y : Fin n → ℝ => ∏ i, (A.mulVec y) i) =
          fun y => ∏ i, ∑ j, A i j * y j := rfl
      rw [this]
      fun_prop
    refine ContinuousOn.div hnum.continuousOn hden.continuousOn fun y hy => ?_
    exact ne_of_gt (Finset.prod_pos fun i _ => mulVec_pos_of_mem_simplex hA hy.1 hy.2 i)
  obtain ⟨y, hy_mem, hy_max⟩ := (isCompact_simplex n).exists_isMaxOn ⟨y₀, hy₀_mem⟩ hF_cont
  have hFy₀_pos : 0 < F y₀ := by
    dsimp [F]
    refine div_pos (Finset.prod_pos fun _ _ => by dsimp [y₀]; positivity)
      (Finset.prod_pos fun i _ => mulVec_pos_of_mem_simplex hA hy₀_mem.1 hy₀_mem.2 i)
  have hFy_pos : 0 < F y := lt_of_lt_of_le hFy₀_pos (hy_max hy₀_mem)
  have hy_pos : ∀ j, 0 < y j := by
    intro j
    rcases eq_or_lt_of_le (hy_mem.1 j) with h0 | hpos
    · have hprod0 : ∏ k, y k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
      have : F y = 0 := by dsimp [F]; rw [hprod0, zero_div]
      linarith
    · exact hpos
  have hAy_pos : ∀ i, 0 < (A.mulVec y) i := fun i =>
    mulVec_pos_of_mem_simplex hA hy_mem.1 hy_mem.2 i
  have hstat : ∀ j k : Fin n,
      (y j)⁻¹ - ∑ i, A i j / (A.mulVec y) i = (y k)⁻¹ - ∑ i, A i k / (A.mulVec y) i := by
    intro j k
    let e : Fin n → ℝ := fun l => (if l = j then (1 : ℝ) else 0) - (if l = k then (1 : ℝ) else 0)
    let γ : ℝ → Fin n → ℝ := fun t l => y l + t * e l
    let g : ℝ → ℝ := fun t => (∑ l, Real.log (γ t l)) - (∑ i, Real.log ((A.mulVec (γ t)) i))
    have hε_pos : 0 < min (y j) (y k) := lt_min (hy_pos j) (hy_pos k)
    have hγ_mem : ∀ t, |t| < min (y j) (y k) → γ t ∈ Δ ∧ ∀ l, 0 < γ t l := by
      intro t ht
      have htl : ∀ l, 0 < γ t l := by
        intro l
        dsimp [γ, e]
        have ht1 : -min (y j) (y k) < t := (abs_lt.mp ht).1
        have ht2 : t < min (y j) (y k) := (abs_lt.mp ht).2
        split_ifs with hlj hlk hlk
        · linarith [hy_pos l]
        · subst hlj; linarith [min_le_left (y l) (y k)]
        · subst hlk; linarith [min_le_right (y j) (y l)]
        · linarith [hy_pos l]
      refine ⟨⟨fun l => le_of_lt (htl l), ?_⟩, htl⟩
      dsimp [γ, e]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact hy_mem.2
    have hg_max : IsLocalMax g 0 := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      obtain ⟨hmem_t, hpos_t⟩ := hγ_mem t ht
      have hApos_t : ∀ i, 0 < (A.mulVec (γ t)) i := fun i =>
        mulVec_pos_of_mem_simplex hA hmem_t.1 hmem_t.2 i
      have hg_t : g t = Real.log (F (γ t)) := by
        dsimp [g, F]
        rw [Real.log_div (ne_of_gt (Finset.prod_pos fun l _ => hpos_t l))
          (ne_of_gt (Finset.prod_pos fun i _ => hApos_t i)),
          Real.log_prod (fun l _ => ne_of_gt (hpos_t l)),
          Real.log_prod (fun i _ => ne_of_gt (hApos_t i))]
      have hg_0 : g 0 = Real.log (F y) := by
        have hγ0 : γ 0 = y := by ext l; simp [γ]
        dsimp [g, F]
        rw [hγ0, Real.log_div (ne_of_gt (Finset.prod_pos fun l _ => hy_pos l))
          (ne_of_gt (Finset.prod_pos fun i _ => hAy_pos i)),
          Real.log_prod (fun l _ => ne_of_gt (hy_pos l)),
          Real.log_prod (fun i _ => ne_of_gt (hAy_pos i))]
      rw [hg_t, hg_0]
      have hFt_pos : 0 < F (γ t) := div_pos (Finset.prod_pos fun l _ => hpos_t l)
        (Finset.prod_pos fun i _ => hApos_t i)
      exact Real.log_le_log hFt_pos (hy_max hmem_t)
    have hderiv1 : HasDerivAt (fun t => ∑ l, Real.log (γ t l))
        ((y j)⁻¹ - (y k)⁻¹) 0 := by
      have hsum : HasDerivAt (fun t => ∑ l, Real.log (γ t l))
          (∑ l, e l / y l) 0 := by
        have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
            HasDerivAt (fun t => Real.log (γ t l)) (e l / y l) 0 := by
          intro l _
          have hlin : HasDerivAt (fun t => γ t l) (e l) 0 := by
            have := (hasDerivAt_id (0 : ℝ)).mul_const (e l)
            simpa [γ, mul_comm] using this.const_add (y l)
          have hlog := hlin.log (by simpa [γ] using ne_of_gt (hy_pos l))
          simpa [γ] using hlog
        exact HasDerivAt.fun_sum hterm
      have hval : ∑ l, e l / y l = (y j)⁻¹ - (y k)⁻¹ := by
        dsimp [e]
        simp only [sub_div, Finset.sum_sub_distrib, ite_div, zero_div,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_div]
      rwa [hval] at hsum
    have hderiv2 : HasDerivAt (fun t => ∑ i, Real.log ((A.mulVec (γ t)) i))
        (∑ i, (A i j - A i k) / (A.mulVec y) i) 0 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun t => Real.log ((A.mulVec (γ t)) i))
            ((A i j - A i k) / (A.mulVec y) i) 0 := by
        intro i _
        have hlin_eq : (fun t => (A.mulVec (γ t)) i) =
            fun t => (A.mulVec y) i + t * (A i j - A i k) := by
          ext t
          simp only [Matrix.mulVec, dotProduct, γ, e, mul_add, Finset.sum_add_distrib]
          congr 1
          calc
            ∑ l, A i l * (t * ((if l = j then (1 : ℝ) else 0) - if l = k then 1 else 0))
              = t * ∑ l, (A i l * (if l = j then (1 : ℝ) else 0) -
                  A i l * (if l = k then 1 else 0)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
            _ = t * (A i j - A i k) := by
                simp [Finset.sum_sub_distrib]
        have hlin : HasDerivAt (fun t => (A.mulVec (γ t)) i) (A i j - A i k) 0 := by
          rw [hlin_eq]
          have := (hasDerivAt_id (0 : ℝ)).mul_const (A i j - A i k)
          simpa [mul_comm] using this.const_add ((A.mulVec y) i)
        have hγ0 : (A.mulVec (γ 0)) i = (A.mulVec y) i := by
          simpa using congrFun hlin_eq 0
        have hlog := hlin.log (by rw [hγ0]; exact ne_of_gt (hAy_pos i))
        rwa [hγ0] at hlog
      exact HasDerivAt.fun_sum hterm
    have hderiv_g : HasDerivAt g
        (((y j)⁻¹ - (y k)⁻¹) - ∑ i, (A i j - A i k) / (A.mulVec y) i) 0 :=
      hderiv1.sub hderiv2
    have hzero := hg_max.hasDerivAt_eq_zero hderiv_g
    have hsplit : ∑ i, (A i j - A i k) / (A.mulVec y) i =
        (∑ i, A i j / (A.mulVec y) i) - (∑ i, A i k / (A.mulVec y) i) := by
      simp only [sub_div, Finset.sum_sub_distrib]
    rw [hsplit] at hzero
    linarith
  let j₀ : Fin n := ⟨0, hn⟩
  set C : ℝ := (y j₀)⁻¹ - ∑ i, A i j₀ / (A.mulVec y) i
  have hC_all : ∀ j : Fin n, (y j)⁻¹ - ∑ i, A i j / (A.mulVec y) i = C :=
    fun j => hstat j j₀
  have hC_zero : C = 0 := by
    have hsum1 : ∑ j, y j * ((y j)⁻¹ - ∑ i, A i j / (A.mulVec y) i) = C := by
      calc
        ∑ j, y j * ((y j)⁻¹ - ∑ i, A i j / (A.mulVec y) i)
          = ∑ j, y j * C := Finset.sum_congr rfl fun j _ => by rw [hC_all j]
        _ = (∑ j, y j) * C := (Finset.sum_mul ..).symm
        _ = C := by rw [hy_mem.2, one_mul]
    have hsum2 : ∑ j, y j * ((y j)⁻¹ - ∑ i, A i j / (A.mulVec y) i) = 0 := by
      have h1 : ∑ j, y j * (y j)⁻¹ = (n : ℝ) := by
        calc
          ∑ j, y j * (y j)⁻¹ = ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_congr rfl fun j _ => mul_inv_cancel₀ (ne_of_gt (hy_pos j))
          _ = (n : ℝ) := by simp
      have h2 : ∑ j, y j * ∑ i, A i j / (A.mulVec y) i = (n : ℝ) := by
        calc
          ∑ j, y j * ∑ i, A i j / (A.mulVec y) i
            = ∑ j, ∑ i, (A i j * y j) / (A.mulVec y) i := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, ∑ j, (A i j * y j) / (A.mulVec y) i := Finset.sum_comm
          _ = ∑ i, (∑ j, A i j * y j) / (A.mulVec y) i := by
              refine Finset.sum_congr rfl fun i _ => (Finset.sum_div ..).symm
          _ = ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact div_self (ne_of_gt (hAy_pos i))
          _ = (n : ℝ) := by simp
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    linarith
  let r : Fin n → ℝ := fun i => ((A.mulVec y) i)⁻¹
  let c : Fin n → ℝ := y
  refine ⟨r, c, fun i => inv_pos.mpr (hAy_pos i), hy_pos, ?_, ?_, ?_⟩
  · intro i j
    rw [diagonal_mul_mul_diagonal_apply]
    exact mul_pos (mul_pos (inv_pos.mpr (hAy_pos i)) (hA i j)) (hy_pos j)
  · intro i
    simp_rw [diagonal_mul_mul_diagonal_apply]
    calc
      ∑ j, r i * A i j * c j = r i * ∑ j, A i j * y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (hAy_pos i))
  · intro j
    simp_rw [diagonal_mul_mul_diagonal_apply]
    have hj := hC_all j
    rw [hC_zero] at hj
    have hsum_eq : ∑ i, A i j / (A.mulVec y) i = (y j)⁻¹ := by linarith
    calc
      ∑ i, r i * A i j * c j = (∑ i, A i j / (A.mulVec y) i) * y j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by dsimp [r, c]; ring
      _ = (y j)⁻¹ * y j := by rw [hsum_eq]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (hy_pos j))

/-- **Sinkhorn's theorem** (uniqueness): if `(r₁, c₁)` and `(r₂, c₂)` are two strictly positive
scalings of a strictly positive matrix `A` to doubly stochastic matrices `B₁` and `B₂`, then
there exists `t > 0` such that `r₂ = t • r₁`, `c₂ = t⁻¹ • c₁`, and `B₂ = B₁`. -/
theorem unique_scaling {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j)
    {r₁ c₁ r₂ c₂ : Fin n → ℝ}
    (hr₁ : ∀ i, 0 < r₁ i) (hc₁ : ∀ j, 0 < c₁ j)
    (hr₂ : ∀ i, 0 < r₂ i) (hc₂ : ∀ j, 0 < c₂ j)
    (hrow₁ : ∀ i, ∑ j, (Matrix.diagonal r₁ * A * Matrix.diagonal c₁) i j = 1)
    (hcol₁ : ∀ j, ∑ i, (Matrix.diagonal r₁ * A * Matrix.diagonal c₁) i j = 1)
    (hrow₂ : ∀ i, ∑ j, (Matrix.diagonal r₂ * A * Matrix.diagonal c₂) i j = 1)
    (hcol₂ : ∀ j, ∑ i, (Matrix.diagonal r₂ * A * Matrix.diagonal c₂) i j = 1) :
    (∃ t : ℝ, 0 < t ∧ r₂ = t • r₁ ∧ c₂ = t⁻¹ • c₁) ∧
      Matrix.diagonal r₂ * A * Matrix.diagonal c₂ =
        Matrix.diagonal r₁ * A * Matrix.diagonal c₁ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal r₁ * A * Matrix.diagonal c₁
  let B₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal r₂ * A * Matrix.diagonal c₂
  let u : Fin n → ℝ := fun i => r₂ i / r₁ i
  let v : Fin n → ℝ := fun j => c₂ j / c₁ j
  have hB₁_pos : ∀ i j, 0 < B₁ i j := fun i j => by
    dsimp [B₁]
    rw [diagonal_mul_mul_diagonal_apply]
    exact mul_pos (mul_pos (hr₁ i) (hA i j)) (hc₁ j)
  have hB₂_eq : ∀ i j, B₂ i j = u i * B₁ i j * v j := fun i j => by
    dsimp [B₁, B₂, u, v]
    rw [diagonal_mul_mul_diagonal_apply, diagonal_mul_mul_diagonal_apply]
    field_simp [ne_of_gt (hr₁ i), ne_of_gt (hc₁ j)]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (hr₂ i) (hr₁ i)
  have hv_pos : ∀ j, 0 < v j := fun j => div_pos (hc₂ j) (hc₁ j)
  have hrow_ge : u i₀ * v j₀ ≤ 1 := by
    calc
      u i₀ * v j₀ = u i₀ * v j₀ * ∑ j, B₁ i₀ j := by rw [hrow₁ i₀, mul_one]
      _ = ∑ j, u i₀ * B₁ i₀ j * v j₀ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, u i₀ * B₁ i₀ j * v j := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ j))
            (le_of_lt (mul_pos (hu_pos i₀) (hB₁_pos i₀ j)))
      _ = ∑ j, B₂ i₀ j := Finset.sum_congr rfl fun j _ => (hB₂_eq i₀ j).symm
      _ = 1 := hrow₂ i₀
  have hcol_le : 1 ≤ u i₀ * v j₀ := by
    calc
      1 = ∑ i, B₂ i j₀ := (hcol₂ j₀).symm
      _ = ∑ i, u i * B₁ i j₀ * v j₀ := Finset.sum_congr rfl fun i _ => hB₂_eq i j₀
      _ ≤ ∑ i, u i₀ * B₁ i j₀ * v j₀ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : u i * B₁ i j₀ ≤ u i₀ * B₁ i j₀ :=
            mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (le_of_lt (hB₁_pos i j₀))
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt (hv_pos j₀))
      _ = u i₀ * v j₀ * ∑ i, B₁ i j₀ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = u i₀ * v j₀ := by rw [hcol₁ j₀, mul_one]
  have huv1 : u i₀ * v j₀ = 1 := le_antisymm hrow_ge hcol_le
  have hv_const : ∀ j, v j = v j₀ := by
    have hsum0 : ∑ j, u i₀ * B₁ i₀ j * (v j - v j₀) = 0 := by
      have h1 : ∑ j, u i₀ * B₁ i₀ j * v j = 1 := by
        calc
          ∑ j, u i₀ * B₁ i₀ j * v j = ∑ j, B₂ i₀ j :=
            Finset.sum_congr rfl fun j _ => (hB₂_eq i₀ j).symm
          _ = 1 := hrow₂ i₀
      have h2 : ∑ j, u i₀ * B₁ i₀ j * v j₀ = 1 := by
        calc
          ∑ j, u i₀ * B₁ i₀ j * v j₀ = u i₀ * v j₀ * ∑ j, B₁ i₀ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          _ = 1 := by rw [huv1, hrow₁ i₀, mul_one]
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (le_of_lt (mul_pos (hu_pos i₀) (hB₁_pos i₀ j)))
        (sub_nonneg.mpr (hj₀ j (Finset.mem_univ j)))).mp hsum0
    intro j
    have hj := hterm0 j (Finset.mem_univ j)
    have hpos : u i₀ * B₁ i₀ j ≠ 0 := ne_of_gt (mul_pos (hu_pos i₀) (hB₁_pos i₀ j))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hpos)
  have hu_const : ∀ i, u i = u i₀ := by
    have hsum0 : ∑ i, (u i₀ - u i) * (B₁ i j₀ * v j₀) = 0 := by
      have h1 : ∑ i, u i * (B₁ i j₀ * v j₀) = 1 := by
        calc
          ∑ i, u i * (B₁ i j₀ * v j₀) = ∑ i, B₂ i j₀ :=
            Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← hB₂_eq i j₀]
          _ = 1 := hcol₂ j₀
      have h2 : ∑ i, u i₀ * (B₁ i j₀ * v j₀) = 1 := by
        calc
          ∑ i, u i₀ * (B₁ i j₀ * v j₀) = u i₀ * v j₀ * ∑ i, B₁ i j₀ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          _ = 1 := by rw [huv1, hcol₁ j₀, mul_one]
      simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hi₀ i (Finset.mem_univ i)))
        (le_of_lt (mul_pos (hB₁_pos i j₀) (hv_pos j₀)))).mp hsum0
    intro i
    have hi := hterm0 i (Finset.mem_univ i)
    have hpos : B₁ i j₀ * v j₀ ≠ 0 := ne_of_gt (mul_pos (hB₁_pos i j₀) (hv_pos j₀))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hpos)).symm
  have ht_pos : 0 < u i₀ := hu_pos i₀
  have hvj₀ : v j₀ = (u i₀)⁻¹ := by
    field_simp [ne_of_gt ht_pos]
    linarith
  have hr_eq : r₂ = u i₀ • r₁ := by
    ext i
    have hi : r₂ i / r₁ i = u i₀ := hu_const i
    rw [Pi.smul_apply, smul_eq_mul, ← hi, div_mul_cancel₀ _ (ne_of_gt (hr₁ i))]
  have hc_eq : c₂ = (u i₀)⁻¹ • c₁ := by
    ext j
    have hj : c₂ j / c₁ j = (u i₀)⁻¹ := (hv_const j).trans hvj₀
    rw [Pi.smul_apply, smul_eq_mul, ← hj, div_mul_cancel₀ _ (ne_of_gt (hc₁ j))]
  refine ⟨⟨u i₀, ht_pos, hr_eq, hc_eq⟩, ?_⟩
  ext i j
  change B₂ i j = B₁ i j
  rw [hB₂_eq, hu_const i, hv_const j, hvj₀]
  field_simp [ne_of_gt ht_pos]

/-- **Sinkhorn's theorem**: every strictly positive `n × n` real matrix `A` (`0 < n`) admits a
unique doubly stochastic diagonal scaling `B = Matrix.diagonal r * A * Matrix.diagonal c` with
strictly positive `r, c : Fin n → ℝ`, and `(r, c)` is unique up to `(t • r, t⁻¹ • c)` (`t > 0`). -/
theorem sinkhorn {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) :
    ∃ r c : Fin n → ℝ,
      (∀ i, 0 < r i) ∧
      (∀ j, 0 < c j) ∧
      (∀ i j, 0 < (Matrix.diagonal r * A * Matrix.diagonal c) i j) ∧
      (∀ i, ∑ j, (Matrix.diagonal r * A * Matrix.diagonal c) i j = 1) ∧
      (∀ j, ∑ i, (Matrix.diagonal r * A * Matrix.diagonal c) i j = 1) ∧
      ∀ r' c' : Fin n → ℝ,
        (∀ i, 0 < r' i) → (∀ j, 0 < c' j) →
        (∀ i, ∑ j, (Matrix.diagonal r' * A * Matrix.diagonal c') i j = 1) →
        (∀ j, ∑ i, (Matrix.diagonal r' * A * Matrix.diagonal c') i j = 1) →
        (∃ t : ℝ, 0 < t ∧ r' = t • r ∧ c' = t⁻¹ • c) ∧
          Matrix.diagonal r' * A * Matrix.diagonal c' =
            Matrix.diagonal r * A * Matrix.diagonal c := by
  obtain ⟨r, c, hr, hc, hpos, hrow, hcol⟩ := exists_doubly_stochastic_scaling hn hA
  exact ⟨r, c, hr, hc, hpos, hrow, hcol, fun r' c' hr' hc' hrow' hcol' =>
    unique_scaling hn hA hr hc hr' hc' hrow hcol hrow' hcol'⟩

end

end Sinkhorn
