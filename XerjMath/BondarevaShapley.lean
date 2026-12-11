module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Bondareva–Shapley Theorem

This file formalizes the **Bondareva–Shapley theorem** (Bondareva 1963, Shapley 1967), the
fundamental theorem of cooperative game theory with transferable utility: a finite cooperative
game `(N, v)` has a nonempty **core** if and only if it is **balanced**.

## Main results

For a finite player set `N` (`[Fintype N] [DecidableEq N]`) and characteristic function
`v : Finset N → ℝ`:

* `BondarevaShapley.Core`: the core of `(N, v)`, consisting of efficient allocations
  `x : N → ℝ` (`∑ i, x i = v Finset.univ`) satisfying coalitional rationality
  (`∀ S, v S ≤ ∑ i ∈ S, x i`).
* `BondarevaShapley.IsBalancedWeights`: a nonnegative weight function `λ : Finset N → ℝ`
  satisfying `∀ i : N, ∑ S with i ∈ S, λ S = 1`.
* `BondarevaShapley.IsBalanced`: balancedness of `(N, v)`, i.e.
  `∑ S, λ S * v S ≤ v Finset.univ` for every balanced weight vector `λ`.
* `BondarevaShapley.isBalanced_of_core_nonempty`: every game with nonempty core is balanced.
* `BondarevaShapley.core_nonempty_of_isBalanced`: every balanced game (with `v ∅ = 0`) has a
  nonempty core (proved via Hahn–Banach separation on compact convex sets and sequential
  compactness).
* `BondarevaShapley.bondareva_shapley`: **Bondareva–Shapley theorem**:
  `(Core v).Nonempty ↔ IsBalanced v` (assuming `v ∅ = 0`).
-/

public section

namespace BondarevaShapley

open Finset Filter
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The **core** of a cooperative game `(N, v)`: allocations `x : N → ℝ` that are efficient
(`∑ i, x i = v Finset.univ`) and coalitionally rational (`∀ S, v S ≤ ∑ i ∈ S, x i`). -/
@[expose] def Core (v : Finset N → ℝ) : Set (N → ℝ) :=
  { x : N → ℝ | ∑ i : N, x i = v Finset.univ ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i }

/-- A weight assignment `lam : Finset N → ℝ` is **balanced** if `lam S ≥ 0` for all `S` and
for every player `i : N`, the weights of coalitions containing `i` sum to `1`. -/
@[expose] def IsBalancedWeights (lam : Finset N → ℝ) : Prop :=
  (∀ S : Finset N, 0 ≤ lam S) ∧
    ∀ i : N, ∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), lam S = 1

/-- A cooperative game `(N, v)` is **balanced** if `∑ S, lam S * v S ≤ v Finset.univ` for every
balanced weight vector `lam`. -/
@[expose] def IsBalanced (v : Finset N → ℝ) : Prop :=
  ∀ lam : Finset N → ℝ, IsBalancedWeights lam → ∑ S : Finset N, lam S * v S ≤ v Finset.univ

/-- Easy direction: if the core of `(N, v)` is nonempty, then `(N, v)` is balanced. -/
theorem isBalanced_of_core_nonempty {v : Finset N → ℝ} (hcore : (Core v).Nonempty) :
    IsBalanced v := by
  obtain ⟨x, heff, hrat⟩ := hcore
  intro lam ⟨hlam_nonneg, hlam_bal⟩
  calc ∑ S : Finset N, lam S * v S
      ≤ ∑ S : Finset N, lam S * ∑ i ∈ S, x i :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hrat S) (hlam_nonneg S)
    _ = ∑ S : Finset N, ∑ i ∈ S, lam S * x i :=
        Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
    _ = ∑ i : N, ∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), lam S * x i := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
    _ = ∑ i : N, (∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), lam S) * x i :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i : N, x i := by
        simp_rw [hlam_bal, one_mul]
    _ = v Finset.univ := heff

private lemma approx_core_of_isBalanced [Nonempty N] {v : Finset N → ℝ}
    (hbal : IsBalanced v) {M : ℝ} (hM2 : 2 ≤ M) :
    ∃ w : N → ℝ,
      |v Finset.univ - ∑ i : N, w i| ≤ 1 / M ∧
      ∀ S : Finset N, S ≠ ∅ → v S - ∑ i ∈ S, w i ≤ 2 / M ^ 2 := by
  have hM_pos : 0 < M := by linarith
  let B : Set (Finset N → ℝ) :=
    { μ | (∀ S, 0 ≤ μ S) ∧ μ ∅ = 0 ∧ ∑ S : Finset N, μ S ≤ M }
  have hB_conv : Convex ℝ B := by
    intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
    refine ⟨fun S => add_nonneg (mul_nonneg ha (hμ₁.1 S)) (mul_nonneg hb (hμ₂.1 S)), ?_, ?_⟩
    · simp [hμ₁.2.1, hμ₂.2.1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith [hμ₁.2.2, hμ₂.2.2]
  have hB_closed : IsClosed B := by
    have h1 : IsClosed { μ : Finset N → ℝ | ∀ S, 0 ≤ μ S } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)
    have h2 : IsClosed { μ : Finset N → ℝ | μ ∅ = 0 } :=
      isClosed_eq (continuous_apply ∅) continuous_const
    have hsum_cont : Continuous (fun μ : Finset N → ℝ => ∑ S : Finset N, μ S) := by fun_prop
    have h3 : IsClosed { μ : Finset N → ℝ | ∑ S : Finset N, μ S ≤ M } :=
      isClosed_le hsum_cont continuous_const
    exact h1.inter (h2.inter h3)
  have hB_bdd : Bornology.IsBounded B := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, fun μ hμ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_pos.le]
    intro S
    rw [Real.norm_eq_abs, abs_of_nonneg (hμ.1 S)]
    exact (Finset.single_le_sum (fun T _ => hμ.1 T) (Finset.mem_univ S)).trans hμ.2.2
  have hB_compact : IsCompact B := Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd
  let Φ : (Finset N → ℝ) →ₗ[ℝ] (N → ℝ) × ℝ :=
    { toFun := fun μ =>
        (fun i => ∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), μ S,
         ∑ S : Finset N, μ S * v S)
      map_add' := fun μ₁ μ₂ => by
        ext i
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c μ => by
        ext i
        · simp [Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have hΦ_cont : Continuous Φ := Φ.continuous_of_finiteDimensional
  let K : Set ((N → ℝ) × ℝ) := Φ '' B
  have hK_conv : Convex ℝ K := hB_conv.linear_image Φ
  have hK_closed : IsClosed K := (hB_compact.image hΦ_cont).isClosed
  let p₀ : (N → ℝ) × ℝ := (fun _ => 1, v Finset.univ + 1 / M)
  have hp₀_not : p₀ ∉ K := by
    rintro ⟨μ, hμB, hΦμ⟩
    have h1 : ∀ i : N, ∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), μ S = 1 :=
      fun i => congrFun (congrArg Prod.fst hΦμ) i
    have h2 : ∑ S : Finset N, μ S * v S = v Finset.univ + 1 / M := congrArg Prod.snd hΦμ
    have hbal_le : ∑ S : Finset N, μ S * v S ≤ v Finset.univ := hbal μ ⟨hμB.1, h1⟩
    have hinv_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
    linarith
  obtain ⟨L, c, hLc, hLp₀⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hp₀_not
  let x : N → ℝ := fun i => L (Pi.single i 1, 0)
  let α : ℝ := L (0, 1)
  have hL_eq : ∀ (y : N → ℝ) (t : ℝ), L (y, t) = (∑ i : N, x i * y i) + α * t := by
    intro y t
    have hdecomp : (y, t) = (∑ i : N, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
        t • ((0 : N → ℝ), (1 : ℝ)) := by
      ext i
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hdecomp, map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul, x, α]
    rw [mul_comm t]
    congr 1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hL_Φ : ∀ μ : Finset N → ℝ,
      L (Φ μ) = ∑ S : Finset N, μ S * (α * v S + ∑ i ∈ S, x i) := by
    intro μ
    rw [hL_eq]
    have h1 : ∑ i : N, x i * (∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), μ S) =
        ∑ S : Finset N, μ S * ∑ i ∈ S, x i := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : N => i ∈ S) = S := by ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : α * ∑ S : Finset N, μ S * v S = ∑ S : Finset N, μ S * (α * v S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    change (∑ i : N, x i * ∑ S ∈ Finset.univ.filter (fun S : Finset N => i ∈ S), μ S) +
        α * ∑ S : Finset N, μ S * v S = _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  have huniv_ne : (Finset.univ : Finset N) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have hμ_single : ∀ (S : Finset N) (r : ℝ), S ≠ ∅ → 0 ≤ r → r ≤ M →
      Pi.single S r ∈ B := by
    intro S r hS hr0 hrM
    refine ⟨fun T => ?_, ?_, ?_⟩
    · by_cases hTS : T = S <;> simp [hTS, hr0]
    · simp [hS.symm]
    · simp [hrM]
  have hμ_univ_mem : Pi.single (Finset.univ : Finset N) (1 : ℝ) ∈ B :=
    hμ_single Finset.univ 1 huniv_ne zero_le_one (by linarith)
  have hΦ_univ : Φ (Pi.single (Finset.univ : Finset N) (1 : ℝ)) = (fun _ => 1, v Finset.univ) := by
    ext i
    · simp [Φ, Pi.single_apply]
    · simp [Φ, Pi.single_apply]
  have hα_pos : 0 < α := by
    have hlt1 : L (fun _ => 1, v Finset.univ) < L p₀ :=
      lt_trans (hLc _ ⟨_, hμ_univ_mem, hΦ_univ⟩) hLp₀
    rw [hL_eq, hL_eq] at hlt1
    have hinv_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
    nlinarith
  let w : N → ℝ := fun i => -x i / α
  have hkey : ∀ μ ∈ B,
      ∑ S : Finset N, μ S * (v S - ∑ i ∈ S, w i) < (v Finset.univ - ∑ i : N, w i) + 1 / M := by
    intro μ hμB
    have hlt : L (Φ μ) < L p₀ := lt_trans (hLc _ ⟨μ, hμB, rfl⟩) hLp₀
    rw [hL_Φ, hL_eq] at hlt
    have hlhs : ∑ S : Finset N, μ S * (α * v S + ∑ i ∈ S, x i) =
        α * ∑ S : Finset N, μ S * (v S - ∑ i ∈ S, w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hx_sum : ∑ i ∈ S, x i = -(α * ∑ i ∈ S, w i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [w]
        field_simp [hα_pos.ne']
      rw [hx_sum]
      ring
    have hrhs : (∑ i : N, x i * (1 : ℝ)) + α * (v Finset.univ + 1 / M) =
        α * ((v Finset.univ - ∑ i : N, w i) + 1 / M) := by
      have hx_sum : ∑ i : N, x i * (1 : ℝ) = -(α * ∑ i : N, w i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [w]
        field_simp [hα_pos.ne']
      rw [hx_sum]
      ring
    rw [hlhs, hrhs] at hlt
    exact (mul_lt_mul_iff_right₀ hα_pos).mp hlt
  refine ⟨w, ?_, ?_⟩
  · have h0_mem : (0 : Finset N → ℝ) ∈ B :=
      ⟨fun _ => le_rfl, rfl, by simp [hM_pos.le]⟩
    have h0 := hkey 0 h0_mem
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h0
    have h2_mem : Pi.single (Finset.univ : Finset N) (2 : ℝ) ∈ B :=
      hμ_single Finset.univ 2 huniv_ne (by norm_num) hM2
    have h2 := hkey _ h2_mem
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h2
    rw [abs_le]
    constructor <;> linarith
  · intro S hS
    have h2_mem : Pi.single (Finset.univ : Finset N) (2 : ℝ) ∈ B :=
      hμ_single Finset.univ 2 huniv_ne (by norm_num) hM2
    have h2 := hkey _ h2_mem
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h2
    have hS_mem : Pi.single S M ∈ B := hμ_single S M hS hM_pos.le le_rfl
    have hS_lt := hkey _ hS_mem
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hS_lt
    have hmul : M * (v S - ∑ i ∈ S, w i) ≤ 2 / M := by
      have h2M : 1 / M + 1 / M = 2 / M := by ring
      linarith
    have hdiv : v S - ∑ i ∈ S, w i ≤ (2 / M) / M := (le_div_iff₀' hM_pos).mpr hmul
    simpa [div_div, sq] using hdiv

/-- Hard direction: every balanced cooperative game `(N, v)` with `v ∅ = 0` has a nonempty core. -/
theorem core_nonempty_of_isBalanced {v : Finset N → ℝ}
    (hv0 : v ∅ = 0) (hbal : IsBalanced v) :
    (Core v).Nonempty := by
  by_cases hN : Nonempty N
  · choose w hw_eff hw_rat using fun n : ℕ =>
      approx_core_of_isBalanced hbal (M := (n : ℝ) + 2)
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    let a : N → ℝ := fun i => v {i} - 2
    let b : N → ℝ := fun i => (v Finset.univ + 1) - ∑ j ∈ Finset.univ.erase i, a j
    have hw_lower : ∀ (n : ℕ) (i : N), a i ≤ w n i := by
      intro n i
      have hrat := hw_rat n {i} (Finset.singleton_nonempty i).ne_empty
      simp only [Finset.sum_singleton] at hrat
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hM : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have h2 : 2 / ((n : ℝ) + 2) ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      dsimp only [a]
      linarith
    have hw_upper : ∀ (n : ℕ) (i : N), w n i ≤ b i := by
      intro n i
      have heff := (abs_le.mp (hw_eff n)).1
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hsum_le : ∑ j : N, w n j ≤ v Finset.univ + 1 := by linarith
      have hsplit : ∑ j : N, w n j = w n i + ∑ j ∈ Finset.univ.erase i, w n j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, a j ≤ ∑ j ∈ Finset.univ.erase i, w n j :=
        Finset.sum_le_sum fun j _ => hw_lower n j
      dsimp only [b]
      linarith
    let Box : Set (N → ℝ) := Set.univ.pi fun i => Set.Icc (a i) (b i)
    have hBox_compact : IsCompact Box := isCompact_univ_pi fun i => isCompact_Icc
    have hw_mem : ∀ n : ℕ, w n ∈ Box := fun n i _ => ⟨hw_lower n i, hw_upper n i⟩
    obtain ⟨x, _, φ, hφ_mono, hx_lim⟩ := hBox_compact.tendsto_subseq hw_mem
    refine ⟨x, ?_, ?_⟩
    · have hsum_cont : Continuous (fun z : N → ℝ => ∑ i : N, z i) := by fun_prop
      have hsum_lim : Tendsto (fun k => ∑ i : N, w (φ k) i) atTop (𝓝 (∑ i : N, x i)) :=
        hsum_cont.continuousAt.tendsto.comp hx_lim
      have hdiff_lim : Tendsto (fun k => |v Finset.univ - ∑ i : N, w (φ k) i|)
          atTop (𝓝 |v Finset.univ - ∑ i : N, x i|) :=
        (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hsum_lim
      have hbound_lim : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h1.comp hφ_mono.tendsto_atTop
      have hle0 : |v Finset.univ - ∑ i : N, x i| ≤ 0 :=
        le_of_tendsto_of_tendsto hdiff_lim hbound_lim (Eventually.of_forall fun k => hw_eff (φ k))
      have habs0 : |v Finset.univ - ∑ i : N, x i| = 0 := le_antisymm hle0 (abs_nonneg _)
      linarith [abs_eq_zero.mp habs0]
    · intro S
      by_cases hS : S = ∅
      · subst hS; simp [hv0]
      · have hS_cont : Continuous (fun z : N → ℝ => v S - ∑ i ∈ S, z i) := by fun_prop
        have hsum_lim : Tendsto (fun k => v S - ∑ i ∈ S, w (φ k) i)
            atTop (𝓝 (v S - ∑ i ∈ S, x i)) :=
          hS_cont.continuousAt.tendsto.comp hx_lim
        have hbound_lim : Tendsto (fun k : ℕ => 2 / ((φ k : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
          have hsq : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
            (tendsto_pow_atTop two_ne_zero).comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact (tendsto_const_nhds.div_atTop hsq).comp hφ_mono.tendsto_atTop
        have hle0 : v S - ∑ i ∈ S, x i ≤ 0 :=
          le_of_tendsto_of_tendsto hsum_lim hbound_lim
            (Eventually.of_forall fun k => hw_rat (φ k) S hS)
        linarith
  · have : IsEmpty N := not_nonempty_iff.mp hN
    refine ⟨fun i => isEmptyElim i, ?_, fun S => ?_⟩
    · simp [hv0]
    · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [hS, hv0]

/-- **The Bondareva–Shapley theorem** (1963 / 1967):
a finite cooperative game `(N, v)` with `v ∅ = 0` has a nonempty core if and only if it is
balanced. -/
theorem bondareva_shapley {v : Finset N → ℝ} (hv0 : v ∅ = 0) :
    (Core v).Nonempty ↔ IsBalanced v :=
  ⟨isBalanced_of_core_nonempty, core_nonempty_of_isBalanced hv0⟩

end BondarevaShapley

end
