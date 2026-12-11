module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Lax–Richtmyer Equivalence Theorem

This file formalizes the **Lax–Richtmyer equivalence theorem** (1956), the fundamental
theorem of finite-difference numerical analysis: for a consistent linear approximation
`C(Δt)` to a well-posed linear evolution problem `S(t)` on a Banach space `E`,
**convergence holds if and only if the scheme is Lax-stable**.

## Main definitions and results

- `LaxRichtmyer.EvolutionSemigroup`: a well-posed linear evolution semigroup `S : ℝ → E →L[ℝ] E`
  on `[0, T]` (`S 0 = id`, `S (s + t) = S s ∘ S t`, strong continuity on `[0, T]`).
- `LaxRichtmyer.EvolutionSemigroup.uniform_bound`: uniform operator norm bound `‖S t‖ ≤ K`
  on `[0, T]` deduced from strong continuity via Banach–Steinhaus.
- `LaxRichtmyer.IsConsistent`: consistency of `C(Δt)` with `S(Δt)` along trajectories
  `S s u` for `u` in a dense subspace/subset `D ⊆ E`, with `C 0 = id`.
- `LaxRichtmyer.IsLaxStable`: uniform power-boundedness `‖(C Δt) ^ n‖ ≤ M` for `n * Δt ≤ T`.
- `LaxRichtmyer.IsConvergent`: uniform convergence `‖((C (t / n)) ^ n - S t) u₀‖ → 0`
  as `n → ∞` on `[0, T]` for every `u₀ : E`.
- `LaxRichtmyer.telescoping_identity`: `C(Δt)^n - S(n * Δt) = ∑ k, C(Δt)^k (C(Δt) - S(Δt)) S((n - 1 - k) * Δt)`.
- `LaxRichtmyer.convergent_implies_stable`: convergence + single-step boundedness implies
  Lax-stability via the Uniform Boundedness Principle (`banach_steinhaus`).
- `LaxRichtmyer.stable_and_consistent_implies_convergent`: Lax-stability + consistency on a
  dense set implies convergence on all of `E`.
- `LaxRichtmyer.lax_richtmyer_equivalence`: **Lax–Richtmyer Equivalence Theorem**:
  under consistency and single-step boundedness on `[0, T]`, `IsConvergent S C T ↔ IsLaxStable C T`.
-/

public section

namespace LaxRichtmyer

/-- A well-posed linear evolution semigroup `S : ℝ → E →L[ℝ] E` on `[0, T]`. -/
structure EvolutionSemigroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) where
  /-- Time-`t` evolution operator. -/
  op : ℝ → E →L[ℝ] E
  /-- Identity at `t = 0`. -/
  map_zero : op 0 = ContinuousLinearMap.id ℝ E
  /-- Semigroup property for `s, t ≥ 0`. -/
  map_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t)
  /-- Strong continuity on `[0, T]` for every initial datum `u : E`. -/
  continuousOn_eval : ∀ u : E, ContinuousOn (fun t => op t u) (Set.Icc 0 T)

section SemigroupProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}

/-- By strong continuity on the compact interval `[0, T]` and the Banach–Steinhaus
(Uniform Boundedness) theorem, `S.op t` is uniformly norm-bounded on `[0, T]`. -/
lemma EvolutionSemigroup.uniform_bound (S : EvolutionSemigroup E T) (_hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 T, ‖S.op t‖ ≤ K := by
  have hbdd : ∀ u : E, ∃ M : ℝ, ∀ t : Set.Icc 0 T, ‖S.op t.1 u‖ ≤ M := by
    intro u
    have hcomp : IsCompact (Set.Icc 0 T) := isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (S.continuousOn_eval u)
    exact ⟨M, fun t => hM t.1 t.2⟩
  obtain ⟨K, hK⟩ := banach_steinhaus (g := fun t : Set.Icc 0 T => S.op t.1) hbdd
  refine ⟨max K 0, le_max_right _ _, fun t ht => ?_⟩
  exact le_trans (hK ⟨t, ht⟩) (le_max_left _ _)

end SemigroupProps

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Consistency of a step-operator family `C : ℝ → E →L[ℝ] E` with `S` on a subset `D ⊆ E`:
`C 0 = id`, and for every `u ∈ D` and `ε > 0`, there exists `δ > 0` such that
`‖(C Δt - S.op Δt) (S.op s u)‖ ≤ ε * Δt` for all `0 < Δt ≤ δ` and `s ∈ [0, T]`. -/
def IsConsistent {T : ℝ} (S : EvolutionSemigroup E T) (C : ℝ → E →L[ℝ] E) (T' : ℝ) (D : Set E) : Prop :=
  C 0 = ContinuousLinearMap.id ℝ E ∧
  ∀ u ∈ D, ∀ ε > 0, ∃ δ > 0, ∀ Δt ∈ Set.Ioc 0 δ, ∀ s ∈ Set.Icc 0 T',
    ‖(C Δt - S.op Δt) (S.op s u)‖ ≤ ε * Δt

/-- **Lax-stability**: uniform operator-norm bound `‖(C Δt) ^ n‖ ≤ M` for all `n : ℕ`
and `Δt ≥ 0` with `n * Δt ≤ T`. -/
def IsLaxStable (C : ℝ → E →L[ℝ] E) (T : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (Δt : ℝ), 0 ≤ Δt → (n : ℝ) * Δt ≤ T → ‖(C Δt) ^ n‖ ≤ M

/-- **Convergence**: for every `u₀ : E` and `ε > 0`, `((C (t / n)) ^ n) u₀` is within `ε`
of `S.op t u₀` uniformly over `t ∈ [0, T]` for all sufficiently large `n ≥ 1`. -/
def IsConvergent {T : ℝ} (S : EvolutionSemigroup E T) (C : ℝ → E →L[ℝ] E) (T' : ℝ) : Prop :=
  ∀ u₀ : E, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ t ∈ Set.Icc 0 T',
    ‖((C (t / n)) ^ n - S.op t) u₀‖ < ε

end Definitions

section Telescoping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Telescoping identity** for `C(Δt)^n - S(n * Δt)`:
`C(Δt)^n - S(n * Δt) = ∑ k ∈ Finset.range n, (C Δt)^k * (C Δt - S.op Δt) * S.op ((n - 1 - k) * Δt)`.
(Here `*` on `E →L[ℝ] E` is operator composition `ContinuousLinearMap.comp`.) -/
theorem telescoping_identity {T : ℝ} (S : EvolutionSemigroup E T) (C : ℝ → E →L[ℝ] E)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ∀ n : ℕ, (C Δt) ^ n - S.op ((n : ℝ) * Δt) =
      ∑ k ∈ Finset.range n,
        (C Δt) ^ k * (C Δt - S.op Δt) * S.op (((n - 1 - k : ℕ) : ℝ) * Δt)
  | 0 => by
    simp [S.map_zero, ContinuousLinearMap.one_def]
  | n + 1 => by
    have ih := telescoping_identity S C hΔt n
    have hS_step : S.op (((n + 1 : ℕ) : ℝ) * Δt) = S.op ((n : ℝ) * Δt) * S.op Δt := by
      have h1 : (((n + 1 : ℕ) : ℝ) * Δt) = (n : ℝ) * Δt + Δt := by push_cast; ring
      rw [h1]
      exact S.map_add (mul_nonneg (Nat.cast_nonneg n) hΔt) hΔt
    have hdecomp : (C Δt) ^ (n + 1) - S.op (((n + 1 : ℕ) : ℝ) * Δt) =
        (C Δt) ^ n * (C Δt - S.op Δt) +
          ((C Δt) ^ n - S.op ((n : ℝ) * Δt)) * S.op Δt := by
      rw [hS_step, pow_succ]
      noncomm_ring
    rw [hdecomp, ih, Finset.sum_mul, Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hidx : (((n + 1 - 1 - k : ℕ) : ℝ) * Δt) = (((n - 1 - k : ℕ) : ℝ) * Δt) + Δt := by
        have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
        rw [hsub]
        push_cast; ring
      rw [hidx, S.map_add (mul_nonneg (Nat.cast_nonneg _) hΔt) hΔt]
      simp only [← ContinuousLinearMap.mul_def, mul_assoc]
    · simp [S.map_zero, ← ContinuousLinearMap.one_def]

end Telescoping

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Convergence implies Lax-stability** (via Banach–Steinhaus / Uniform Boundedness Principle). -/
theorem convergent_implies_stable {T : ℝ} (hT : 0 ≤ T)
    (S : EvolutionSemigroup E T) (C : ℝ → E →L[ℝ] E)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ Δt ∈ Set.Icc 0 T, ‖C Δt‖ ≤ B)
    (hconv : IsConvergent S C T) :
    IsLaxStable C T := by
  obtain ⟨K, _, hK⟩ := S.uniform_bound hT
  obtain ⟨B, hBnn, hB_le⟩ := hB
  let ι := {p : ℕ × ℝ // 1 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 T}
  let g : ι → E →L[ℝ] E := fun p => (C (p.1.2 / p.1.1)) ^ p.1.1
  have hbdd : ∀ u : E, ∃ M : ℝ, ∀ p : ι, ‖g p u‖ ≤ M := by
    intro u
    obtain ⟨N, hN⟩ := hconv u 1 one_pos
    let B₁ := max B 1
    have hB1_ge1 : 1 ≤ B₁ := le_max_right _ _
    have hB1_nn : 0 ≤ B₁ := le_trans zero_le_one hB1_ge1
    refine ⟨max (K * ‖u‖ + 1) (B₁ ^ N * ‖u‖), ?_⟩
    rintro ⟨⟨n, t⟩, hn1, ht⟩
    dsimp only [g]
    by_cases hnN : N ≤ n
    · have h1 := hN n hnN hn1 t ht
      have htri : ‖((C (t / n)) ^ n) u‖ ≤ ‖((C (t / n)) ^ n - S.op t) u‖ + ‖S.op t u‖ := by
        calc ‖((C (t / n)) ^ n) u‖
            = ‖((C (t / n)) ^ n - S.op t) u + S.op t u‖ := by simp
          _ ≤ ‖((C (t / n)) ^ n - S.op t) u‖ + ‖S.op t u‖ := norm_add_le _ _
      have hS : ‖S.op t u‖ ≤ K * ‖u‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
      exact le_trans (le_trans htri (by linarith)) (le_max_left _ _)
    · push Not at hnN
      have hstep : t / n ∈ Set.Icc 0 T := by
        refine ⟨div_nonneg ht.1 (Nat.cast_nonneg _), ?_⟩
        exact le_trans (div_le_self ht.1 (Nat.one_le_cast.mpr hn1)) ht.2
      have hCn : ‖(C (t / n)) ^ n‖ ≤ B₁ ^ n := by
        calc ‖(C (t / n)) ^ n‖ ≤ ‖C (t / n)‖ ^ n := norm_pow_le' _ hn1
          _ ≤ B ^ n := pow_le_pow_left₀ (norm_nonneg _) (hB_le _ hstep) n
          _ ≤ B₁ ^ n := pow_le_pow_left₀ hBnn (le_max_left _ _) n
      have hB_pow : B₁ ^ n ≤ B₁ ^ N := pow_le_pow_right₀ hB1_ge1 hnN.le
      calc ‖((C (t / n)) ^ n) u‖ ≤ ‖(C (t / n)) ^ n‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ B₁ ^ n * ‖u‖ := mul_le_mul_of_nonneg_right hCn (norm_nonneg _)
        _ ≤ B₁ ^ N * ‖u‖ := mul_le_mul_of_nonneg_right hB_pow (norm_nonneg _)
        _ ≤ max (K * ‖u‖ + 1) (B₁ ^ N * ‖u‖) := le_max_right _ _
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) hbdd
  refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun n Δt hΔt hnΔt => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [pow_zero]
    exact le_trans ContinuousLinearMap.norm_id_le (le_max_right _ _)
  · have ht_mem : (n : ℝ) * Δt ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hΔt, hnΔt⟩
    have hM_app := hM ⟨(n, (n : ℝ) * Δt), hn_pos, ht_mem⟩
    dsimp only [g] at hM_app
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')] at hM_app
    exact le_trans hM_app (le_max_left _ _)

/-- **Lax-stability and consistency on a dense set imply convergence**. -/
theorem stable_and_consistent_implies_convergent {T : ℝ} (hT : 0 < T)
    (S : EvolutionSemigroup E T) (C : ℝ → E →L[ℝ] E) {D : Set E} (hD : Dense D)
    (hcons : IsConsistent S C T D) (hstab : IsLaxStable C T) :
    IsConvergent S C T := by
  obtain ⟨K, hKnn, hK⟩ := S.uniform_bound hT.le
  obtain ⟨M, hMnn, hM⟩ := hstab
  obtain ⟨hC0, hcons_D⟩ := hcons
  -- First prove convergence on the dense set `D`
  have hconv_D : ∀ u ∈ D, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ t ∈ Set.Icc 0 T,
      ‖((C (t / n)) ^ n - S.op t) u‖ < ε := by
    intro u hu ε hε
    set ε₁ : ℝ := ε / (2 * (M + 1) * (T + 1))
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := hcons_D u hu ε₁ hε₁
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · have : T / δ < 0 := by simpa using hN
        linarith [div_pos hT hδpos]
      · exact hpos
    refine ⟨N, fun n hn hn_pos t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_div, hC0, S.map_zero]
      rw [show (ContinuousLinearMap.id ℝ E) ^ n = ContinuousLinearMap.id ℝ E by
        rw [← ContinuousLinearMap.one_def, one_pow]]
      simpa using hε
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      set Δt : ℝ := t / n
      have hΔt_pos : 0 < Δt := div_pos ht_pos (Nat.cast_pos.mpr hn_pos)
      have hΔt_le : Δt < δ := by
        have h1 : T / δ < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have h2 : T / n < δ := (div_lt_comm₀ hδpos (Nat.cast_pos.mpr hn_pos)).mp h1
        have h3 : t / n ≤ T / n := div_le_div_of_nonneg_right ht.2 (Nat.cast_nonneg _)
        exact lt_of_le_of_lt h3 h2
      have hnΔt : (n : ℝ) * Δt = t := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')
      have htele := telescoping_identity S C hΔt_pos.le n
      rw [hnΔt] at htele
      have htele_u : ((C Δt) ^ n - S.op t) u =
          ∑ k ∈ Finset.range n,
            ((C Δt) ^ k * (C Δt - S.op Δt) * S.op (((n - 1 - k : ℕ) : ℝ) * Δt)) u := by
        simpa using congrArg (fun f : E →L[ℝ] E => f u) htele
      rw [htele_u]
      have hterm : ∀ k ∈ Finset.range n,
          ‖(((C Δt) ^ k * (C Δt - S.op Δt) * S.op (((n - 1 - k : ℕ) : ℝ) * Δt)) u)‖ ≤
            M * (ε₁ * Δt) := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hkΔt : (k : ℝ) * Δt ≤ T := by
          have : (k : ℝ) * Δt ≤ (n : ℝ) * Δt :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) hΔt_pos.le
          linarith [ht.2]
        have hs_mem : (((n - 1 - k : ℕ) : ℝ) * Δt) ∈ Set.Icc 0 T := by
          refine ⟨mul_nonneg (Nat.cast_nonneg _) hΔt_pos.le, ?_⟩
          have : ((n - 1 - k : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
          have : ((n - 1 - k : ℕ) : ℝ) * Δt ≤ (n : ℝ) * Δt :=
            mul_le_mul_of_nonneg_right this hΔt_pos.le
          linarith [ht.2]
        have hCk : ‖(C Δt) ^ k‖ ≤ M := hM k Δt hΔt_pos.le hkΔt
        have hcons_k : ‖(C Δt - S.op Δt) (S.op (((n - 1 - k : ℕ) : ℝ) * Δt) u)‖ ≤ ε₁ * Δt :=
          hδ Δt ⟨hΔt_pos, hΔt_le.le⟩ _ hs_mem
        calc ‖(((C Δt) ^ k * (C Δt - S.op Δt) * S.op (((n - 1 - k : ℕ) : ℝ) * Δt)) u)‖
            = ‖((C Δt) ^ k) ((C Δt - S.op Δt) (S.op (((n - 1 - k : ℕ) : ℝ) * Δt) u))‖ := rfl
          _ ≤ ‖(C Δt) ^ k‖ * ‖(C Δt - S.op Δt) (S.op (((n - 1 - k : ℕ) : ℝ) * Δt) u)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (ε₁ * Δt) := mul_le_mul hCk hcons_k (norm_nonneg _) hMnn
      calc ‖∑ k ∈ Finset.range n,
            ((C Δt) ^ k * (C Δt - S.op Δt) * S.op (((n - 1 - k : ℕ) : ℝ) * Δt)) u‖
          ≤ ∑ k ∈ Finset.range n,
              ‖((C Δt) ^ k * (C Δt - S.op Δt) * S.op (((n - 1 - k : ℕ) : ℝ) * Δt)) u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range n, M * (ε₁ * Δt) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * (M * (ε₁ * Δt)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = M * ε₁ * t := by
            rw [show (n : ℝ) * (M * (ε₁ * Δt)) = M * ε₁ * ((n : ℝ) * Δt) by ring, hnΔt]
        _ ≤ M * ε₁ * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hMnn hε₁.le)
        _ < (M + 1) * ε₁ * (T + 1) := by
            have h1 : M * ε₁ < (M + 1) * ε₁ := mul_lt_mul_of_pos_right (lt_add_one _) hε₁
            have h2 : M * ε₁ * T < (M + 1) * ε₁ * T := by
              rcases eq_or_lt_of_le hT.le with hT0 | hTpos
              · linarith
              · exact mul_lt_mul_of_pos_right h1 hTpos
            have h3 : (M + 1) * ε₁ * T < (M + 1) * ε₁ * (T + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
            exact lt_trans h2 h3
        _ = ε / 2 := by
            simp only [ε₁]
            have hM1 : M + 1 ≠ 0 := by linarith
            have hT1 : T + 1 ≠ 0 := by linarith
            field_simp
        _ < ε := half_lt_self hε
  -- Extend from `D` to all `u₀ : E` by density
  intro u₀ ε hε
  set δ_u : ℝ := ε / (2 * (M + K + 1))
  have hδ_u : 0 < δ_u := by positivity
  obtain ⟨u, hu_ball, huD⟩ := Metric.dense_iff.mp hD u₀ δ_u hδ_u
  have hu_dist : ‖u₀ - u‖ < δ_u := by
    simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hu_ball
  obtain ⟨N, hN⟩ := hconv_D u huD (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hn_pos t ht => ?_⟩
  have hCu : ‖((C (t / n)) ^ n - S.op t) u‖ < ε / 2 := hN n hn hn_pos t ht
  have hCn_norm : ‖(C (t / n)) ^ n‖ ≤ M :=
    hM n (t / n) (div_nonneg ht.1 (Nat.cast_nonneg _))
      (by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]; exact ht.2)
  have hSt_norm : ‖S.op t‖ ≤ K := hK t ht
  have hdiff_norm : ‖((C (t / n)) ^ n - S.op t) (u₀ - u)‖ ≤ (M + K) * ‖u₀ - u‖ := by
    calc ‖((C (t / n)) ^ n - S.op t) (u₀ - u)‖
        ≤ ‖(C (t / n)) ^ n - S.op t‖ * ‖u₀ - u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖(C (t / n)) ^ n‖ + ‖S.op t‖) * ‖u₀ - u‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (M + K) * ‖u₀ - u‖ :=
          mul_le_mul_of_nonneg_right (add_le_add hCn_norm hSt_norm) (norm_nonneg _)
  have hdiff_lt : ‖((C (t / n)) ^ n - S.op t) (u₀ - u)‖ < ε / 2 := by
    have h1 : (M + K) * ‖u₀ - u‖ < (M + K + 1) * δ_u := by
      have hle : (M + K) * ‖u₀ - u‖ ≤ (M + K + 1) * ‖u₀ - u‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      have hlt : (M + K + 1) * ‖u₀ - u‖ < (M + K + 1) * δ_u :=
        mul_lt_mul_of_pos_left hu_dist (by positivity)
      exact lt_of_le_of_lt hle hlt
    have h2 : (M + K + 1) * δ_u = ε / 2 := by
      simp only [δ_u]
      have hMK1 : M + K + 1 ≠ 0 := by linarith
      field_simp
    linarith
  calc ‖((C (t / n)) ^ n - S.op t) u₀‖
      = ‖((C (t / n)) ^ n - S.op t) (u₀ - u) + ((C (t / n)) ^ n - S.op t) u‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖((C (t / n)) ^ n - S.op t) (u₀ - u)‖ + ‖((C (t / n)) ^ n - S.op t) u‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_lt hCu
    _ = ε := add_halves ε

/-- **Lax–Richtmyer Equivalence Theorem**:
For a well-posed linear evolution semigroup `S` on `[0, T]` (`T > 0`) and a step-operator
family `C` that is single-step norm-bounded on `[0, T]` and consistent on a dense subset `D ⊆ E`,
the approximation scheme `C` is convergent if and only if it is Lax-stable:
`IsConvergent S C T ↔ IsLaxStable C T`. -/
theorem lax_richtmyer_equivalence {T : ℝ} (hT : 0 < T)
    (S : EvolutionSemigroup E T) (C : ℝ → E →L[ℝ] E) {D : Set E} (hD : Dense D)
    (hcons : IsConsistent S C T D)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ Δt ∈ Set.Icc 0 T, ‖C Δt‖ ≤ B) :
    IsConvergent S C T ↔ IsLaxStable C T :=
  ⟨convergent_implies_stable hT.le S C hB,
   stable_and_consistent_implies_convergent hT S C hD hcons⟩

end Equivalence

end LaxRichtmyer

end