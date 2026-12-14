module

public import Mathlib

/-!
# Sonnenschein-Mantel-Debreu Theorem (Debreu's Decomposition)

This file formalizes Debreu's (1974) decomposition theorem for excess demand functions:
every continuous excess demand function `z` on a compact subset `K` of the positive price
simplex `S^{n-1}_+ = {p : Fin n → ℝ | (∀ j, 0 < p j) ∧ ∑ j, p j = 1}` satisfying Walras's law
`∑ j, p j * z p j = 0` decomposes as a sum `∑ i : Fin n, f i p` of `n` individual excess
demand functions `f i`, each of which is continuous on `K`, satisfies Walras's law,
admits a uniform nonnegative individual demand `x i p = f i p + w i > 0` with constant
positive endowment `w i`, and satisfies the Weak Axiom of Revealed Preference (WARP) on `K`.

## Main Declarations

* `SonnenscheinMantelDebreu.InPositiveSimplex`: membership in the positive unit simplex.
* `SonnenscheinMantelDebreu.projBasis`: orthogonal projection of the `i`-th standard basis
  vector onto the hyperplane `{v | ∑ j, p j * v j = 0}`.
* `SonnenscheinMantelDebreu.projBasis_warp`: strict WARP for `projBasis` on `InPositiveSimplex`.
* `SonnenscheinMantelDebreu.debreu_decomposition`: Debreu's decomposition theorem on any
  compact `K ⊆ InPositiveSimplex`.
-/

@[expose] public section

namespace SonnenscheinMantelDebreu

open Filter Topology

/-- A price vector `p : Fin n → ℝ` lies in the positive unit simplex `S^{n-1}_+` if all
coordinates are strictly positive and sum to `1`. -/
def InPositiveSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 < p j) ∧ ∑ j : Fin n, p j = 1

/-- Orthogonal projection of the `i`-th standard basis vector `e_i` onto the budget
hyperplane `{v | ∑ j, p j * v j = 0}`:
`π_i(p) = e_i - (p_i / ∑ j, p_j²) • p`. -/
noncomputable def projBasis {n : ℕ} (i : Fin n) (p : Fin n → ℝ) : Fin n → ℝ :=
  Pi.single i (1 : ℝ) - (p i / ∑ j : Fin n, p j ^ 2) • p

lemma sum_sq_pos_of_inPositiveSimplex {n : ℕ} {p : Fin n → ℝ} (hp : InPositiveSimplex p) :
    0 < ∑ j : Fin n, p j ^ 2 := by
  have h_ne : ∃ j : Fin n, p j ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h_sum0 : ∑ j : Fin n, p j = 0 := Finset.sum_eq_zero fun j _ => h_all j
    linarith [hp.2]
  obtain ⟨j₀, hj₀⟩ := h_ne
  exact Finset.sum_pos' (fun j _ => sq_nonneg (p j))
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

lemma projBasis_walras {n : ℕ} (i : Fin n) {p : Fin n → ℝ} (hp : 0 < ∑ j : Fin n, p j ^ 2) :
    ∑ j : Fin n, p j * projBasis i p j = 0 := by
  simp only [projBasis, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_mul : ∑ j : Fin n, p j * (p i / (∑ k : Fin n, p k ^ 2) * p j) =
      (p i / (∑ k : Fin n, p k ^ 2)) * ∑ j : Fin n, p j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_mul, div_mul_cancel₀ _ hp.ne', sub_self]

lemma projBasis_continuousOn {n : ℕ} (i : Fin n) {K : Set (Fin n → ℝ)}
    (hK : ∀ p ∈ K, InPositiveSimplex p) :
    ContinuousOn (projBasis i) K := by
  have h_den : ∀ p ∈ K, (∑ j : Fin n, p j ^ 2) ≠ 0 := fun p hp =>
    (sum_sq_pos_of_inPositiveSimplex (hK p hp)).ne'
  refine continuousOn_pi.mpr fun j => ?_
  have h_eq : ∀ p : Fin n → ℝ, projBasis i p j =
      (if j = i then (1 : ℝ) else 0) - (p i / ∑ k : Fin n, p k ^ 2) * p j := by
    intro p
    simp [projBasis, Pi.single_apply]
  simp_rw [h_eq]
  refine ContinuousOn.sub continuousOn_const ?_
  refine ContinuousOn.mul ?_ (continuous_apply j).continuousOn
  exact ContinuousOn.div (continuous_apply i).continuousOn
    (by fun_prop : Continuous fun p : Fin n → ℝ => ∑ k : Fin n, p k ^ 2).continuousOn
    h_den

lemma sum_projBasis_mul {n : ℕ} {p v : Fin n → ℝ} (_hp : 0 < ∑ j : Fin n, p j ^ 2)
    (hv : ∑ j : Fin n, p j * v j = 0) :
    ∑ i : Fin n, v i • projBasis i p = v := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projBasis, Pi.sub_apply,
    Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h_zero : ∑ i : Fin n, v i * (p i / (∑ k : Fin n, p k ^ 2) * p j) = 0 := by
    have h_eq : ∀ i : Fin n, v i * (p i / (∑ k : Fin n, p k ^ 2) * p j) =
        (p j / ∑ k : Fin n, p k ^ 2) * (p i * v i) := fun i => by ring
    simp_rw [h_eq, ← Finset.mul_sum, hv, mul_zero]
  rw [h_zero, sub_zero]

lemma sum_self_smul_projBasis {n : ℕ} {p : Fin n → ℝ} (hp : 0 < ∑ j : Fin n, p j ^ 2) :
    ∑ i : Fin n, p i • projBasis i p = 0 := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projBasis, Pi.sub_apply,
    Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
  have h_eq : ∑ i : Fin n, p i * (p i / (∑ k : Fin n, p k ^ 2) * p j) = p j := by
    have h_fac : ∀ i : Fin n, p i * (p i / (∑ k : Fin n, p k ^ 2) * p j) =
        (p j / ∑ k : Fin n, p k ^ 2) * p i ^ 2 := fun i => by ring
    simp_rw [h_fac, ← Finset.mul_sum, div_mul_cancel₀ _ hp.ne']
  rw [h_eq, sub_self]

/-- Strict Weak Axiom of Revealed Preference (WARP) for `projBasis i` on the positive
unit simplex: for any distinct `p, q ∈ S^{n-1}_+`, if `⟨p, π_i(q)⟩ ≤ 0` then
`⟨q, π_i(p)⟩ > 0`. -/
theorem projBasis_warp {n : ℕ} (i : Fin n) {p q : Fin n → ℝ}
    (hp : InPositiveSimplex p) (hq : InPositiveSimplex q) (hpq : p ≠ q)
    (h_rev : ∑ j : Fin n, p j * projBasis i q j ≤ 0) :
    0 < ∑ j : Fin n, q j * projBasis i p j := by
  have hp2 : 0 < ∑ j : Fin n, p j ^ 2 := sum_sq_pos_of_inPositiveSimplex hp
  have hq2 : 0 < ∑ j : Fin n, q j ^ 2 := sum_sq_pos_of_inPositiveSimplex hq
  have hpq_dot : 0 ≤ ∑ j : Fin n, p j * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j).le (hq.1 j).le
  have h_rev' : p i * ∑ j : Fin n, q j ^ 2 ≤ q i * ∑ j : Fin n, p j * q j := by
    have h_id : ∑ j : Fin n, p j * projBasis i q j =
        p i - (q i / ∑ k : Fin n, q k ^ 2) * ∑ j : Fin n, p j * q j := by
      simp only [projBasis, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h_id, sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hq2] at h_rev
    exact h_rev
  -- Strict Cauchy-Schwarz inequality for distinct vectors in the unit simplex
  have h_cs_strict : (∑ j : Fin n, p j * q j) ^ 2 <
      (∑ j : Fin n, p j ^ 2) * (∑ j : Fin n, q j ^ 2) := by
    have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) p q
    refine lt_of_le_of_ne h_cs ?_
    intro h_eq
    have h_diff_sum : ∑ j : Fin n, (p j * (∑ k : Fin n, p k * q k) -
        q j * (∑ k : Fin n, p k ^ 2)) ^ 2 = 0 := by
      have h_exp : ∀ j : Fin n,
          (p j * (∑ k : Fin n, p k * q k) - q j * (∑ k : Fin n, p k ^ 2)) ^ 2 =
          p j ^ 2 * (∑ k : Fin n, p k * q k) ^ 2 -
          2 * (p j * q j) * (∑ k : Fin n, p k * q k) * (∑ k : Fin n, p k ^ 2) +
          q j ^ 2 * (∑ k : Fin n, p k ^ 2) ^ 2 := fun j => by ring
      simp_rw [h_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      nlinarith
    have h_all_zero : ∀ j : Fin n,
        p j * (∑ k : Fin n, p k * q k) = q j * (∑ k : Fin n, p k ^ 2) := by
      intro j
      have h_sq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp h_diff_sum j
        (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h_sq0)
    have h_sum_eq : ∑ j : Fin n, p j * (∑ k : Fin n, p k * q k) =
        ∑ j : Fin n, q j * (∑ k : Fin n, p k ^ 2) :=
      Finset.sum_congr rfl fun j _ => h_all_zero j
    rw [← Finset.sum_mul, ← Finset.sum_mul, hp.2, hq.2, one_mul, one_mul] at h_sum_eq
    apply hpq
    ext j
    have hj := h_all_zero j
    rw [h_sum_eq] at hj
    exact mul_right_cancel₀ hp2.ne' hj
  have h_num_pos : 0 < q i * ((∑ j : Fin n, p j ^ 2) * (∑ j : Fin n, q j ^ 2)) -
      p i * (∑ j : Fin n, q j ^ 2) * (∑ j : Fin n, p j * q j) := by
    have h1 : p i * (∑ j : Fin n, q j ^ 2) * (∑ j : Fin n, p j * q j) ≤
        (q i * ∑ j : Fin n, p j * q j) * (∑ j : Fin n, p j * q j) :=
      mul_le_mul_of_nonneg_right h_rev' hpq_dot
    have h2 : q i * (∑ j : Fin n, p j * q j) ^ 2 <
        q i * ((∑ j : Fin n, p j ^ 2) * (∑ j : Fin n, q j ^ 2)) :=
      mul_lt_mul_of_pos_left h_cs_strict (hq.1 i)
    linarith
  have h_id_q : ∑ j : Fin n, q j * projBasis i p j =
      (q i * ((∑ j : Fin n, p j ^ 2) * (∑ j : Fin n, q j ^ 2)) -
        p i * (∑ j : Fin n, q j ^ 2) * (∑ j : Fin n, p j * q j)) /
        ((∑ j : Fin n, p j ^ 2) * (∑ j : Fin n, q j ^ 2)) := by
    simp only [projBasis, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h_mul : ∑ j : Fin n, q j * (p i / (∑ k : Fin n, p k ^ 2) * p j) =
        (p i / (∑ k : Fin n, p k ^ 2)) * ∑ j : Fin n, p j * q j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h_mul]
    field_simp [hp2.ne', hq2.ne']
  rw [h_id_q]
  exact div_pos h_num_pos (mul_pos hp2 hq2)

/-- **Sonnenschein-Mantel-Debreu Theorem (Debreu's Decomposition)**:
Given any compact subset `K` of the positive unit simplex `S^{n-1}_+` and any continuous
excess demand function `z : (Fin n → ℝ) → (Fin n → ℝ)` on `K` satisfying Walras's law
`∑ j, p j * z p j = 0`, there exist `n` individual excess demand functions
`f : Fin n → (Fin n → ℝ) → (Fin n → ℝ)` and `n` strictly positive constant endowments
`w : Fin n → Fin n → ℝ` such that on `K`:
1. **Decomposition**: `∑ i, f i p = z p` for all `p ∈ K`.
2. **Continuity**: each `f i` is continuous on `K`.
3. **Walras's law**: `∑ j, p j * f i p j = 0` for all `p ∈ K` and `i : Fin n`.
4. **Nonnegative individual demand**: `0 < f i p j + w i j` for all `p ∈ K` and `i, j : Fin n`.
5. **WARP**: for all `i : Fin n` and distinct `p, q ∈ K`, if `∑ j, p j * f i q j ≤ 0`
   (equivalently `⟨p, x_i(q)⟩ ≤ ⟨p, w_i⟩`), then `0 < ∑ j, q j * f i p j`
   (equivalently `⟨q, x_i(p)⟩ > ⟨q, w_i⟩`). -/
theorem debreu_decomposition {n : ℕ} {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    (hK_pos : ∀ p ∈ K, InPositiveSimplex p)
    {z : (Fin n → ℝ) → (Fin n → ℝ)} (hz_cont : ContinuousOn z K)
    (hz_walras : ∀ p ∈ K, ∑ j : Fin n, p j * z p j = 0) :
    ∃ (f : Fin n → (Fin n → ℝ) → (Fin n → ℝ)) (w : Fin n → Fin n → ℝ),
      (∀ i j, 0 < w i j) ∧
      (∀ p ∈ K, ∑ i : Fin n, f i p = z p) ∧
      (∀ i : Fin n, ContinuousOn (f i) K) ∧
      (∀ i : Fin n, ∀ p ∈ K, ∑ j : Fin n, p j * f i p j = 0) ∧
      (∀ i : Fin n, ∀ p ∈ K, ∀ j : Fin n, 0 < f i p j + w i j) ∧
      (∀ i : Fin n, ∀ p ∈ K, ∀ q ∈ K, p ≠ q →
        ∑ j : Fin n, p j * f i q j ≤ 0 → 0 < ∑ j : Fin n, q j * f i p j) := by
  -- Step 1: Choose `c > 0` large enough so `z p i + c * p i > 0` for all `p ∈ K` and `i`.
  have h_coeff : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ i : Fin n, 0 < z p i + c * p i := by
    by_cases hK_ne : K.Nonempty
    · have h_each : ∀ i : Fin n, ∃ cᵢ : ℝ, ∀ p ∈ K, 0 < z p i + cᵢ * p i := by
        intro i
        have h_cont_ratio : ContinuousOn (fun p : Fin n → ℝ => z p i / p i) K :=
          ((continuous_apply i).comp_continuousOn hz_cont).div
            (continuous_apply i).continuousOn (fun p hp => ((hK_pos p hp).1 i).ne')
        obtain ⟨B, hB⟩ := hK_comp.bddBelow_image h_cont_ratio
        refine ⟨max (-B) 0 + 1, fun p hp => ?_⟩
        have h_le : B ≤ z p i / p i := hB ⟨p, hp, rfl⟩
        have h_pi : 0 < p i := (hK_pos p hp).1 i
        have h_c_gt : -(z p i / p i) < max (-B) 0 + 1 := by linarith [le_max_left (-B) 0]
        calc 0 < (z p i / p i + (max (-B) 0 + 1)) * p i :=
              mul_pos (by linarith) h_pi
          _ = z p i + (max (-B) 0 + 1) * p i := by
              rw [add_mul, div_mul_cancel₀ _ h_pi.ne']
      choose cᵢ hcᵢ using h_each
      let c : ℝ := 1 + ∑ i : Fin n, max (cᵢ i) 0
      refine ⟨c, by
        have h_sum_nn : 0 ≤ ∑ i : Fin n, max (cᵢ i) 0 :=
          Finset.sum_nonneg fun i _ => le_max_right _ _
        linarith, fun p hp i => ?_⟩
      have h_ci_le : cᵢ i ≤ c := by
        have h_mem : max (cᵢ i) 0 ≤ ∑ k : Fin n, max (cᵢ k) 0 :=
          Finset.single_le_sum (fun k _ => le_max_right (cᵢ k) 0) (Finset.mem_univ i)
        linarith [le_max_left (cᵢ i) 0]
      have h_pi_pos : 0 < p i := (hK_pos p hp).1 i
      calc 0 < z p i + cᵢ i * p i := hcᵢ i p hp
        _ ≤ z p i + c * p i := add_le_add_right (mul_le_mul_of_nonneg_right h_ci_le h_pi_pos.le) _
    · refine ⟨1, one_pos, fun p hp => False.elim (hK_ne ⟨p, hp⟩)⟩
  obtain ⟨c, _, hc_pos⟩ := h_coeff
  let f : Fin n → (Fin n → ℝ) → (Fin n → ℝ) := fun i p =>
    (z p i + c * p i) • projBasis i p
  have hf_sum : ∀ p ∈ K, ∑ i : Fin n, f i p = z p := by
    intro p hp
    have hp2 : 0 < ∑ j : Fin n, p j ^ 2 := sum_sq_pos_of_inPositiveSimplex (hK_pos p hp)
    dsimp [f]
    simp_rw [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum,
      sum_self_smul_projBasis hp2, smul_zero, add_zero]
    exact sum_projBasis_mul hp2 (hz_walras p hp)
  have hf_cont : ∀ i : Fin n, ContinuousOn (f i) K := by
    intro i
    have h_coeff_cont : ContinuousOn (fun p : Fin n → ℝ => z p i + c * p i) K :=
      ((continuous_apply i).comp_continuousOn hz_cont).add
        (continuousOn_const.mul (continuous_apply i).continuousOn)
    exact h_coeff_cont.smul (projBasis_continuousOn i hK_pos)
  have hf_walras : ∀ i : Fin n, ∀ p ∈ K, ∑ j : Fin n, p j * f i p j = 0 := by
    intro i p hp
    have hp2 : 0 < ∑ j : Fin n, p j ^ 2 := sum_sq_pos_of_inPositiveSimplex (hK_pos p hp)
    have h_eq : ∀ j : Fin n, p j * f i p j = (z p i + c * p i) * (p j * projBasis i p j) := by
      intro j
      dsimp [f]
      ring
    simp_rw [h_eq, ← Finset.mul_sum, projBasis_walras i hp2, mul_zero]
  have hw_exists : ∀ i j : Fin n, ∃ wᵢⱼ : ℝ, 0 < wᵢⱼ ∧ ∀ p ∈ K, 0 < f i p j + wᵢⱼ := by
    intro i j
    have h_cont_ij : ContinuousOn (fun p : Fin n → ℝ => f i p j) K :=
      (continuous_apply j).comp_continuousOn (hf_cont i)
    obtain ⟨B, hB⟩ := hK_comp.bddBelow_image h_cont_ij
    refine ⟨max (-B) 0 + 1, by linarith [le_max_right (-B) 0], fun p hp => ?_⟩
    have h_le : B ≤ f i p j := hB ⟨p, hp, rfl⟩
    linarith [le_max_left (-B) 0]
  choose w hw_pos hw_add using hw_exists
  refine ⟨f, w, hw_pos, hf_sum, hf_cont, hf_walras, fun i p hp j => hw_add i j p hp, ?_⟩
  intro i p hp q hq hpq h_rev
  have h_q_pos : 0 < z q i + c * q i := hc_pos q hq i
  have h_p_pos : 0 < z p i + c * p i := hc_pos p hp i
  have h_rev_proj : ∑ j : Fin n, p j * projBasis i q j ≤ 0 := by
    have h_eq : ∑ j : Fin n, p j * f i q j =
        (z q i + c * q i) * ∑ j : Fin n, p j * projBasis i q j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      ring
    rw [h_eq] at h_rev
    exact nonpos_of_mul_nonpos_right h_rev h_q_pos
  have h_warp_proj := projBasis_warp i (hK_pos p hp) (hK_pos q hq) hpq h_rev_proj
  have h_eq_q : ∑ j : Fin n, q j * f i p j =
      (z p i + c * p i) * ∑ j : Fin n, q j * projBasis i p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]
    ring
  rw [h_eq_q]
  exact mul_pos h_p_pos h_warp_proj

end SonnenscheinMantelDebreu
