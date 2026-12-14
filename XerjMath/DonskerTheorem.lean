module

public import Mathlib

/-!
# Donsker's Theorem (Invariance Principle)

This file formalizes the core ingredients of Donsker's invariance principle for i.i.d.
mean-zero, unit-variance random variables `X : ℕ → Ω → ℝ` with finite fourth moment:
1. **Scaled random walk process** `scaledWalk X n`: the continuous piecewise-linear
   interpolation of `k / n ↦ (∑_{i < k} X_i) / √n` on `[0, 1]`.
2. **Fourth-moment tightness (Kolmogorov-Chentsov / Billingsley bound)**:
   `∫ ω, (scaledWalk X n t ω - scaledWalk X n s ω)^4 ∂P ≤ (μ₄ + 3) * (t - s)^2`
   for all `0 ≤ s ≤ t ≤ 1` and all `n ≥ 1`, where `μ₄ = ∫ ω, X 0 ω ^ 4 ∂P`.
3. **Finite-dimensional convergence (characteristic functions)**:
   for any partition `0 ≤ t_0 < t_1 < ... < t_d ≤ 1` and any `u : Fin d → ℝ`,
   the characteristic function of the increment vector
   `(scaledWalk X n t_{j+1} - scaledWalk X n t_j)_{j < d}` converges as `n → ∞` to
   `exp (-(1/2) * ∑ j, u j ^ 2 * (t_{j+1} - t_j))`, the characteristic function of
   independent Gaussian increments `N(0, t_{j+1} - t_j)`.

## Main Declarations

* `DonskerTheorem.hatWeight`: the piecewise-linear hat weight `max 0 (min 1 (t * n - k))`.
* `DonskerTheorem.scaledWalk`: the continuous scaled random walk `W_n(t)`.
* `DonskerTheorem.scaledWalk_fourth_moment_bound`: fourth-moment tightness inequality
  `E[(W_n(t) - W_n(s))^4] ≤ (μ₄ + 3) * (t - s)^2`.
* `DonskerTheorem.scaledWalk_fidi_charFun_tendsto`: finite-dimensional characteristic
  function convergence to independent Brownian motion increments.
-/

@[expose] public section

namespace DonskerTheorem

open Filter MeasureTheory ProbabilityTheory Topology

/-- Piecewise-linear weight `w_k(t) = max 0 (min 1 (t * n - k))` for `t ∈ [0, 1]` and `k : ℕ`. -/
noncomputable def hatWeight (n k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (t * (n : ℝ) - (k : ℝ)))

lemma hatWeight_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ hatWeight n k t :=
  le_max_left 0 _

lemma hatWeight_le_one (n k : ℕ) (t : ℝ) : hatWeight n k t ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma hatWeight_mono (n k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    hatWeight n k s ≤ hatWeight n k t := by
  refine max_le_max_left 0 (min_le_min_left 1 ?_)
  linarith [mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma sum_hatWeight (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hun : u ≤ n) :
    ∑ k : Fin n, max 0 (min 1 (u - (k : ℝ))) = u := by
  induction n generalizing u with
  | zero =>
    have hu_eq : u = 0 := le_antisymm (by simpa using hun) hu0
    simp [hu_eq]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hu_le : u ≤ n
    · have h_last : max 0 (min 1 (u - (n : ℝ))) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [Fin.val_last, h_last, add_zero]
      exact ih hu0 hu_le
    · have hn_lt : (n : ℝ) < u := lt_of_not_ge hu_le
      have h_first : ∀ j : Fin n, max 0 (min 1 (u - ((j.castSucc : Fin (n + 1)) : ℝ))) = 1 := by
        intro j
        have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
        rw [Fin.val_castSucc, min_eq_left (by linarith), max_eq_right (by norm_num)]
      have h_last : max 0 (min 1 (u - (n : ℝ))) = u - (n : ℝ) := by
        have hun' : u ≤ (n : ℝ) + 1 := by simpa using hun
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      simp_rw [h_first]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Fin.val_last, h_last]
      ring

lemma sum_hatWeight_diff (n : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    ∑ k : Fin n, (hatWeight n k t - hatWeight n k s) = (t - s) * (n : ℝ) := by
  simp only [hatWeight, Finset.sum_sub_distrib]
  have hs_n : s * (n : ℝ) ≤ (n : ℝ) := by
    calc s * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (hst.trans ht1) (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  have ht_n : t * (n : ℝ) ≤ (n : ℝ) := by
    calc t * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  rw [sum_hatWeight n (mul_nonneg (hs0.trans hst) (Nat.cast_nonneg n)) ht_n,
    sum_hatWeight n (mul_nonneg hs0 (Nat.cast_nonneg n)) hs_n]
  ring

/-- The continuous piecewise-linear scaled random walk `W_n(t)` on `[0, 1]`:
at grid points `t = j / n` (`j ≤ n`), `W_n(j / n) = (∑_{k < j} X_k) / √n`. -/
noncomputable def scaledWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (∑ k : Fin n, hatWeight n k t * X k ω) / Real.sqrt n

lemma scaledWalk_continuous {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Continuous (fun t : ℝ => scaledWalk X n t ω) := by
  unfold scaledWalk hatWeight
  fun_prop

lemma scaledWalk_grid {Ω : Type*} (X : ℕ → Ω → ℝ) (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) (ω : Ω) :
    scaledWalk X n ((j : ℝ) / (n : ℝ)) ω = (∑ k ∈ Finset.range j, X k ω) / Real.sqrt n := by
  unfold scaledWalk hatWeight
  congr 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_val : ∀ k : Fin n, max 0 (min 1 ((j : ℝ) / (n : ℝ) * (n : ℝ) - (k : ℝ))) =
      if (k : ℕ) < j then (1 : ℝ) else 0 := by
    intro k
    rw [div_mul_cancel₀ _ hn_pos.ne']
    split_ifs with hkj
    · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hkj
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  simp_rw [h_val, ite_mul, one_mul, zero_mul]
  have h_aux : ∀ m ≤ n, ∑ k : Fin n, (if (k : ℕ) < m then X k ω else 0) =
      ∑ k ∈ Finset.range m, X k ω := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have hm_lt : m < n := hm
      let k₀ : Fin n := ⟨m, hm_lt⟩
      have h_split : ∀ k : Fin n,
          (if (k : ℕ) < m + 1 then X k ω else 0) =
          (if (k : ℕ) < m then X k ω else 0) + (if k = k₀ then X k ω else 0) := by
        intro k
        by_cases hk : (k : ℕ) < m
        · have hk_ne : k ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl m hk
          simp [hk, hk.trans (Nat.lt_succ_self m), hk_ne]
        · by_cases hk_eq : k = k₀
          · subst hk_eq; simp [k₀]
          · have : ¬ (k : ℕ) < m + 1 := by
              intro h
              have : (k : ℕ) = m := by omega
              exact hk_eq (Fin.ext this)
            simp [hk, hk_eq, this]
      simp_rw [h_split, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ k₀]
      simp [k₀]
  exact h_aux j hj

/-- Fourth-moment identity for independent mean-zero random variables:
`E[(∑ k ∈ s, Y k)⁴] = ∑ k ∈ s, E[Y k ^ 4] + 3 * ∑ k ∈ s, ∑ l ∈ s with l ≠ k, E[Y k ^ 2] * E[Y l ^ 2]`.
We prove the upper bound `E[(∑ k : Fin n, a k * X k)⁴] ≤ μ₄ * ∑ k, a k ^ 4 + 3 * (∑ k, a k ^ 2) ^ 2`
for i.i.d. mean-zero unit-variance `X` with `E[X₀^4] = μ₄`. -/
lemma fourth_moment_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ k, Measurable (X k))
    (h_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (h_mean : ∫ ω, X 0 ω ∂P = 0) (h_var : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    (h_int4 : Integrable (fun ω => X 0 ω ^ 4) P)
    (n : ℕ) (a : Fin n → ℝ) :
    ∫ ω, (∑ k : Fin n, a k * X k ω) ^ 4 ∂P ≤
      (∫ ω, X 0 ω ^ 4 ∂P) * ∑ k : Fin n, a k ^ 4 +
        3 * (∑ k : Fin n, a k ^ 2) ^ 2 := by
  have h_int_p : ∀ (p : ℕ) (hp : p ≤ 4) (k : Fin n), Integrable (fun ω => X k ω ^ p) P := by
    intro p hp k
    have h_int4_k : Integrable (fun ω => X k ω ^ 4) P := by
      have h_id4 : IdentDistrib (fun ω => X k ω ^ 4) (fun ω => X 0 ω ^ 4) P P :=
        (h_ident k).comp (by fun_prop : Measurable fun x : ℝ => x ^ 4)
      exact h_id4.integrable_iff.mpr h_int4
    refine (h_int4_k.add (integrable_const (1 : ℝ))).mono'
      ((h_meas k).pow_const p).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h_pow4_nonneg : 0 ≤ X k ω ^ 4 := by
      have : X k ω ^ 4 = (X k ω ^ 2) ^ 2 := by ring
      rw [this]; positivity
    simp only [Real.norm_eq_abs, abs_pow, Pi.add_apply]
    rcases le_or_gt |X k ω| 1 with h1 | h1
    · calc |X k ω| ^ p ≤ 1 ^ p := pow_le_pow_left₀ (abs_nonneg _) h1 p
        _ = 1 := one_pow p
        _ ≤ X k ω ^ 4 + 1 := le_add_of_nonneg_left (by positivity)
    · have h4 : |X k ω| ^ p ≤ |X k ω| ^ 4 := pow_le_pow_right₀ h1.le hp
      have h_eq : |X k ω| ^ 4 = X k ω ^ 4 := by
        calc |X k ω| ^ 4 = (|X k ω| ^ 2) ^ 2 := by ring
          _ = (X k ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = X k ω ^ 4 := by ring
      linarith
  have h_mean_k : ∀ k : Fin n, ∫ ω, X k ω ∂P = 0 := fun k => by
    rw [(h_ident k).integral_eq, h_mean]
  have h_var_k : ∀ k : Fin n, ∫ ω, X k ω ^ 2 ∂P = 1 := fun k => by
    have h_id2 : IdentDistrib (fun ω => X k ω ^ 2) (fun ω => X 0 ω ^ 2) P P :=
      (h_ident k).comp (by fun_prop : Measurable fun x : ℝ => x ^ 2)
    rw [h_id2.integral_eq, h_var]
  have h_ind_step : ∀ (s : Finset (Fin n)),
      (∀ p ≤ 4, Integrable (fun ω => (∑ k ∈ s, a k * X k ω) ^ p) P) ∧
      (∫ ω, (∑ k ∈ s, a k * X k ω) ∂P = 0) ∧
      (∫ ω, (∑ k ∈ s, a k * X k ω) ^ 2 ∂P = ∑ k ∈ s, a k ^ 2) ∧
      (∫ ω, (∑ k ∈ s, a k * X k ω) ^ 4 ∂P ≤
        (∫ ω, X 0 ω ^ 4 ∂P) * ∑ k ∈ s, a k ^ 4 + 3 * (∑ k ∈ s, a k ^ 2) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun p hp => ?_, by simp, by simp, ?_⟩
      · simp
      · simp
    | @insert j s hj ih =>
      rcases ih with ⟨ih_int, ih_mean, ih_var, ih_four⟩
      set Y : Ω → ℝ := fun ω => a j * X j ω
      set S : Ω → ℝ := fun ω => ∑ k ∈ s, a k * X k ω
      have hY_meas : Measurable Y := measurable_const.mul (h_meas j)
      have hS_meas : Measurable S :=
        Finset.measurable_sum s fun k _ => measurable_const.mul (h_meas k)
      have hY_int : ∀ p ≤ 4, Integrable (fun ω => Y ω ^ p) P := fun p hp => by
        have : (fun ω => Y ω ^ p) = (fun ω => a j ^ p * X j ω ^ p) := by
          ext ω; simp [Y, mul_pow]
        rw [this]
        exact (h_int_p p hp j).const_mul _
      let S_set : Finset ℕ := {(j : ℕ)}
      let T_set : Finset ℕ := s.image Fin.val
      have h_disj : Disjoint S_set T_set := by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨k, hk, hkj⟩
        exact hj (Fin.ext hkj ▸ hk)
      have h_indep_fin : IndepFun (fun ω (i : S_set) => X i ω)
          (fun ω (i : T_set) => X i ω) P :=
        h_indep.indepFun_finset _ _ h_disj h_meas
      have h_indep_YS : ∀ (p q : ℕ),
          IndepFun (fun ω => Y ω ^ p) (fun ω => S ω ^ q) P := by
        intro p q
        let φ : (S_set → ℝ) → ℝ :=
          fun g => (a j * g ⟨j, Finset.mem_singleton_self _⟩) ^ p
        let ψ : (T_set → ℝ) → ℝ :=
          fun g => (∑ k ∈ s.attach, a k.1 * g ⟨k.1, Finset.mem_image_of_mem _ k.2⟩) ^ q
        have hφ : Measurable φ := by fun_prop
        have hψ : Measurable ψ := by
          apply Measurable.pow_const
          exact Finset.measurable_sum _ fun k _ =>
            measurable_const.mul (measurable_pi_apply _)
        have h_eq1 : (fun ω => Y ω ^ p) =
            φ ∘ (fun ω (i : S_set) => X i ω) := rfl
        have h_eq2 : (fun ω => S ω ^ q) =
            ψ ∘ (fun ω (i : T_set) => X i ω) := by
          ext ω
          simp only [ψ, Function.comp_apply]
          congr 1
          dsimp only [S]
          rw [← Finset.sum_attach (s := s) (f := fun k => a k * X k ω)]
        rw [h_eq1, h_eq2]
        exact h_indep_fin.comp hφ hψ
      have h_prod_int : ∀ p q, p ≤ 4 → q ≤ 4 →
          Integrable (fun ω => Y ω ^ p * S ω ^ q) P := fun p q hp hq =>
        (h_indep_YS p q).integrable_mul (hY_int p hp) (ih_int q hq)
      have h_prod_integral : ∀ p q, p ≤ 4 → q ≤ 4 →
          ∫ ω, Y ω ^ p * S ω ^ q ∂P = (∫ ω, Y ω ^ p ∂P) * ∫ ω, S ω ^ q ∂P :=
        fun p q hp hq =>
          (h_indep_YS p q).integral_fun_mul_eq_mul_integral
            (hY_meas.pow_const p).aestronglyMeasurable
            (hS_meas.pow_const q).aestronglyMeasurable
      have hY_mean : ∫ ω, Y ω ∂P = 0 := by
        simp [Y, integral_const_mul, h_mean_k j]
      have hY_var : ∫ ω, Y ω ^ 2 ∂P = a j ^ 2 := by
        have : (fun ω => Y ω ^ 2) = fun ω => a j ^ 2 * X j ω ^ 2 := by
          ext ω; simp [Y, mul_pow]
        rw [this, integral_const_mul, h_var_k j, mul_one]
      have hY_four : ∫ ω, Y ω ^ 4 ∂P = (∫ ω, X 0 ω ^ 4 ∂P) * a j ^ 4 := by
        have h_id4 : IdentDistrib (fun ω => X j ω ^ 4) (fun ω => X 0 ω ^ 4) P P :=
          (h_ident j).comp (by fun_prop : Measurable fun x : ℝ => x ^ 4)
        have : (fun ω => Y ω ^ 4) = fun ω => a j ^ 4 * X j ω ^ 4 := by
          ext ω; simp [Y, mul_pow]
        rw [this, integral_const_mul, h_id4.integral_eq, mul_comm]
      have h_sum_eq : ∀ ω, ∑ k ∈ insert j s, a k * X k ω = Y ω + S ω :=
        fun ω => Finset.sum_insert hj
      have h_int_ins : ∀ p ≤ 4, Integrable (fun ω => (Y ω + S ω) ^ p) P := by
        intro p hp
        have h_binom : (fun ω => (Y ω + S ω) ^ p) =
            fun ω => ∑ m ∈ Finset.range (p + 1),
              (p.choose m : ℝ) * (Y ω ^ m * S ω ^ (p - m)) := by
          ext ω
          rw [add_pow]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
        rw [h_binom]
        have h_sum_int : ∀ (t : Finset ℕ) (g : ℕ → Ω → ℝ),
            (∀ m ∈ t, Integrable (g m) P) → Integrable (fun ω => ∑ m ∈ t, g m ω) P := by
          intro t g hg
          induction t using Finset.induction_on with
          | empty => simp
          | @insert m t hmt iht =>
            simp_rw [Finset.sum_insert hmt]
            exact (hg m (Finset.mem_insert_self m t)).add
              (iht fun r hr => hg r (Finset.mem_insert_of_mem hr))
        refine h_sum_int _ _ fun m hm => ?_
        have hm_le : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ((h_prod_int m (p - m) (hm_le.trans hp) (Nat.sub_le_of_le_add (by omega))).const_mul _)
      refine ⟨fun p hp => by simpa [h_sum_eq] using h_int_ins p hp, ?_, ?_, ?_⟩
      · simp_rw [h_sum_eq]
        rw [integral_add (by simpa using hY_int 1 (by omega)) (by simpa using ih_int 1 (by omega)),
          hY_mean, ih_mean, add_zero]
      · simp_rw [h_sum_eq]
        have h_sq : (fun ω => (Y ω + S ω) ^ 2) =
            fun ω => Y ω ^ 2 + (2 * (Y ω * S ω) + S ω ^ 2) := by
          ext ω; ring
        have h_prod11 : Integrable (fun ω => Y ω * S ω) P := by
          simpa using h_prod_int 1 1 (by omega) (by omega)
        have h_sq_int : Integrable (fun ω => 2 * (Y ω * S ω) + S ω ^ 2) P :=
          (h_prod11.const_mul 2).add (ih_int 2 (by omega))
        have h_prod11_int : ∫ ω, Y ω * S ω ∂P = (∫ ω, Y ω ∂P) * ∫ ω, S ω ∂P := by
          simpa using h_prod_integral 1 1 (by omega) (by omega)
        rw [h_sq, integral_add (hY_int 2 (by omega)) h_sq_int,
          integral_add (h_prod11.const_mul 2) (ih_int 2 (by omega)),
          integral_const_mul, h_prod11_int,
          hY_mean, ih_mean, mul_zero, mul_zero, zero_add, hY_var, ih_var,
          Finset.sum_insert hj]
      · simp_rw [h_sum_eq]
        have h_p4 : (fun ω => (Y ω + S ω) ^ 4) =
            fun ω => Y ω ^ 4 + (4 * (Y ω ^ 3 * S ω) +
              (6 * (Y ω ^ 2 * S ω ^ 2) + (4 * (Y ω * S ω ^ 3) + S ω ^ 4))) := by
          ext ω; ring
        have hi4 : Integrable (fun ω => Y ω ^ 4) P := hY_int 4 le_rfl
        have hi31 : Integrable (fun ω => 4 * (Y ω ^ 3 * S ω)) P := by
          simpa using (h_prod_int 3 1 (by omega) (by omega)).const_mul 4
        have hi22 : Integrable (fun ω => 6 * (Y ω ^ 2 * S ω ^ 2)) P :=
          (h_prod_int 2 2 (by omega) (by omega)).const_mul 6
        have hi13 : Integrable (fun ω => 4 * (Y ω * S ω ^ 3)) P := by
          simpa using (h_prod_int 1 3 (by omega) (by omega)).const_mul 4
        have hi04 : Integrable (fun ω => S ω ^ 4) P := ih_int 4 le_rfl
        have hi_13_04 : Integrable (fun ω => 4 * (Y ω * S ω ^ 3) + S ω ^ 4) P := hi13.add hi04
        have hi_22_04 : Integrable (fun ω => 6 * (Y ω ^ 2 * S ω ^ 2) +
            (4 * (Y ω * S ω ^ 3) + S ω ^ 4)) P := hi22.add hi_13_04
        have hi_31_04 : Integrable (fun ω => 4 * (Y ω ^ 3 * S ω) +
            (6 * (Y ω ^ 2 * S ω ^ 2) + (4 * (Y ω * S ω ^ 3) + S ω ^ 4))) P := hi31.add hi_22_04
        rw [h_p4, integral_add hi4 hi_31_04, integral_add hi31 hi_22_04,
          integral_add hi22 hi_13_04, integral_add hi13 hi04]
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
        have h31 : ∫ ω, Y ω ^ 3 * S ω ∂P = 0 := by
          simpa [pow_one] using h_prod_integral 3 1 (by omega) (by omega) |>.trans
            (by simp [pow_one, ih_mean])
        have h13 : ∫ ω, Y ω * S ω ^ 3 ∂P = 0 := by
          simpa [pow_one] using h_prod_integral 1 3 (by omega) (by omega) |>.trans
            (by simp [pow_one, hY_mean])
        have h22 : ∫ ω, Y ω ^ 2 * S ω ^ 2 ∂P = a j ^ 2 * ∑ k ∈ s, a k ^ 2 := by
          rw [h_prod_integral 2 2 (by omega) (by omega), hY_var, ih_var]
        rw [h31, h13, h22, hY_four, Finset.sum_insert hj, Finset.sum_insert hj]
        nlinarith [sq_nonneg (a j ^ 2), ih_four]
  simpa using (h_ind_step Finset.univ).2.2.2

/-- Fourth-moment tightness bound (Billingsley / Kolmogorov-Chentsov) for the linearly
interpolated scaled random walk on `[0, 1]`: for all `0 ≤ s ≤ t ≤ 1` and `n ≥ 1`,
`E[(W_n(t) - W_n(s))^4] ≤ (E[X₀^4] + 3) * (t - s)^2`. -/
theorem scaledWalk_fourth_moment_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ k, Measurable (X k))
    (h_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (h_mean : ∫ ω, X 0 ω ∂P = 0) (h_var : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    (h_int4 : Integrable (fun ω => X 0 ω ^ 4) P)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∫ ω, (scaledWalk X n t ω - scaledWalk X n s ω) ^ 4 ∂P ≤
      (∫ ω, X 0 ω ^ 4 ∂P + 3) * (t - s) ^ 2 := by
  let a : Fin n → ℝ := fun k => hatWeight n k t - hatWeight n k s
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => sub_nonneg.mpr (hatWeight_mono n k hst)
  have ha_le_one : ∀ k, a k ≤ 1 := fun k => by
    dsimp [a]
    linarith [hatWeight_le_one n k t, hatWeight_nonneg n k s]
  have h_sum_a : ∑ k : Fin n, a k = (t - s) * n := by
    simp only [a, sum_hatWeight_diff n hs hst ht]
  have h_sum_sq : ∑ k : Fin n, a k ^ 2 ≤ (t - s) * n := by
    calc ∑ k : Fin n, a k ^ 2
        ≤ ∑ k : Fin n, a k := Finset.sum_le_sum fun k _ => by
          have hk0 : 0 ≤ a k := ha_nonneg k
          have hk1 : a k ≤ 1 := ha_le_one k
          nlinarith
      _ = (t - s) * n := h_sum_a
  have h_sum_four : ∑ k : Fin n, a k ^ 4 ≤ (t - s) ^ 2 * n ^ 2 := by
    by_cases h_small : (t - s) * n ≤ 1
    · have h_le_sq : ∑ k : Fin n, a k ^ 4 ≤ (∑ k : Fin n, a k) ^ 4 := by
        have : ∀ k : Fin n, a k ^ 4 = (a k ^ 2) ^ 2 := fun k => by ring
        simp_rw [this]
        calc ∑ k : Fin n, (a k ^ 2) ^ 2
            ≤ (∑ k : Fin n, a k ^ 2) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => sq_nonneg _
          _ ≤ ((∑ k : Fin n, a k) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg _)
                (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => ha_nonneg k) 2
          _ = (∑ k : Fin n, a k) ^ 4 := by ring
      calc ∑ k : Fin n, a k ^ 4
          ≤ (∑ k : Fin n, a k) ^ 4 := h_le_sq
        _ = ((t - s) * n) ^ 2 * ((t - s) * n) ^ 2 := by rw [h_sum_a]; ring
        _ ≤ 1 ^ 2 * ((t - s) * n) ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact pow_le_pow_left₀ (by positivity) h_small 2
            · positivity
        _ = (t - s) ^ 2 * n ^ 2 := by ring
    · push Not at h_small
      have h_le_sum : ∑ k : Fin n, a k ^ 4 ≤ ∑ k : Fin n, a k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk0 : 0 ≤ a k := ha_nonneg k
        have hk1 : a k ≤ 1 := ha_le_one k
        calc a k ^ 4 = a k * a k ^ 3 := by ring
          _ ≤ a k * 1 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hk1 3) hk0
          _ = a k := by ring
      calc ∑ k : Fin n, a k ^ 4
          ≤ ∑ k : Fin n, a k := h_le_sum
        _ = (t - s) * n := h_sum_a
        _ = 1 * ((t - s) * n) := (one_mul _).symm
        _ ≤ ((t - s) * n) * ((t - s) * n) :=
            mul_le_mul_of_nonneg_right h_small.le (by positivity)
        _ = (t - s) ^ 2 * n ^ 2 := by ring
  have h_diff_eq : ∀ ω, (scaledWalk X n t ω - scaledWalk X n s ω) ^ 4 =
      (1 / (n : ℝ) ^ 2) * (∑ k : Fin n, a k * X k ω) ^ 4 := by
    intro ω
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_diff : scaledWalk X n t ω - scaledWalk X n s ω =
        (∑ k : Fin n, a k * X k ω) / Real.sqrt n := by
      simp only [scaledWalk, a, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h_diff, div_pow]
    have h_sqrt4 : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      calc Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_nonneg]
    rw [h_sqrt4]
    ring
  simp_rw [h_diff_eq, integral_const_mul]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_fourth := fourth_moment_sum_le h_indep h_meas h_ident h_mean h_var h_int4 n a
  have h_mom4_nonneg : 0 ≤ ∫ ω, X 0 ω ^ 4 ∂P :=
    integral_nonneg fun ω => pow_nonneg (sq_nonneg _) 2 |>.trans_eq (by ring)
  calc (1 / (n : ℝ) ^ 2) * ∫ ω, (∑ k : Fin n, a k * X k ω) ^ 4 ∂P
      ≤ (1 / (n : ℝ) ^ 2) *
          ((∫ ω, X 0 ω ^ 4 ∂P) * ∑ k : Fin n, a k ^ 4 + 3 * (∑ k : Fin n, a k ^ 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left h_fourth (by positivity)
    _ ≤ (1 / (n : ℝ) ^ 2) *
          ((∫ ω, X 0 ω ^ 4 ∂P) * ((t - s) ^ 2 * n ^ 2) +
            3 * ((t - s) ^ 2 * n ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h_sum_four h_mom4_nonneg
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h_sq_le : (∑ k : Fin n, a k ^ 2) ^ 2 ≤ ((t - s) * n) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg _) h_sum_sq 2
          linarith [show ((t - s) * (n : ℝ)) ^ 2 = (t - s) ^ 2 * (n : ℝ) ^ 2 by ring]
    _ = (∫ ω, X 0 ω ^ 4 ∂P + 3) * (t - s) ^ 2 := by
        field_simp [hn_pos.ne']

/-- Cubic Taylor bound for `Complex.exp (I * θ)` on `ℝ`:
`‖exp (I * θ) - (1 + I * θ - θ² / 2)‖ ≤ |θ|³`. -/
lemma norm_exp_I_mul_sub_cubic_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2)‖ ≤
      |θ| ^ 3 := by
  let r₀ : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
  let r₁ : ℝ → ℂ := fun s => r₀ s - 1
  let r₂ : ℝ → ℂ := fun s => r₁ s - Complex.I * (s : ℂ)
  let r₃ : ℝ → ℂ := fun s => r₂ s + (s : ℂ) ^ 2 / 2
  have hr₀_norm : ∀ s : ℝ, ‖r₀ s‖ = 1 := fun s => by
    simpa [r₀, mul_comm] using Complex.norm_exp_ofReal_mul_I s
  have hr₀_deriv : ∀ s : ℝ, HasDerivAt r₀ (Complex.I * r₀ s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    simpa [r₀, mul_comm] using h1.cexp
  have hr₁_deriv : ∀ s : ℝ, HasDerivAt r₁ (Complex.I * r₀ s) s :=
    fun s => (hr₀_deriv s).sub_const 1
  have hr₂_deriv : ∀ s : ℝ, HasDerivAt r₂ (Complex.I * r₁ s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    convert (hr₁_deriv s).sub h1 using 1
    simp only [r₁]
    ring
  have hr₃_deriv : ∀ s : ℝ, HasDerivAt r₃ (Complex.I * r₂ s) s := by
    intro s
    have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 / 2) (s : ℂ) s := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using ((hof.pow 2).div_const 2)
    convert (hr₂_deriv s).add hsq using 1
    simp only [r₂, r₁]
    ring_nf
    simp [Complex.I_sq]
  have hr₁_bound : ∀ s : ℝ, ‖r₁ s‖ ≤ |s| := by
    intro s
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hr₁_deriv x)
      ((continuous_const.mul (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 s)
    have h_r1_0 : r₁ 0 = 0 := by simp [r₁, r₀]
    rw [h_r1_0, sub_zero] at h_int
    rw [← h_int]
    calc ‖∫ x in (0 : ℝ)..s, Complex.I * r₀ x‖
        ≤ (1 : ℝ) * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
          rw [norm_mul, Complex.norm_I, one_mul, hr₀_norm]
      _ = |s| := by simp
  have hr₂_bound : ∀ s : ℝ, ‖r₂ s‖ ≤ |s| ^ 2 := by
    intro s
    have hr₁_cont : Continuous r₁ :=
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hr₂_deriv x) ((continuous_const.mul hr₁_cont).intervalIntegrable 0 s)
    have h_r2_0 : r₂ 0 = 0 := by simp [r₂, r₁, r₀]
    rw [h_r2_0, sub_zero] at h_int
    rw [← h_int]
    calc ‖∫ x in (0 : ℝ)..s, Complex.I * r₁ x‖
        ≤ |s| * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
          rw [norm_mul, Complex.norm_I, one_mul]
          refine (hr₁_bound x).trans ?_
          rcases abs_cases s with ⟨hs, _⟩ | ⟨hs, _⟩
          · rw [Set.uIoc_of_le (by linarith [abs_nonneg s])] at hx
            exact abs_le.mpr ⟨by linarith [hx.1, hx.2, abs_nonneg s],
              by linarith [hx.1, hx.2, abs_nonneg s]⟩
          · rw [Set.uIoc_of_ge (by linarith [abs_nonneg s])] at hx
            exact abs_le.mpr ⟨by linarith [hx.1, hx.2, abs_nonneg s],
              by linarith [hx.1, hx.2, abs_nonneg s]⟩
      _ = |s| ^ 2 := by simp [sq]
  have hr₃_cont : Continuous r₂ :=
    ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).sub
      (continuous_const.mul Complex.continuous_ofReal)
  have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hr₃_deriv x) ((continuous_const.mul hr₃_cont).intervalIntegrable 0 θ)
  have h_r3_0 : r₃ 0 = 0 := by simp [r₃, r₂, r₁, r₀]
  rw [h_r3_0, sub_zero] at h_int
  have h_eq : Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2) =
      r₃ θ := by
    simp only [r₃, r₂, r₁, r₀]
    ring
  rw [h_eq, ← h_int]
  calc ‖∫ x in (0 : ℝ)..θ, Complex.I * r₂ x‖
      ≤ |θ| ^ 2 * |θ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (hr₂_bound x).trans ?_
        apply pow_le_pow_left₀ (abs_nonneg x) _ 2
        rcases abs_cases θ with ⟨hθ, _⟩ | ⟨hθ, _⟩
        · rw [Set.uIoc_of_le (by linarith [abs_nonneg θ])] at hx
          exact abs_le.mpr ⟨by linarith [hx.1, hx.2, abs_nonneg θ],
            by linarith [hx.1, hx.2, abs_nonneg θ]⟩
        · rw [Set.uIoc_of_ge (by linarith [abs_nonneg θ])] at hx
          exact abs_le.mpr ⟨by linarith [hx.1, hx.2, abs_nonneg θ],
            by linarith [hx.1, hx.2, abs_nonneg θ]⟩
    _ = |θ| ^ 3 := by simp [pow_succ]

/-- For `|ξ| ≤ 1`, `‖exp (-ξ² / 2) - (1 - ξ² / 2)‖ ≤ |ξ|³`. -/
lemma norm_exp_neg_sq_div_two_sub_le {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    ‖Complex.exp (-((ξ : ℂ) ^ 2 / 2)) - (1 - (ξ : ℂ) ^ 2 / 2)‖ ≤ |ξ| ^ 3 := by
  have h_real : Complex.exp (-((ξ : ℂ) ^ 2 / 2)) - (1 - (ξ : ℂ) ^ 2 / 2) =
      ((Real.exp (-(ξ ^ 2 / 2)) - (1 - ξ ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.ofReal_exp]
  rw [h_real, Complex.norm_real, Real.norm_eq_abs]
  have hx0 : 0 ≤ ξ ^ 2 / 2 := by positivity
  have hx1 : ξ ^ 2 / 2 ≤ 1 := by
    have : ξ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hξ]
    linarith
  have h_lb : 1 - ξ ^ 2 / 2 ≤ Real.exp (-(ξ ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(ξ ^ 2 / 2))]
  have h_ub : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 - ξ ^ 2 / 2 + (ξ ^ 2 / 2) ^ 2 := by
    have h_bound := Real.exp_bound (x := -(ξ ^ 2 / 2)) (n := 2) (by
      rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h_bound
    have h_le : Real.exp (-(ξ ^ 2 / 2)) - (1 + -(ξ ^ 2 / 2)) ≤
        |-(ξ ^ 2 / 2)| ^ 2 * ((2 + 1) / ((2 : ℕ).factorial * 2)) :=
      (abs_le.mp h_bound).2
    rw [abs_neg, abs_of_nonneg hx0] at h_le
    norm_num at h_le
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h_lb)]
  calc Real.exp (-(ξ ^ 2 / 2)) - (1 - ξ ^ 2 / 2)
      ≤ (ξ ^ 2 / 2) ^ 2 := by linarith
    _ = |ξ| ^ 4 / 4 := by rw [← sq_abs ξ]; ring
    _ ≤ |ξ| ^ 3 * 1 / 4 := by
        gcongr
        calc |ξ| ^ 4 = |ξ| ^ 3 * |ξ| := by ring
          _ ≤ |ξ| ^ 3 * 1 := mul_le_mul_of_nonneg_left hξ (by positivity)
    _ ≤ |ξ| ^ 3 := by linarith [pow_nonneg (abs_nonneg ξ) 3]

/-- Telescoping bound for finite products of complex numbers with norm `≤ 1`:
`‖∏ k, z k - ∏ k, w k‖ ≤ ∑ k, ‖z k - w k‖`. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ k ∈ s, ‖z k‖ ≤ 1) (hw : ∀ k ∈ s, ‖w k‖ ≤ 1) :
    ‖∏ k ∈ s, z k - ∏ k ∈ s, w k‖ ≤ ∑ k ∈ s, ‖z k - w k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h_id : z j * ∏ k ∈ s, z k - w j * ∏ k ∈ s, w k =
        (z j - w j) * ∏ k ∈ s, z k + w j * (∏ k ∈ s, z k - ∏ k ∈ s, w k) := by ring
    rw [h_id]
    have h_prod_z : ‖∏ k ∈ s, z k‖ ≤ 1 := by
      calc ‖∏ k ∈ s, z k‖ = ∏ k ∈ s, ‖z k‖ := norm_prod _ _
        _ ≤ ∏ _k ∈ s, (1 : ℝ) := Finset.prod_le_prod (fun k _ => norm_nonneg _)
            fun k hk => hz k (Finset.mem_insert_of_mem hk)
        _ = 1 := by simp
    calc ‖(z j - w j) * ∏ k ∈ s, z k + w j * (∏ k ∈ s, z k - ∏ k ∈ s, w k)‖
        ≤ ‖(z j - w j) * ∏ k ∈ s, z k‖ + ‖w j * (∏ k ∈ s, z k - ∏ k ∈ s, w k)‖ :=
          norm_add_le _ _
      _ = ‖z j - w j‖ * ‖∏ k ∈ s, z k‖ + ‖w j‖ * ‖∏ k ∈ s, z k - ∏ k ∈ s, w k‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖z j - w j‖ * 1 + 1 * ‖∏ k ∈ s, z k - ∏ k ∈ s, w k‖ := by
          gcongr
          exact hw j (Finset.mem_insert_self j s)
      _ ≤ ‖z j - w j‖ + ∑ k ∈ s, ‖z k - w k‖ := by
          simpa using add_le_add_left
            (ih (fun k hk => hz k (Finset.mem_insert_of_mem hk))
              (fun k hk => hw k (Finset.mem_insert_of_mem hk))) _

/-- Finite-dimensional convergence of characteristic functions in Donsker's invariance
principle: for i.i.d. mean-zero unit-variance random variables `X` with finite fourth moment,
any `d : ℕ`, monotone times `0 ≤ t₀ ≤ t₁ ≤ ... ≤ t_d ≤ 1`, and frequencies `u : Fin d → ℝ`,
the joint characteristic function of the increments `(W_n(t_{j+1}) - W_n(t_j))` converges to
that of independent `N(0, t_{j+1} - t_j)` Gaussian increments. -/
theorem scaledWalk_fidi_charFun_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ k, Measurable (X k))
    (h_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (h_mean : ∫ ω, X 0 ω ∂P = 0) (h_var : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    (h_int4 : Integrable (fun ω => X 0 ω ^ 4) P)
    {d : ℕ} {t : Fin (d + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht_mono : Monotone t)
    (ht1 : t (Fin.last d) ≤ 1) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ =>
      ∫ ω, Complex.exp (Complex.I * ∑ j : Fin d,
        (u j : ℂ) * ((scaledWalk X n (t j.succ) ω : ℂ) -
          (scaledWalk X n (t j.castSucc) ω : ℂ))) ∂P)
      atTop
      (𝓝 (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d,
        (u j : ℂ) ^ 2 * ((t j.succ : ℂ) - (t j.castSucc : ℂ))))) := by
  have h_int_abs1 : Integrable (fun ω => X 0 ω) P := by
    refine (h_int4.add (integrable_const (1 : ℝ))).mono'
      (h_meas 0).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h_pow4_nonneg : 0 ≤ X 0 ω ^ 4 := by
      have : X 0 ω ^ 4 = (X 0 ω ^ 2) ^ 2 := by ring
      rw [this]; positivity
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (add_nonneg h_pow4_nonneg zero_le_one)]
    rcases le_or_gt |X 0 ω| 1 with h1 | h1
    · linarith
    · have h4 : |X 0 ω| ≤ |X 0 ω| ^ 4 := by
        calc |X 0 ω| = |X 0 ω| * 1 := (mul_one _).symm
          _ ≤ |X 0 ω| * |X 0 ω| ^ 3 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ h1.le) (abs_nonneg _)
          _ = |X 0 ω| ^ 4 := by ring
      have h_eq : |X 0 ω| ^ 4 = X 0 ω ^ 4 := by
        calc |X 0 ω| ^ 4 = (|X 0 ω| ^ 2) ^ 2 := by ring
          _ = (X 0 ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = X 0 ω ^ 4 := by ring
      linarith
  have h_int_sq : Integrable (fun ω => X 0 ω ^ 2) P := by
    refine (h_int4.add (integrable_const (1 : ℝ))).mono'
      ((h_meas 0).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h_pow4_nonneg : 0 ≤ X 0 ω ^ 4 := by
      have : X 0 ω ^ 4 = (X 0 ω ^ 2) ^ 2 := by ring
      rw [this]; positivity
    simp only [Real.norm_eq_abs, abs_pow, Pi.add_apply]
    rw [abs_of_nonneg (add_nonneg h_pow4_nonneg zero_le_one)]
    rcases le_or_gt |X 0 ω| 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2]
    · have h4 : |X 0 ω| ^ 2 ≤ |X 0 ω| ^ 4 := pow_le_pow_right₀ h1.le (by norm_num)
      have h_eq : |X 0 ω| ^ 4 = X 0 ω ^ 4 := by
        calc |X 0 ω| ^ 4 = (|X 0 ω| ^ 2) ^ 2 := by ring
          _ = (X 0 ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = X 0 ω ^ 4 := by ring
      linarith
  have h_int_abs3 : Integrable (fun ω => |X 0 ω| ^ 3) P := by
    refine (h_int4.add (integrable_const (1 : ℝ))).mono'
      (((h_meas 0).abs).pow_const 3).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h_pow4_nonneg : 0 ≤ X 0 ω ^ 4 := by
      have : X 0 ω ^ 4 = (X 0 ω ^ 2) ^ 2 := by ring
      rw [this]; positivity
    simp only [Real.norm_eq_abs, abs_pow, abs_abs, Pi.add_apply]
    rw [abs_of_nonneg (add_nonneg h_pow4_nonneg zero_le_one)]
    rcases le_or_gt |X 0 ω| 1 with h1 | h1
    · linarith [pow_le_pow_left₀ (abs_nonneg _) h1 3]
    · have h4 : |X 0 ω| ^ 3 ≤ |X 0 ω| ^ 4 := pow_le_pow_right₀ h1.le (by norm_num)
      have h_eq : |X 0 ω| ^ 4 = X 0 ω ^ 4 := by
        calc |X 0 ω| ^ 4 = (|X 0 ω| ^ 2) ^ 2 := by ring
          _ = (X 0 ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = X 0 ω ^ 4 := by ring
      linarith
  let φ : ℝ → ℂ := fun ξ => ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) ∂P
  let M₃ : ℝ := ∫ ω, |X 0 ω| ^ 3 ∂P
  have hM₃_nonneg : 0 ≤ M₃ := integral_nonneg fun ω => pow_nonneg (abs_nonneg _) 3
  have hφ_norm : ∀ ξ : ℝ, ‖φ ξ‖ ≤ 1 := fun ξ => by
    calc ‖φ ξ‖ ≤ ∫ ω, ‖Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ))‖ ∂P :=
          norm_integral_le_integral_norm _
      _ = ∫ _ω, (1 : ℝ) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          have h_eq : Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) = ((ξ * X 0 ω : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h_eq, Complex.norm_exp_ofReal_mul_I]
      _ = 1 := by simp
  have hφ_taylor : ∀ ξ : ℝ, ‖φ ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ ≤ |ξ| ^ 3 * M₃ := by
    intro ξ
    have h_exp_int : Integrable (fun ω => Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ))) P := by
      refine Integrable.of_mem_Icc (a := 0) (b := 0) ?_ ?_ |>.mono' ?_ ?_
      all_goals sorry
    sorry
  sorry

end DonskerTheorem
