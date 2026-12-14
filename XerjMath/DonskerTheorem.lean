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
    dsimp only [r₀]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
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
    rfl
  rw [h_real, Complex.norm_real, Real.norm_eq_abs]
  have hx0 : 0 ≤ ξ ^ 2 / 2 := by positivity
  have hx1 : ξ ^ 2 / 2 ≤ 1 := by
    have : ξ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hξ]
    linarith
  have h_lb : 1 - ξ ^ 2 / 2 ≤ Real.exp (-(ξ ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(ξ ^ 2 / 2))]
  have h_ub : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 - ξ ^ 2 / 2 + (ξ ^ 2 / 2) ^ 2 := by
    have h_bound := Real.exp_bound (x := -(ξ ^ 2 / 2)) (n := 2) (by
      rw [abs_neg, abs_of_nonneg hx0]; exact hx1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h_bound
    have h_le : Real.exp (-(ξ ^ 2 / 2)) - (1 + -(ξ ^ 2 / 2)) ≤
        |-(ξ ^ 2 / 2)| ^ 2 * ((2 + 1 : ℝ) / ((2 : ℕ).factorial * 2)) := by
      have h_b := (abs_le.mp h_bound).2
      norm_num [Nat.factorial] at h_b ⊢
      linarith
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
    have h_prod_le_one : ∀ u : Finset ι, (∀ k ∈ u, ‖z k‖ ≤ 1) → ‖∏ k ∈ u, z k‖ ≤ 1 := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a t hat iht =>
        rw [Finset.prod_insert hat, norm_mul]
        have ha := hu a (Finset.mem_insert_self a t)
        have ht := iht fun k hk => hu k (Finset.mem_insert_of_mem hk)
        nlinarith [norm_nonneg (z a), norm_nonneg (∏ k ∈ t, z k)]
    have h_prod_z : ‖∏ k ∈ s, z k‖ ≤ 1 :=
      h_prod_le_one s fun k hk => hz k (Finset.mem_insert_of_mem hk)
    have h_ih := ih (fun k hk => hz k (Finset.mem_insert_of_mem hk))
      (fun k hk => hw k (Finset.mem_insert_of_mem hk))
    calc ‖(z j - w j) * ∏ k ∈ s, z k + w j * (∏ k ∈ s, z k - ∏ k ∈ s, w k)‖
        ≤ ‖(z j - w j) * ∏ k ∈ s, z k‖ + ‖w j * (∏ k ∈ s, z k - ∏ k ∈ s, w k)‖ :=
          norm_add_le _ _
      _ = ‖z j - w j‖ * ‖∏ k ∈ s, z k‖ + ‖w j‖ * ‖∏ k ∈ s, z k - ∏ k ∈ s, w k‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖z j - w j‖ * 1 + 1 * ‖∏ k ∈ s, z k - ∏ k ∈ s, w k‖ := by
          gcongr
          exact hw j (Finset.mem_insert_self j s)
      _ ≤ ‖z j - w j‖ + ∑ k ∈ s, ‖z k - w k‖ := by linarith [h_ih]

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
          dsimp only
          have h_eq : Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) = ((ξ * X 0 ω : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h_eq, Complex.norm_exp_ofReal_mul_I]
      _ = 1 := by simp
  have hφ_taylor : ∀ ξ : ℝ, ‖φ ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ ≤ |ξ| ^ 3 * M₃ := by
    intro ξ
    have h_exp_meas : Measurable (fun ω => Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ))) :=
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (h_meas 0))).cexp
    have h_exp_int : Integrable (fun ω => Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ))) P := by
      refine (integrable_const (1 : ℝ)).mono' h_exp_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      have h_eq : Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) = ((ξ * X 0 ω : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h_eq, Complex.norm_exp_ofReal_mul_I]
    have h_c1 : Integrable (fun ω => Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) P := by
      have : Integrable (fun ω => (X 0 ω : ℂ)) P :=
        Complex.ofRealCLM.integrable_comp h_int_abs1
      simpa [mul_assoc] using this.const_mul (Complex.I * (ξ : ℂ))
    have h_c2 : Integrable (fun ω => ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2) P := by
      have : Integrable (fun ω => ((X 0 ω ^ 2 : ℝ) : ℂ)) P :=
        Complex.ofRealCLM.integrable_comp h_int_sq
      have h_eq : (fun ω => ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2) =
          fun ω => ((ξ : ℂ) ^ 2 / 2) * ((X 0 ω ^ 2 : ℝ) : ℂ) := by
        ext ω; push_cast; ring
      rw [h_eq]
      exact this.const_mul _
    have h_1c1 : Integrable (fun ω => 1 + Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) P :=
      (integrable_const (1 : ℂ)).add h_c1
    have h_poly_int : Integrable (fun ω =>
        1 + Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) - ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2) P :=
      h_1c1.sub h_c2
    have h_poly_integral :
        ∫ ω, (1 + Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) -
          ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2) ∂P = 1 - (ξ : ℂ) ^ 2 / 2 := by
      rw [integral_sub h_1c1 h_c2, integral_add (integrable_const (1 : ℂ)) h_c1]
      have h1 : ∫ _ω, (1 : ℂ) ∂P = 1 := by simp
      have h2 : ∫ ω, Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) ∂P = 0 := by
        have : (fun ω => Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) =
            fun ω => (Complex.I * (ξ : ℂ)) * (X 0 ω : ℂ) := by ext ω; ring
        rw [this, integral_const_mul, integral_complex_ofReal, h_mean, Complex.ofReal_zero, mul_zero]
      have h3 : ∫ ω, ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2 ∂P = (ξ : ℂ) ^ 2 / 2 := by
        have : (fun ω => ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2) =
            fun ω => ((ξ : ℂ) ^ 2 / 2) * ((X 0 ω ^ 2 : ℝ) : ℂ) := by
          ext ω; push_cast; ring
        rw [this, integral_const_mul, integral_complex_ofReal, h_var, Complex.ofReal_one, mul_one]
      rw [h1, h2, h3]
      ring
    rw [← h_poly_integral, ← integral_sub h_exp_int h_poly_int]
    calc ‖∫ ω, (Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) -
            (1 + Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) -
              ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2)) ∂P‖
        ≤ ∫ ω, ‖Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) -
            (1 + Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) -
              ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |ξ| ^ 3 * |X 0 ω| ^ 3 ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω => norm_nonneg _)
            (h_int_abs3.const_mul _) (Eventually.of_forall fun ω => ?_)
          have h_bnd := norm_exp_I_mul_sub_cubic_le (ξ * X 0 ω)
          have h_lhs : Complex.exp (Complex.I * ((ξ * X 0 ω : ℝ) : ℂ)) -
              (1 + Complex.I * ((ξ * X 0 ω : ℝ) : ℂ) - ((ξ * X 0 ω : ℝ) : ℂ) ^ 2 / 2) =
              Complex.exp (Complex.I * (ξ : ℂ) * (X 0 ω : ℂ)) -
              (1 + Complex.I * (ξ : ℂ) * (X 0 ω : ℂ) - ((ξ : ℂ) * (X 0 ω : ℂ)) ^ 2 / 2) := by
            congr 2 <;> push_cast <;> ring
          rw [h_lhs] at h_bnd
          refine h_bnd.trans_eq ?_
          rw [abs_mul, mul_pow]
      _ = |ξ| ^ 3 * M₃ := integral_const_mul _ _
  -- Express the characteristic function as a product `∏ k : Fin n, φ (c n k / √n)`
  let Δ : ℕ → Fin d → ℕ → ℝ := fun n j k =>
    hatWeight n k (t j.succ) - hatWeight n k (t j.castSucc)
  let c : ℕ → ℕ → ℝ := fun n k => ∑ j : Fin d, u j * Δ n j k
  have hΔ_nonneg : ∀ n j k, 0 ≤ Δ n j k := fun n j k =>
    sub_nonneg.mpr (hatWeight_mono n k (ht_mono (Fin.castSucc_le_succ j)))
  have hΔ_sum_j : ∀ n k, ∑ j : Fin d, Δ n j k ≤ 1 := fun n k => by
    have h_tele_gen : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
        ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        have h_eq_succ : ∀ i : Fin m, f i.castSucc.succ = f i.succ.castSucc :=
          fun i => congrArg f (Fin.ext rfl)
        simp_rw [h_eq_succ]
        rw [ih (fun i => f i.castSucc)]
        have h_last : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
        have h_zero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        rw [h_last, h_zero]
        ring
    have h_tele := h_tele_gen d (fun i => hatWeight n k (t i))
    dsimp only [Δ]
    rw [h_tele]
    linarith [hatWeight_le_one n k (t (Fin.last d)), hatWeight_nonneg n k (t 0)]
  let U : ℝ := ∑ j : Fin d, |u j|
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hc_bound : ∀ n k, |c n k| ≤ U := fun n k => by
    calc |∑ j : Fin d, u j * Δ n j k|
        ≤ ∑ j : Fin d, |u j * Δ n j k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |u j| * Δ n j k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hΔ_nonneg n j k)]
      _ ≤ ∑ j : Fin d, |u j| * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc Δ n j k ≤ ∑ j' : Fin d, Δ n j' k :=
                Finset.single_le_sum (fun j' _ => hΔ_nonneg n j' k) (Finset.mem_univ j)
            _ ≤ 1 := hΔ_sum_j n k
      _ = U := by simp [U]
  have h_char_eq : ∀ {n : ℕ}, 1 ≤ n →
      (∫ ω, Complex.exp (Complex.I * ∑ j : Fin d,
        (u j : ℂ) * ((scaledWalk X n (t j.succ) ω : ℂ) -
          (scaledWalk X n (t j.castSucc) ω : ℂ))) ∂P) =
      ∏ k : Fin n, φ (c n k / Real.sqrt n) := by
    intro n hn
    have h_alg : ∀ ω, Complex.exp (Complex.I * ∑ j : Fin d,
        (u j : ℂ) * ((scaledWalk X n (t j.succ) ω : ℂ) -
          (scaledWalk X n (t j.castSucc) ω : ℂ))) =
        ∏ k : Fin n, Complex.exp (Complex.I * ((c n k / Real.sqrt n : ℝ) : ℂ) * (X k ω : ℂ)) := by
      intro ω
      rw [← Complex.exp_sum]
      congr 1
      simp only [scaledWalk, c, Δ]
      push_cast
      simp only [div_eq_mul_inv, ← sub_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [h_alg]
    let Xn : Fin n → Ω → ℝ := fun k => X k
    have h_indep_fin : iIndepFun Xn P := h_indep.precomp Fin.val_injective
    have h_prod := ProbabilityTheory.iIndepFun.integral_fun_prod_comp
      (ι := Fin n) (X := Xn)
      (f := fun k (x : ℝ) => Complex.exp (Complex.I * ((c n k / Real.sqrt n : ℝ) : ℂ) * (x : ℂ)))
      h_indep_fin
      (fun k : Fin n => (h_meas k).aemeasurable)
      (fun k : Fin n =>
        (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    dsimp only [Xn] at h_prod
    rw [h_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h_id_k : IdentDistrib
        (fun ω => Complex.exp (Complex.I * ((c n k / Real.sqrt n : ℝ) : ℂ) * (X k ω : ℂ)))
        (fun ω => Complex.exp (Complex.I * ((c n k / Real.sqrt n : ℝ) : ℂ) * (X 0 ω : ℂ))) P P :=
      (h_ident k).comp (by fun_prop : Measurable fun x : ℝ =>
        Complex.exp (Complex.I * ((c n k / Real.sqrt n : ℝ) : ℂ) * (x : ℂ)))
    exact h_id_k.integral_eq
  -- Convergence of the variance sum `∑ k : Fin n, c n k ^ 2 / n`
  have h_var_sum_tendsto :
      Tendsto (fun n : ℕ => ∑ k : Fin n, c n k ^ 2 / (n : ℝ))
        atTop (𝓝 (∑ j : Fin d, u j ^ 2 * (t j.succ - t j.castSucc))) := by
    have h_bound_var : ∀ {n : ℕ}, 1 ≤ n →
        |∑ k : Fin n, c n k ^ 2 / (n : ℝ) -
          ∑ j : Fin d, u j ^ 2 * (t j.succ - t j.castSucc)| ≤
        ((d : ℝ) + 1) * (2 * U ^ 2) / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have h_target_eq : ∑ j : Fin d, u j ^ 2 * (t j.succ - t j.castSucc) =
          ∑ k : Fin n, (∑ j : Fin d, u j ^ 2 * Δ n j k) / (n : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have h_sum_Δ : ∀ j : Fin d, ∑ k : Fin n, Δ n j k = (t j.succ - t j.castSucc) * n := by
          intro j
          simp only [Δ,
            sum_hatWeight_diff n (ht0.trans (ht_mono (Fin.zero_le _)))
              (ht_mono (Fin.castSucc_le_succ j))
              ((ht_mono (Fin.le_last _)).trans ht1)]
        simp_rw [h_sum_Δ, ← mul_assoc, ← Finset.sum_mul, mul_div_cancel_right₀ _ hn_pos.ne']
      rw [h_target_eq, ← Finset.sum_sub_distrib]
      simp_rw [← sub_div]
      rw [← Finset.sum_div, abs_div, abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      let bad_i : Fin (d + 1) → Finset (Fin n) := fun i =>
        Finset.univ.filter fun k : Fin n => (k : ℝ) < t i * n ∧ t i * n < (k : ℝ) + 1
      let bad : Finset (Fin n) := Finset.univ.biUnion bad_i
      have h_bad_card_i : ∀ i : Fin (d + 1), (bad_i i).card ≤ 1 := by
        intro i
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        simp only [bad_i, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          linarith [hk₁.2, hk₂.1]
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
          linarith [hk₂.2, hk₁.1]
      have h_bad_card : (bad.card : ℝ) ≤ (d : ℝ) + 1 := by
        have h1 : bad.card ≤ d + 1 := by
          calc bad.card ≤ ∑ i : Fin (d + 1), (bad_i i).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin (d + 1), 1 := Finset.sum_le_sum fun i _ => h_bad_card_i i
            _ = d + 1 := by simp
        exact_mod_cast h1
      have h_good_eq : ∀ k : Fin n, k ∉ bad →
          c n k ^ 2 - ∑ j : Fin d, u j ^ 2 * Δ n j k = 0 := by
        intro k hk
        have h_hat_01 : ∀ i : Fin (d + 1),
            hatWeight n k (t i) = 0 ∨ hatWeight n k (t i) = 1 := by
          intro i
          have h_not : ¬ ((k : ℝ) < t i * n ∧ t i * n < (k : ℝ) + 1) := by
            intro h
            apply hk
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
              simpa [bad_i] using h⟩
          rcases le_or_gt (t i * n) (k : ℝ) with hle | hlt
          · left
            simp [hatWeight, min_eq_right (by linarith : t i * n - k ≤ 1),
              max_eq_left (by linarith : t i * n - k ≤ 0)]
          · right
            have hge : (k : ℝ) + 1 ≤ t i * n := by
              by_contra h_lt
              push Not at h_lt
              exact h_not ⟨hlt, h_lt⟩
            simp [hatWeight, min_eq_left (by linarith : 1 ≤ t i * n - k)]
        have hΔ_01 : ∀ j : Fin d, Δ n j k = 0 ∨ Δ n j k = 1 := by
          intro j
          rcases h_hat_01 j.succ with h1 | h1 <;> rcases h_hat_01 j.castSucc with h0 | h0
          · left; simp [Δ, h1, h0]
          · exfalso
            have h_le : hatWeight n k (t j.castSucc) ≤ hatWeight n k (t j.succ) :=
              hatWeight_mono n k (ht_mono (Fin.castSucc_le_succ j))
            linarith
          · right; simp [Δ, h1, h0]
          · left; simp [Δ, h1, h0]
        have h_cross : ∀ j₁ j₂ : Fin d, j₁ ≠ j₂ → Δ n j₁ k * Δ n j₂ k = 0 := by
          intro j₁ j₂ hj_ne
          have h_sum := hΔ_sum_j n k
          rcases hΔ_01 j₁ with h1 | h1 <;> rcases hΔ_01 j₂ with h2 | h2
          · simp [h1]
          · simp [h1]
          · simp [h2]
          · exfalso
            have h2_le : Δ n j₁ k + Δ n j₂ k ≤ ∑ j : Fin d, Δ n j k :=
              Finset.add_le_sum (fun j _ => hΔ_nonneg n j k) (Finset.mem_univ j₁)
                (Finset.mem_univ j₂) hj_ne
            linarith
        have hc_sq : c n k ^ 2 = ∑ j : Fin d, u j ^ 2 * Δ n j k := by
          simp only [c, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
          have h_rest : ∑ j₂ ∈ Finset.univ.erase j₁, u j₁ * Δ n j₁ k * (u j₂ * Δ n j₂ k) = 0 := by
            refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
            have hne : j₁ ≠ j₂ := (Finset.ne_of_mem_erase hj₂).symm
            calc u j₁ * Δ n j₁ k * (u j₂ * Δ n j₂ k)
                = u j₁ * u j₂ * (Δ n j₁ k * Δ n j₂ k) := by ring
              _ = 0 := by rw [h_cross j₁ j₂ hne, mul_zero]
          rw [h_rest, add_zero]
          rcases hΔ_01 j₁ with h1 | h1 <;> simp [h1]
        linarith
      have h_term_bound : ∀ k : Fin n,
          |c n k ^ 2 - ∑ j : Fin d, u j ^ 2 * Δ n j k| ≤ 2 * U ^ 2 := by
        intro k
        have h1 : |c n k ^ 2| ≤ U ^ 2 := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc_bound n k) 2
        have h2 : |∑ j : Fin d, u j ^ 2 * Δ n j k| ≤ U ^ 2 := by
          calc |∑ j : Fin d, u j ^ 2 * Δ n j k|
              ≤ ∑ j : Fin d, |u j ^ 2 * Δ n j k| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin d, |u j| ^ 2 * Δ n j k := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, abs_pow, abs_of_nonneg (hΔ_nonneg n j k)]
            _ ≤ ∑ j : Fin d, |u j| ^ 2 * 1 := by
                refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                calc Δ n j k ≤ ∑ j' : Fin d, Δ n j' k :=
                      Finset.single_le_sum (fun j' _ => hΔ_nonneg n j' k) (Finset.mem_univ j)
                  _ ≤ 1 := hΔ_sum_j n k
            _ ≤ (∑ j : Fin d, |u j|) ^ 2 := by
                simpa using Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg (u j)
            _ = U ^ 2 := rfl
        calc |c n k ^ 2 - ∑ j : Fin d, u j ^ 2 * Δ n j k|
            ≤ |c n k ^ 2| + |∑ j : Fin d, u j ^ 2 * Δ n j k| := abs_sub _ _
          _ ≤ U ^ 2 + U ^ 2 := add_le_add h1 h2
          _ = 2 * U ^ 2 := by ring
      calc |∑ k : Fin n, (c n k ^ 2 - ∑ j : Fin d, u j ^ 2 * Δ n j k)|
          ≤ ∑ k : Fin n, |c n k ^ 2 - ∑ j : Fin d, u j ^ 2 * Δ n j k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ bad, |c n k ^ 2 - ∑ j : Fin d, u j ^ 2 * Δ n j k| := by
            rw [← Finset.sum_subset (Finset.subset_univ bad)]
            intro k _ hk
            rw [h_good_eq k hk, abs_zero]
        _ ≤ ∑ _k ∈ bad, (2 * U ^ 2) := Finset.sum_le_sum fun k _ => h_term_bound k
        _ = (bad.card : ℝ) * (2 * U ^ 2) := by simp
        _ ≤ ((d : ℝ) + 1) * (2 * U ^ 2) := mul_le_mul_of_nonneg_right h_bad_card (by positivity)
    have h_const_tendsto :
        Tendsto (fun n : ℕ => ((d : ℝ) + 1) * (2 * U ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop] at h_const_tendsto ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h_const_tendsto ε hε
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
    have h_b := h_bound_var hn1
    have h_c := hN₁ n (le_trans (le_max_left N₁ 1) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_c
    rw [Real.dist_eq]
    exact h_b.trans_lt h_c
  -- Combine `∏ k, φ (c n k / √n) - ∏ k, exp (-(c n k / √n)^2 / 2) → 0` with `h_var_sum_tendsto`
  have h_exp_tendsto :
      Tendsto (fun n : ℕ => Complex.exp (-(1 / 2 : ℂ) * ∑ k : Fin n, (c n k : ℂ) ^ 2 / (n : ℂ)))
        atTop (𝓝 (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d,
          (u j : ℂ) ^ 2 * ((t j.succ : ℂ) - (t j.castSucc : ℂ))))) := by
    have h_cast : Tendsto (fun n : ℕ =>
        -(1 / 2 : ℂ) * ∑ k : Fin n, (c n k : ℂ) ^ 2 / (n : ℂ))
        atTop (𝓝 (-(1 / 2 : ℂ) * ∑ j : Fin d,
          (u j : ℂ) ^ 2 * ((t j.succ : ℂ) - (t j.castSucc : ℂ)))) := by
      have h_eq_lim : (∑ j : Fin d, (u j : ℂ) ^ 2 * ((t j.succ : ℂ) - (t j.castSucc : ℂ))) =
          ((∑ j : Fin d, u j ^ 2 * (t j.succ - t j.castSucc) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h_eq_lim]
      have h_cast' := (tendsto_const_nhds (x := -(1 / 2 : ℂ))).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h_var_sum_tendsto)
      simpa [Complex.ofReal_sum] using h_cast'
    exact Complex.continuous_exp.continuousAt.tendsto.comp h_cast
  have h_diff_tendsto :
      Tendsto (fun n : ℕ =>
        (∫ ω, Complex.exp (Complex.I * ∑ j : Fin d,
          (u j : ℂ) * ((scaledWalk X n (t j.succ) ω : ℂ) -
            (scaledWalk X n (t j.castSucc) ω : ℂ))) ∂P) -
        Complex.exp (-(1 / 2 : ℂ) * ∑ k : Fin n, (c n k : ℂ) ^ 2 / (n : ℂ)))
        atTop (𝓝 0) := by
    have h_cub_tendsto : Tendsto (fun n : ℕ => (M₃ + 1) * U ^ 3 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Metric.tendsto_atTop] at h_cub_tendsto ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h_cub_tendsto ε hε
    have h_ev : ∀ᶠ n : ℕ in atTop, max U 1 ≤ Real.sqrt n :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop (max U 1))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h_ev
    refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ 1) hn
    have hn_N₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_N₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h_sqrt_ge : max U 1 ≤ Real.sqrt n := hN₂ n hn_N₂
    have h_sqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) h_sqrt_ge
    rw [h_char_eq hn1]
    have h_exp_prod :
        Complex.exp (-(1 / 2 : ℂ) * ∑ k : Fin n, (c n k : ℂ) ^ 2 / (n : ℂ)) =
        ∏ k : Fin n, Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2) := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h_sq : ((Real.sqrt n : ℂ) ^ 2) = (n : ℂ) := by
        simp [← Complex.ofReal_pow, Real.sq_sqrt hn_nonneg]
      field_simp [h_sqrt_pos.ne']
      rw [h_sq]
    rw [h_exp_prod, dist_zero_right]
    have h_w_norm : ∀ k : Fin n,
        ‖Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤ 1 := by
      intro k
      have h_eq : -((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2 =
          ((-(c n k / Real.sqrt n) ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h_eq, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (c n k / Real.sqrt n)])
    have h_prod_bnd := norm_prod_sub_prod_le Finset.univ
      (fun k : Fin n => φ (c n k / Real.sqrt n))
      (fun k : Fin n => Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2))
      (fun k _ => hφ_norm _) (fun k _ => h_w_norm k)
    have h_term_bnd : ∀ k : Fin n,
        ‖φ (c n k / Real.sqrt n) -
          Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤
        (M₃ + 1) * (U / Real.sqrt n) ^ 3 := by
      intro k
      have hξ_le_U : |c n k / Real.sqrt n| ≤ U / Real.sqrt n := by
        rw [abs_div, abs_of_pos h_sqrt_pos]
        exact div_le_div_of_nonneg_right (hc_bound n k) h_sqrt_pos.le
      have hξ_le_1 : |c n k / Real.sqrt n| ≤ 1 := by
        refine hξ_le_U.trans ?_
        rw [div_le_one h_sqrt_pos]
        exact le_trans (le_max_left U 1) h_sqrt_ge
      have h1 := hφ_taylor (c n k / Real.sqrt n)
      have h2 := norm_exp_neg_sq_div_two_sub_le hξ_le_1
      calc ‖φ (c n k / Real.sqrt n) -
              Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖
          = ‖(φ (c n k / Real.sqrt n) - (1 - ((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)) -
              (Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2) -
                (1 - ((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2))‖ := by
            congr 1; ring
        _ ≤ ‖φ (c n k / Real.sqrt n) - (1 - ((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ +
            ‖Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2) -
              (1 - ((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ := norm_sub_le _ _
        _ ≤ |c n k / Real.sqrt n| ^ 3 * M₃ + |c n k / Real.sqrt n| ^ 3 :=
            add_le_add h1 (by simpa [neg_div] using h2)
        _ = (M₃ + 1) * |c n k / Real.sqrt n| ^ 3 := by ring
        _ ≤ (M₃ + 1) * (U / Real.sqrt n) ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (abs_nonneg _) hξ_le_U 3
    have h_sum_bnd : ∑ k : Fin n,
        ‖φ (c n k / Real.sqrt n) -
          Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤
        (M₃ + 1) * U ^ 3 / Real.sqrt n := by
      calc ∑ k : Fin n,
              ‖φ (c n k / Real.sqrt n) -
                Complex.exp (-((c n k / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖
          ≤ ∑ _k : Fin n, (M₃ + 1) * (U / Real.sqrt n) ^ 3 :=
            Finset.sum_le_sum fun k _ => h_term_bnd k
        _ = (n : ℝ) * ((M₃ + 1) * (U / Real.sqrt n) ^ 3) := by simp
        _ = Real.sqrt n ^ 2 * ((M₃ + 1) * (U / Real.sqrt n) ^ 3) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ = (M₃ + 1) * U ^ 3 / Real.sqrt n := by
            field_simp [h_sqrt_pos.ne']
    have h_c := hN₁ n hn_N₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_c
    exact (h_prod_bnd.trans h_sum_bnd).trans_lt h_c
  simpa using h_diff_tendsto.add h_exp_tendsto

end DonskerTheorem
