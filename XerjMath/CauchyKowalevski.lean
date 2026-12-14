module

public import Mathlib

/-!
# Cauchy-Kowalevski Theorem for Analytic ODEs (Method of Majorants)

This file formalizes the **Cauchy-Kowalevski theorem** (`Q1614464`) for scalar analytic ODEs
`y'(t) = F(t, y(t))`, `y(0) = 0`, via **Cauchy's method of majorants**:

1. Given double power series coefficients `c : ℕ → ℕ → ℂ` with Cauchy majorant bound
   `‖c j k‖ ≤ M / (r ^ j * R ^ k)` (`M, r, R > 0`), we construct the unique formal power series
   `odeCoeff c : ℕ → ℂ` (`odeCoeff c 0 = 0`) solving `y'(t) = ∑_{j, k} c j k * t^j * y(t)^k`.
2. We construct the majorant coefficient sequence `majorantCoeff M r R : ℕ → ℝ` (`b_0 = 0`)
   solving `w'(t) = M / ((1 - t / r) * (1 - w(t) / R))`, and prove by strong induction that
   `0 ≤ majorantCoeff M r R n` and `‖odeCoeff c n‖ ≤ majorantCoeff M r R n` for all `n`.
3. Using the explicit majorant solution
   `w(z) = R * (1 - (1 + (2 * M * r / R) * log (1 - z / r)) ^ (1 / 2))`,
   which is holomorphic on the disk `‖z‖ < ρ` where `ρ = r * (1 - exp (-R / (2 * M * r)))`,
   we prove `∑' n, majorantCoeff M r R n * ‖z‖ ^ n` converges on `‖z‖ < ρ` with sum `< R`.
4. By comparison, `odeSol c z = ∑' n, odeCoeff c n * z ^ n` converges on `Metric.ball 0 ρ`,
   satisfies `‖odeSol c z‖ < R` and `HasDerivAt (odeSol c) (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (odeSol c z) ^ p.2) z`
   on `Metric.ball 0 ρ`, and is the unique local analytic solution with `y(0) = 0`.
-/

public section

namespace CauchyKowalevski

open Complex Filter Topology Finset

/-- Coefficient of `t ^ d` in `(∑ m ≥ 0, s m * t ^ m) ^ k` (for `s : ℕ → ℂ`). -/
def powCoeff (s : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, d => if d = 0 then 1 else 0
  | k + 1, d => ∑ m ∈ Finset.range (d + 1), s m * powCoeff s k (d - m)

/-- Real version of `powCoeff`. -/
def powCoeffReal (s : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k + 1, d => ∑ m ∈ Finset.range (d + 1), s m * powCoeffReal s k (d - m)

lemma powCoeff_eq_of_eq_on {s₁ s₂ : ℕ → ℂ} :
    ∀ k d, (∀ m ≤ d, s₁ m = s₂ m) → powCoeff s₁ k d = powCoeff s₂ k d := by
  intro k
  induction k with
  | zero => intro d _; simp [powCoeff]
  | succ k ih =>
    intro d h
    simp only [powCoeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [h m (by omega), ih (d - m) (fun i hi => h i (by omega))]

lemma powCoeffReal_eq_of_eq_on {s₁ s₂ : ℕ → ℝ} :
    ∀ k d, (∀ m ≤ d, s₁ m = s₂ m) → powCoeffReal s₁ k d = powCoeffReal s₂ k d := by
  intro k
  induction k with
  | zero => intro d _; simp [powCoeffReal]
  | succ k ih =>
    intro d h
    simp only [powCoeffReal]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [h m (by omega), ih (d - m) (fun i hi => h i (by omega))]

lemma powCoeff_eq_zero_of_lt {s : ℕ → ℂ} (hs0 : s 0 = 0) :
    ∀ k d, d < k → powCoeff s k d = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    simp only [powCoeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hs0]
    · rw [ih (d - m) (by omega), mul_zero]

lemma powCoeffReal_eq_zero_of_lt {s : ℕ → ℝ} (hs0 : s 0 = 0) :
    ∀ k d, d < k → powCoeffReal s k d = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    simp only [powCoeffReal]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hs0]
    · rw [ih (d - m) (by omega), mul_zero]

lemma powCoeffReal_nonneg {b : ℕ → ℝ} (hb : ∀ m, 0 ≤ b m) :
    ∀ k d, 0 ≤ powCoeffReal b k d := by
  intro k
  induction k with
  | zero => intro d; unfold powCoeffReal; split_ifs <;> norm_num
  | succ k ih =>
    intro d
    exact Finset.sum_nonneg fun m _ => mul_nonneg (hb m) (ih (d - m))

lemma norm_powCoeff_le {s : ℕ → ℂ} {b : ℕ → ℝ} :
    ∀ k d, (∀ m ≤ d, ‖s m‖ ≤ b m) → ‖powCoeff s k d‖ ≤ powCoeffReal b k d := by
  intro k
  induction k with
  | zero =>
    intro d _
    unfold powCoeff powCoeffReal
    split_ifs <;> simp
  | succ k ih =>
    intro d h
    simp only [powCoeff, powCoeffReal]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [Finset.mem_range] at hm
    rw [norm_mul]
    have hsm : ‖s m‖ ≤ b m := h m (by omega)
    have ih' : ‖powCoeff s k (d - m)‖ ≤ powCoeffReal b k (d - m) :=
      ih (d - m) (fun i hi => h i (by omega))
    exact mul_le_mul hsm ih' (norm_nonneg _) ((norm_nonneg (s m)).trans hsm)

/-- Formal power series coefficients `a_n` of the unique formal solution `y(t) = ∑ a_n t^n`
(`a_0 = 0`) to `y'(t) = ∑_{j, k} c_{j, k} t^j y(t)^k`. -/
noncomputable def odeCoeff (c : ℕ → ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
    (1 / ((n + 1 : ℕ) : ℂ)) *
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j),
        c j k * powCoeff (fun m => if m < n + 1 then odeCoeff c m else 0) k (n - j)

/-- Majorant power series coefficients `b_n` (`b_0 = 0`) solving the majorant ODE
`w'(t) = M / ((1 - t / r) * (1 - w(t) / R))`. -/
noncomputable def majorantCoeff (M r R : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    (1 / ((n + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j),
        (M / (r ^ j * R ^ k)) *
          powCoeffReal (fun m => if m < n + 1 then majorantCoeff M r R m else 0) k (n - j)

@[simp] lemma odeCoeff_zero (c : ℕ → ℕ → ℂ) : odeCoeff c 0 = 0 := by simp [odeCoeff]

@[simp] lemma majorantCoeff_zero (M r R : ℝ) : majorantCoeff M r R 0 = 0 := by simp [majorantCoeff]

lemma odeCoeff_succ (c : ℕ → ℕ → ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * odeCoeff c (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j),
        c j k * powCoeff (odeCoeff c) k (n - j) := by
  rw [odeCoeff]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  rw [← mul_assoc, mul_one_div_cancel hn1, one_mul]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mem_range] at hj
  congr 1
  exact powCoeff_eq_of_eq_on k (n - j) fun m hm => by simp [show m < n + 1 by omega]

lemma majorantCoeff_succ (M r R : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * majorantCoeff M r R (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j),
        (M / (r ^ j * R ^ k)) * powCoeffReal (majorantCoeff M r R) k (n - j) := by
  rw [majorantCoeff]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  rw [← mul_assoc, mul_one_div_cancel hn1, one_mul]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mem_range] at hj
  congr 1
  exact powCoeffReal_eq_of_eq_on k (n - j) fun m hm => by simp [show m < n + 1 by omega]

theorem majorantCoeff_nonneg {M r R : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hR : 0 < R) :
    ∀ n, 0 ≤ majorantCoeff M r R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [majorantCoeff]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
      refine mul_nonneg (div_nonneg hM (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hR.le _))) ?_
      refine powCoeffReal_nonneg (fun m => ?_) _ _
      split_ifs with hm
      · exact ih m hm
      · exact le_rfl

theorem norm_odeCoeff_le {c : ℕ → ℕ → ℂ} {M r R : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k)) :
    ∀ n, ‖odeCoeff c n‖ ≤ majorantCoeff M r R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [odeCoeff, majorantCoeff, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [Finset.mem_range] at hj
      rw [norm_mul]
      refine mul_le_mul (hc j k) ?_ (norm_nonneg _)
        (div_nonneg hM (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hR.le _)))
      refine norm_powCoeff_le k (n - j) fun m hm => ?_
      split_ifs with hlt
      · exact ih m hlt
      · omega

/-- Auxiliary sequence `E_m = M * ∑_{k=0}^m (1 / R^k) * powCoeffReal b k m`
used to match `majorantCoeff` with the explicit majorant ODE solution. -/
noncomputable def majE (M r R : ℝ) (m : ℕ) : ℝ :=
  M * ∑ k ∈ Finset.range (m + 1), (1 / R ^ k) * powCoeffReal (majorantCoeff M r R) k m

lemma majE_zero (M r R : ℝ) : majE M r R 0 = M := by
  simp [majE, powCoeffReal]

lemma majE_succ (M r R : ℝ) (m : ℕ) :
    majE M r R (m + 1) =
      (1 / R) * ∑ l ∈ Finset.Ico 1 (m + 2),
        majorantCoeff M r R l * majE M r R (m + 1 - l) := by
  unfold majE
  rw [Finset.sum_range_succ']
  have hb0 : majorantCoeff M r R 0 = 0 := majorantCoeff_zero M r R
  simp only [powCoeffReal, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero,
    add_zero]
  have h1 : ∑ k ∈ Finset.range (m + 1),
      (1 / R ^ (k + 1)) * powCoeffReal (majorantCoeff M r R) (k + 1) (m + 1) =
      (1 / R) * ∑ l ∈ Finset.Ico 1 (m + 2),
        majorantCoeff M r R l *
          ∑ k ∈ Finset.range (m + 1 - l + 1),
            (1 / R ^ k) * powCoeffReal (majorantCoeff M r R) k (m + 1 - l) := by
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        (1 / R ^ (k + 1)) * powCoeffReal (majorantCoeff M r R) (k + 1) (m + 1) =
        (1 / R) * ∑ l ∈ Finset.Ico 1 (m + 2),
          majorantCoeff M r R l * ((1 / R ^ k) * powCoeffReal (majorantCoeff M r R) k (m + 1 - l)) := by
      intro k _
      simp only [powCoeffReal]
      rw [Finset.sum_range_succ', hb0, zero_mul, add_zero]
      have h_ico : ∑ x ∈ Finset.range (m + 1),
          majorantCoeff M r R (x + 1) * powCoeffReal (majorantCoeff M r R) k (m + 1 - (x + 1)) =
          ∑ l ∈ Finset.Ico 1 (m + 2),
            majorantCoeff M r R l * powCoeffReal (majorantCoeff M r R) k (m + 1 - l) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ => by simp only [add_comm 1 x]
      rw [h_ico, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_succ']
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [← Finset.mul_sum]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega : m + 1 - l + 1 ≤ m + 1)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    rw [powCoeffReal_eq_zero_of_lt hb0 k (m + 1 - l) (by omega), mul_zero]
  simp only [powCoeffReal] at h1
  rw [h1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma majorantCoeff_succ_eq_sum_majE (M r R : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * majorantCoeff M r R (n + 1) =
      ∑ j ∈ Finset.range (n + 1), (1 / r ^ j) * majE M r R (n - j) := by
  rw [majorantCoeff_succ]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [majE, Finset.mul_sum]
  rw [show n - j + 1 = n + 1 - j by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma majorantCoeff_succ_rec (M r R : ℝ) (_hR : R ≠ 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * majorantCoeff M r R (n + 1) =
      M / r ^ n + (1 / R) * ∑ m ∈ Finset.range (n + 1),
        majorantCoeff M r R m * (((n - m + 1 : ℕ) : ℝ) * majorantCoeff M r R (n - m + 1)) := by
  have hb0 : majorantCoeff M r R 0 = 0 := majorantCoeff_zero M r R
  rw [Finset.sum_range_succ', hb0, zero_mul, add_zero]
  have h_sum_eq : ∑ x ∈ Finset.range n,
      majorantCoeff M r R (x + 1) * (((n - (x + 1) + 1 : ℕ) : ℝ) * majorantCoeff M r R (n - (x + 1) + 1)) =
      ∑ l ∈ Finset.Ico 1 (n + 1),
        majorantCoeff M r R l * (((n - l + 1 : ℕ) : ℝ) * majorantCoeff M r R (n - l + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun x _ => by ring_nf
  rw [h_sum_eq]
  simp_rw [majorantCoeff_succ_eq_sum_majE]
  have h_swap : ∑ l ∈ Finset.Ico 1 (n + 1),
      majorantCoeff M r R l * ∑ j ∈ Finset.range (n - l + 1), (1 / r ^ j) * majE M r R (n - l - j) =
      ∑ j ∈ Finset.range n, (1 / r ^ j) *
        ∑ l ∈ Finset.Ico 1 (n - j + 1), majorantCoeff M r R l * majE M r R (n - j - l) := by
    simp_rw [Finset.mul_sum]
    trans ∑ p ∈ (Finset.Ico 1 (n + 1)).sigma (fun l => Finset.range (n - l + 1)),
        majorantCoeff M r R p.1 * ((1 / r ^ p.2) * majE M r R (n - p.1 - p.2))
    · rw [Finset.sum_sigma']
    trans ∑ q ∈ (Finset.range n).sigma (fun j => Finset.Ico 1 (n - j + 1)),
        (1 / r ^ q.1) * (majorantCoeff M r R q.2 * majE M r R (n - q.1 - q.2))
    · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h2⟩ := h
        rw [eq_of_heq h2]
      · intro q hq
        rcases q with ⟨j, l⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
        refine ⟨⟨l, j⟩, Finset.mem_sigma.2 ⟨Finset.mem_Ico.2 ⟨hq.2.1, ?_⟩,
          Finset.mem_range.2 ?_⟩, rfl⟩ <;> (dsimp only; omega)
      · intro p _
        simp only [Nat.sub_right_comm]
        ring
    · rw [Finset.sum_sigma']
  rw [h_swap]
  have h_inner : ∀ j ∈ Finset.range n,
      (1 / R) * ((1 / r ^ j) * ∑ l ∈ Finset.Ico 1 (n - j + 1),
        majorantCoeff M r R l * majE M r R (n - j - l)) =
      (1 / r ^ j) * majE M r R (n - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
    rw [hm, majE_succ, show m + 1 + 1 = m + 2 by omega]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h_inner]
  rw [Finset.sum_range_succ, Nat.sub_self, majE_zero]
  ring

/-- Convergence radius `ρ = r * (1 - exp (-R / (2 * M * r)))` of the explicit majorant ODE. -/
noncomputable def majRadius (M r R : ℝ) : ℝ :=
  r * (1 - Real.exp (-R / (2 * M * r)))

lemma majRadius_pos {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R) :
    0 < majRadius M r R := by
  unfold majRadius
  have hexp : Real.exp (-R / (2 * M * r)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hR) (by positivity))
  exact mul_pos hr (sub_pos.2 hexp)

lemma majRadius_lt {M r R : ℝ} (hr : 0 < r) : majRadius M r R < r := by
  unfold majRadius
  have hexp : 0 < Real.exp (-R / (2 * M * r)) := Real.exp_pos _
  nlinarith

/-- Explicit majorant solution `w(z) = R * (1 - (1 + (2 * M * r / R) * log (1 - z / r)) ^ (1 / 2))`. -/
noncomputable def wComplex (M r R : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ) * (1 - (1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))) ^ ((1 : ℂ) / 2))

lemma norm_log_one_sub_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖Complex.log (1 - u)‖ ≤ -Real.log (1 - ‖u‖) := by
  have hC := Complex.hasSum_taylorSeries_neg_log' hu
  have hR := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖u‖)
    (by simpa [abs_of_nonneg (norm_nonneg u)] using hu)
  have hsum : Summable (fun n : ℕ => ‖u ^ (n + 1) / ((n : ℂ) + 1)‖) := by
    convert hR.summable using 1
    ext n
    rw [norm_div, norm_pow, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  calc ‖Complex.log (1 - u)‖ = ‖-Complex.log (1 - u)‖ := (norm_neg _).symm
    _ = ‖∑' n : ℕ, u ^ (n + 1) / ((n : ℂ) + 1)‖ := by rw [hC.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖u ^ (n + 1) / ((n : ℂ) + 1)‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, ‖u‖ ^ (n + 1) / ((n : ℝ) + 1) := by
      refine tsum_congr fun n => ?_
      rw [norm_div, norm_pow, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
    _ = -Real.log (1 - ‖u‖) := hR.tsum_eq

lemma one_sub_div_mem_slitPlane {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) :
    1 - z / (r : ℂ) ∈ Complex.slitPlane := by
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h1 : (1 - z / (r : ℂ)).re = 1 - z.re / r := by
    simp [Complex.sub_re, Complex.div_ofReal_re]
  rw [h1]
  have : z.re / r < 1 := (div_lt_one hr).2 (hre.trans_lt hz)
  linarith

lemma wComplex_u_re_pos {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ < majRadius M r R) :
    0 < (1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))).re := by
  have hz_r : ‖z / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_of_nonneg hr.le]
    exact (div_lt_one hr).2 (hz.trans (majRadius_lt hr))
  have hlog_le : ‖Complex.log (1 - z / (r : ℂ))‖ ≤ -Real.log (1 - ‖z‖ / r) := by
    simpa [norm_div, Complex.norm_of_nonneg hr.le, abs_of_pos hr] using norm_log_one_sub_le hz_r
  have h_one_sub_gt : Real.exp (-R / (2 * M * r)) < 1 - ‖z‖ / r := by
    have h1 : ‖z‖ / r < 1 - Real.exp (-R / (2 * M * r)) := by
      rw [div_lt_iff₀ hr]
      simpa [majRadius, mul_comm r] using hz
    linarith
  have hlog_gt : -R / (2 * M * r) < Real.log (1 - ‖z‖ / r) := by
    rw [← Real.log_exp (-R / (2 * M * r))]
    exact Real.log_lt_log (Real.exp_pos _) h_one_sub_gt
  have hcoeff_pos : 0 < 2 * M * r / R := by positivity
  have hre_bound : -((2 * M * r / R) * (-Real.log (1 - ‖z‖ / r))) ≤
      (((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))).re := by
    have h1 : ‖((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))‖ ≤
        (2 * M * r / R) * (-Real.log (1 - ‖z‖ / r)) := by
      rw [norm_mul, Complex.norm_of_nonneg hcoeff_pos.le]
      exact mul_le_mul_of_nonneg_left hlog_le hcoeff_pos.le
    have h2 : -‖((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))‖ ≤
        (((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))).re :=
      neg_le_of_neg_le ((Complex.abs_re_le_norm _).trans' (neg_le_abs _))
    linarith
  have hprod_lt : (2 * M * r / R) * (-Real.log (1 - ‖z‖ / r)) < 1 := by
    have hneg_lt : -Real.log (1 - ‖z‖ / r) < R / (2 * M * r) := by
      rw [neg_div] at hlog_gt
      linarith
    calc (2 * M * r / R) * (-Real.log (1 - ‖z‖ / r))
        < (2 * M * r / R) * (R / (2 * M * r)) := mul_lt_mul_of_pos_left hneg_lt hcoeff_pos
      _ = 1 := by field_simp
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma wComplex_hasDerivAt {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (majRadius M r R)) :
    HasDerivAt (wComplex M r R)
      ((M : ℂ) / ((1 - z / (r : ℂ)) * (1 - wComplex M r R z / (R : ℂ)))) z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1_slit : 1 - z / (r : ℂ) ∈ Complex.slitPlane :=
    one_sub_div_mem_slitPlane hr (hz.trans (majRadius_lt hr))
  have hu_re : 0 < (1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))).re :=
    wComplex_u_re_pos hM hr hR hz
  have hu_slit : 1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ)) ∈ Complex.slitPlane :=
    Or.inl hu_re
  have hu_ne : 1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ)) ≠ 0 :=
    Complex.slitPlane_ne_zero hu_slit
  have h1_ne : 1 - z / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero h1_slit
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hlin : HasDerivAt (fun w : ℂ => 1 - w / (r : ℂ)) (-(1 / (r : ℂ))) z := by
    have h := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const (r : ℂ))
    rwa [zero_sub] at h
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (1 - w / (r : ℂ)))
      ((-(1 / (r : ℂ))) / (1 - z / (r : ℂ))) z :=
    hlin.clog h1_slit
  have hu_deriv : HasDerivAt (fun w : ℂ => 1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - w / (r : ℂ)))
      (((2 * M * r / R : ℝ) : ℂ) * ((-(1 / (r : ℂ))) / (1 - z / (r : ℂ)))) z := by
    have h := (hasDerivAt_const z (1 : ℂ)).add (hlog.const_mul (((2 * M * r / R : ℝ) : ℂ)))
    rwa [zero_add] at h
  have hcpow : HasDerivAt
      (fun w : ℂ => (1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - w / (r : ℂ))) ^ ((1 : ℂ) / 2))
      ((1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))) ^ ((1 : ℂ) / 2 - 1) *
        ((1 : ℂ) / 2) *
        (((2 * M * r / R : ℝ) : ℂ) * ((-(1 / (r : ℂ))) / (1 - z / (r : ℂ))))) z := by
    have h := hu_deriv.cpow_const hu_slit (c := ((1 : ℂ) / 2))
    convert h using 1
    ring
  have hw_deriv : HasDerivAt (wComplex M r R)
      ((R : ℂ) * -((1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))) ^ ((1 : ℂ) / 2 - 1) *
        ((1 : ℂ) / 2) *
        (((2 * M * r / R : ℝ) : ℂ) * ((-(1 / (r : ℂ))) / (1 - z / (r : ℂ)))))) z := by
    have h := ((hasDerivAt_const z (1 : ℂ)).sub hcpow).const_mul (R : ℂ)
    rwa [zero_sub] at h
  convert hw_deriv using 1
  set u := 1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))
  have h_wsub : 1 - wComplex M r R z / (R : ℂ) = u ^ ((1 : ℂ) / 2) := by
    simp only [wComplex, u]
    field_simp [hR_ne]
    ring
  have h_cpow_half : u ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hu_ne]
    exact Complex.exp_ne_zero _
  have h_cpow_rel : u ^ ((1 : ℂ) / 2 - 1) = (u ^ ((1 : ℂ) / 2))⁻¹ := by
    rw [Complex.cpow_sub _ _ hu_ne, Complex.cpow_one, div_eq_mul_inv]
    have hsq : u ^ ((1 : ℂ) / 2) * u ^ ((1 : ℂ) / 2) = u := by
      rw [← Complex.cpow_add _ _ hu_ne]
      norm_num
    apply mul_left_cancel₀ h_cpow_half
    rw [mul_inv_cancel₀ h_cpow_half, ← mul_assoc, hsq, mul_inv_cancel₀ hu_ne]
  rw [h_wsub, h_cpow_rel]
  push_cast
  field_simp [hR_ne, hr_ne, h1_ne, h_cpow_half]

lemma wComplex_differentiableOn {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R) :
    DifferentiableOn ℂ (wComplex M r R) (Metric.ball (0 : ℂ) (majRadius M r R)) :=
  fun _ hz => (wComplex_hasDerivAt hM hr hR hz).differentiableAt.differentiableWithinAt

/-- Uniqueness of power series coefficients on a disk around `0`:
if `HasSum (fun n => u n * z ^ n) 0` on `Metric.ball 0 s₀` (`0 < s₀`) and
`Summable (fun n => ‖u n‖ * s₀ ^ n)`, then `u n = 0` for all `n`. -/
lemma eq_zero_of_hasSum_pow_eq_zero {u : ℕ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hsum : Summable (fun n => ‖u n‖ * s₀ ^ n))
    (hzero : ∀ z ∈ Metric.ball (0 : ℂ) s₀, HasSum (fun n => u n * z ^ n) 0) :
    ∀ n, u n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz0 := (hzero 0 (Metric.mem_ball_self hs₀)).tsum_eq
    cases n with
    | zero =>
      have : ∑' k : ℕ, u k * (0 : ℂ) ^ k = u 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; simp [hk]
      rw [← hz0, this]
    | succ n =>
      have hr₁_pos : 0 < s₀ / 2 := by positivity
      have hr₁_lt : s₀ / 2 < s₀ := by linarith
      have h_tend : Tendsto (fun t : ℝ => (u (n + 1) + (t : ℂ) *
          ∑' m : ℕ, u (n + 2 + m) * ((t : ℂ) ^ m))) (𝓝[>] 0) (𝓝 (u (n + 1))) := by
        have h_bnd : ∀ t ∈ Set.Ioo 0 (s₀ / 2),
            ‖∑' m : ℕ, u (n + 2 + m) * ((t : ℂ) ^ m)‖ ≤
              (∑' m : ℕ, ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m) := by
          intro t ht
          have hsumm_r₁ : Summable (fun m : ℕ => ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m) := by
            have hshift : Summable (fun m : ℕ => ‖u (m + (n + 2))‖ * s₀ ^ (m + (n + 2))) :=
              (summable_nat_add_iff (n + 2)).2 hsum
            refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_pos.le _))
              (fun m => ?_) (hshift.mul_left (s₀ ^ (n + 2))⁻¹)
            calc ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m
                ≤ ‖u (n + 2 + m)‖ * s₀ ^ m :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁_pos.le hr₁_lt.le _) (norm_nonneg _)
              _ = (s₀ ^ (n + 2))⁻¹ * (‖u (m + (n + 2))‖ * s₀ ^ (m + (n + 2))) := by
                  rw [add_comm m (n + 2)]
                  field_simp [hs₀.ne']
                  rw [pow_add, pow_add]
                  ring
          have hsumm_t : Summable (fun m : ℕ => ‖u (n + 2 + m) * ((t : ℂ) ^ m)‖) := by
            refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hsumm_r₁
            rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)
          calc ‖∑' m : ℕ, u (n + 2 + m) * ((t : ℂ) ^ m)‖
              ≤ ∑' m : ℕ, ‖u (n + 2 + m) * ((t : ℂ) ^ m)‖ := norm_tsum_le_tsum_norm hsumm_t
            _ ≤ ∑' m : ℕ, ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m :=
              hsumm_t.tsum_le_tsum (fun m => by
                rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)) hsumm_r₁
        have h_mul_zero : Tendsto (fun t : ℝ => (t : ℂ) * ∑' m : ℕ, u (n + 2 + m) * ((t : ℂ) ^ m))
            (𝓝[>] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (g := fun t : ℝ => t * ∑' m : ℕ, ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m)
            (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
          · filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with t ht
            rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
            exact mul_le_mul_of_nonneg_left (h_bnd t ht) ht.1.le
          · simpa using (continuous_id.tendsto' 0 0 rfl |>.mono_left nhdsWithin_le_nhds).mul_const
              (∑' m : ℕ, ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m)
        simpa using tendsto_const_nhds.add h_mul_zero
      have h_eq_zero : ∀ᶠ t : ℝ in 𝓝[>] 0,
          u (n + 1) + (t : ℂ) * ∑' m : ℕ, u (n + 2 + m) * ((t : ℂ) ^ m) = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with t ht
        have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) s₀ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg ht.1.le]
          exact ht.2.trans hr₁_lt
        have hts := (hzero (t : ℂ) ht_ball).tsum_eq
        have hsumm_tail : Summable (fun k : ℕ => u (n + 1 + k) * (t : ℂ) ^ (n + 1 + k)) := by
          have hshift1 : Summable (fun k : ℕ => ‖u (n + 1 + k)‖ * s₀ ^ (n + 1 + k)) := by
            convert (summable_nat_add_iff (n + 1)).2 hsum using 1
            ext k; rw [add_comm k (n + 1)]
          refine Summable.of_norm_bounded hshift1 fun k => ?_
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le (ht.2.trans hr₁_lt).le _) (norm_nonneg _)
        have hsplit : ∑' k : ℕ, u k * (t : ℂ) ^ k =
            (∑ k ∈ Finset.range (n + 1), u k * (t : ℂ) ^ k) +
              ∑' k : ℕ, u (n + 1 + k) * (t : ℂ) ^ (n + 1 + k) := by
          have hsumm_all : Summable (fun k : ℕ => u k * (t : ℂ) ^ k) :=
            (hzero (t : ℂ) ht_ball).summable
          convert (hsumm_all.sum_add_tsum_nat_add (n + 1)).symm using 2
          simp only [add_comm]
        rw [hsplit, Finset.sum_eq_zero (fun k hk => by
          rw [Finset.mem_range] at hk; rw [ih k hk, zero_mul]), zero_add] at hts
        have hsplit2 : ∑' k : ℕ, u (n + 1 + k) * (t : ℂ) ^ (n + 1 + k) =
            (t : ℂ) ^ (n + 1) * (u (n + 1) + (t : ℂ) * ∑' m : ℕ, u (n + 2 + m) * (t : ℂ) ^ m) := by
          rw [hsumm_tail.tsum_eq_zero_add]
          have hsumm_m : Summable (fun m : ℕ => u (n + 2 + m) * (t : ℂ) ^ m) := by
            refine Summable.of_norm_bounded (g := fun m : ℕ => ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m) ?_ fun m => ?_
            · have hshift : Summable (fun m : ℕ => ‖u (m + (n + 2))‖ * s₀ ^ (m + (n + 2))) :=
                (summable_nat_add_iff (n + 2)).2 hsum
              refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_pos.le _))
                (fun m => ?_) (hshift.mul_left (s₀ ^ (n + 2))⁻¹)
              calc ‖u (n + 2 + m)‖ * (s₀ / 2) ^ m
                  ≤ ‖u (n + 2 + m)‖ * s₀ ^ m :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁_pos.le hr₁_lt.le _) (norm_nonneg _)
                _ = (s₀ ^ (n + 2))⁻¹ * (‖u (m + (n + 2))‖ * s₀ ^ (m + (n + 2))) := by
                    rw [add_comm m (n + 2), pow_add]; field_simp [hs₀.ne']; rw [pow_add, pow_add]; ring
            · rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)
          have h1 : ∑' k : ℕ, u (n + 1 + (k + 1)) * (t : ℂ) ^ (n + 1 + (k + 1)) =
              (t : ℂ) ^ (n + 1) * ((t : ℂ) * ∑' m : ℕ, u (n + 2 + m) * (t : ℂ) ^ m) := by
            rw [← tsum_mul_left, ← tsum_mul_left]
            refine tsum_congr fun m => ?_
            rw [show n + 1 + (m + 1) = n + 2 + m by omega]
            ring
          rw [h1, Nat.add_zero, mul_add, mul_comm (u (n + 1))]
        rw [hsplit2] at hts
        have ht_ne : (t : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 ht.1.ne')
        exact mul_left_cancel₀ ht_ne (by simpa using hts.symm)
      exact tendsto_nhds_unique (h_tend.congr' (h_eq_zero.mono fun _ h => h)) tendsto_const_nhds

/-- Helper: if `HasSum (fun n => u n * z ^ n) (f z)` on `Metric.ball 0 ρ`, then
`Summable (fun n => ‖u n‖ * s ^ n)` for all `0 ≤ s < ρ`. -/
lemma summable_norm_mul_pow_of_ball {u : ℕ → ℂ} {f : ℂ → ℂ} {ρ s : ℝ}
    (hs0 : 0 ≤ s) (hsρ : s < ρ)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun n => u n * z ^ n) (f z)) :
    Summable (fun n => ‖u n‖ * s ^ n) := by
  obtain ⟨s', hs_s', hs'ρ⟩ := exists_between hsρ
  have hs'_pos : 0 < s' := hs0.trans_lt hs_s'
  have hs'_mem : (s' : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hs'_pos.le]
    exact hs'ρ
  have htend : Tendsto (fun n => ‖u n * (s' : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hf _ hs'_mem).summable.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs0 _))
    (fun n => ?_) ((summable_geometric_of_lt_one (div_nonneg hs0 hs'_pos.le)
      ((div_lt_one hs'_pos).2 hs_s')).mul_left (max C 0))
  have hle : ‖u n‖ * s' ^ n ≤ max C 0 := by
    refine le_trans ?_ (le_max_left C 0)
    have hmem : ‖u n * (s' : ℂ) ^ n‖ ∈ Set.range (fun k => ‖u k * (s' : ℂ) ^ k‖) := ⟨n, rfl⟩
    simpa only [norm_mul, norm_pow, Complex.norm_of_nonneg hs'_pos.le] using hC hmem
  calc ‖u n‖ * s ^ n = (‖u n‖ * s' ^ n) * (s / s') ^ n := by
        rw [div_pow]; field_simp [hs'_pos.ne']
    _ ≤ max C 0 * (s / s') ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg (div_nonneg hs0 hs'_pos.le) _)

/-- Taylor coefficients of `wComplex` agree with `majorantCoeff`. -/
theorem wComplex_taylor_eq_majorantCoeff {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R) :
    ∀ n, (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n (wComplex M r R) 0 = (majorantCoeff M r R n : ℂ) := by
  let ρ := majRadius M r R
  have hρ : 0 < ρ := majRadius_pos hM hr hR
  let w : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n (wComplex M r R) 0
  have hw_diff : DifferentiableOn ℂ (wComplex M r R) (Metric.ball 0 ρ) :=
    wComplex_differentiableOn hM hr hR
  have hw_taylor : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n => w n * z ^ n) (wComplex M r R z) := by
    intro z hz
    have H := Complex.hasSum_taylorSeries_on_ball hw_diff hz
    convert H using 1
    ext n
    simp only [sub_zero, smul_eq_mul, w]
    ring
  let d : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * w (n + 1)
  have hd_diff : DifferentiableOn ℂ (deriv (wComplex M r R)) (Metric.ball 0 ρ) :=
    (hw_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have hd_taylor : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n => d n * z ^ n) (deriv (wComplex M r R) z) := by
    intro z hz
    have H := Complex.hasSum_taylorSeries_on_ball hd_diff hz
    convert H using 1
    ext n
    simp only [d, w, sub_zero, smul_eq_mul, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    field_simp [hn1]
  -- Product identity: `(1 - wComplex z / R) * deriv wComplex z = M / (1 - z / r)` on `ball 0 ρ`
  have hw_prod_eq : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      (1 - wComplex M r R z / (R : ℂ)) * deriv (wComplex M r R) z =
        (M : ℂ) / (1 - z / (r : ℂ)) := by
    intro z hz
    rw [(wComplex_hasDerivAt hM hr hR hz).deriv]
    have hu_re : 0 < (1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))).re :=
      wComplex_u_re_pos hM hr hR (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have h_wsub_ne : 1 - wComplex M r R z / (R : ℂ) ≠ 0 := by
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      have h_wsub : 1 - wComplex M r R z / (R : ℂ) =
          (1 + ((2 * M * r / R : ℝ) : ℂ) * Complex.log (1 - z / (r : ℂ))) ^ ((1 : ℂ) / 2) := by
        simp only [wComplex]; field_simp [hR_ne]; ring
      rw [h_wsub, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (Or.inl hu_re))]
      exact Complex.exp_ne_zero _
    have h_Rw_ne : (R : ℂ) - wComplex M r R z ≠ 0 := by
      intro h0
      apply h_wsub_ne
      rw [show (1 : ℂ) - wComplex M r R z / (R : ℂ) = ((R : ℂ) - wComplex M r R z) / (R : ℂ) by
        field_simp [Complex.ofReal_ne_zero.2 hR.ne'], h0, zero_div]
    field_simp [h_wsub_ne, h_Rw_ne]
  have hw0 : w 0 = 0 := by
    have h := (hw_taylor 0 (Metric.mem_ball_self hρ)).tsum_eq
    have hsum0 : ∑' n : ℕ, w n * (0 : ℂ) ^ n = w 0 := by
      rw [tsum_eq_single 0] <;> simp +contextual
    have hwC0 : wComplex M r R 0 = 0 := by simp [wComplex]
    rw [hsum0, hwC0] at h
    exact h
  -- Equate coefficients of `(1 - w(z)/R) * w'(z)` with `M / (1 - z/r) = ∑ (M / r^n) z^n`
  have hs0_pos : 0 < ρ / 2 := by positivity
  have hs0_lt : ρ / 2 < ρ := by linarith
  have hw_summ : Summable (fun n => ‖w n‖ * (ρ / 2) ^ n) :=
    summable_norm_mul_pow_of_ball hs0_pos.le hs0_lt hw_taylor
  have hd_summ : Summable (fun n => ‖d n‖ * (ρ / 2) ^ n) :=
    summable_norm_mul_pow_of_ball hs0_pos.le hs0_lt hd_taylor
  let a1 : ℕ → ℂ := fun n => if n = 0 then 1 else -(w n / (R : ℂ))
  have ha1_taylor : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n => a1 n * z ^ n) (1 - wComplex M r R z / (R : ℂ)) := by
    intro z hz
    have h1 := (hw_taylor z hz).div_const (R : ℂ)
    have h2 : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) * z ^ n) 1 := by
      have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 :=
        hasSum_single 0 (fun n hn => by simp [hn])
      convert h0 using 1
      ext n; split_ifs <;> simp [*]
    have h3 := h2.sub h1
    convert h3 using 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a1, hw0]
    · simp [a1, hn0, div_eq_mul_inv, mul_comm, mul_left_comm]
  have ha1_summ : Summable (fun n => ‖a1 n‖ * (ρ / 2) ^ n) :=
    summable_norm_mul_pow_of_ball hs0_pos.le hs0_lt ha1_taylor
  have hgeom_taylor : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ => ((M : ℂ) / (r : ℂ) ^ n) * z ^ n) ((M : ℂ) / (1 - z / (r : ℂ))) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_r : ‖z / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_of_nonneg hr.le]
      exact (div_lt_one hr).2 (hz.trans (majRadius_lt hr))
    have hg := (hasSum_geometric_of_norm_lt_one hz_r).mul_left (M : ℂ)
    convert hg using 1
    · ext n; rw [div_pow, mul_div_assoc', mul_comm (M : ℂ), ← mul_div_assoc']
      ring
    · rw [div_eq_mul_inv]
  have hgeom_summ : Summable (fun n => ‖(M : ℂ) / (r : ℂ) ^ n‖ * (ρ / 2) ^ n) :=
    summable_norm_mul_pow_of_ball hs0_pos.le hs0_lt hgeom_taylor
  let u : ℕ → ℂ := fun n =>
    (∑ m ∈ Finset.range (n + 1), a1 m * d (n - m)) - (M : ℂ) / (r : ℂ) ^ n
  have hu_zero : ∀ z ∈ Metric.ball (0 : ℂ) (ρ / 2), HasSum (fun n => u n * z ^ n) 0 := by
    intro z hz
    have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball hs0_lt.le hz
    have ha1_z : Summable (fun n => ‖a1 n * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha1_summ
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((dist_zero_right z ▸ Metric.mem_ball.1 hz).le) _) (norm_nonneg _)
    have hd_z : Summable (fun n => ‖d n * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hd_summ
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((dist_zero_right z ▸ Metric.mem_ball.1 hz).le) _) (norm_nonneg _)
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha1_z hd_z
    rw [(ha1_taylor z hzρ).tsum_eq, (hd_taylor z hzρ).tsum_eq, hw_prod_eq z hzρ] at hprod
    have hprod_sum : HasSum (fun n => (∑ m ∈ Finset.range (n + 1), a1 m * d (n - m)) * z ^ n)
        ((M : ℂ) / (1 - z / (r : ℂ))) := by
      have hprod_norm : Summable (fun x : ℕ × ℕ => ‖a1 x.1 * z ^ x.1‖ * ‖d x.2 * z ^ x.2‖) :=
        ha1_z.mul_of_nonneg hd_z (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsumm_anti' : Summable (fun n : ℕ => (∑ m ∈ Finset.range (n + 1), a1 m * d (n - m)) * z ^ n) := by
        refine Summable.of_norm_bounded (summable_sum_mul_antidiagonal_of_summable_mul
          (f := fun i => ‖a1 i * z ^ i‖) (g := fun j => ‖d j * z ^ j‖) hprod_norm) fun n => ?_
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ‖a1 i * z ^ i‖ * ‖d j * z ^ j‖),
          Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [Finset.mem_range] at hm
        have hsub : m + (n - m) = n := by omega
        rw [norm_mul, norm_pow]
        calc ‖a1 m * d (n - m)‖ * ‖z‖ ^ n
            = (‖a1 m‖ * ‖z‖ ^ m) * (‖d (n - m)‖ * ‖z‖ ^ (n - m)) := by
              rw [norm_mul]
              conv_lhs => rhs; rw [← hsub, pow_add]
              ring
          _ ≤ ‖a1 m * z ^ m‖ * ‖d (n - m) * z ^ (n - m)‖ := by
              simp only [norm_mul, norm_pow]
              ring_nf
              exact le_rfl
      rw [hprod]
      convert hsumm_anti'.hasSum using 1
      refine tsum_congr fun n => ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a1 i * z ^ i) * (d j * z ^ j)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hsub : m + (n - m) = n := by omega
      calc a1 m * z ^ m * (d (n - m) * z ^ (n - m))
          = a1 m * d (n - m) * (z ^ m * z ^ (n - m)) := by ring
        _ = a1 m * d (n - m) * z ^ n := by
          conv_rhs => rhs; rw [← hsub, pow_add]
    simpa only [u, sub_mul, sub_self] using hprod_sum.sub (hgeom_taylor z hzρ)
  have hu_summ : Summable (fun n => ‖u n‖ * (ρ / 2) ^ n) := by
    have h_anti_summ : Summable (fun n => ‖∑ m ∈ Finset.range (n + 1), a1 m * d (n - m)‖ * (ρ / 2) ^ n) := by
      have hprod_norm : Summable (fun x : ℕ × ℕ => (‖a1 x.1‖ * (ρ / 2) ^ x.1) * (‖d x.2‖ * (ρ / 2) ^ x.2)) :=
        ha1_summ.mul_of_nonneg hd_summ (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs0_pos.le _))
          (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs0_pos.le _))
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs0_pos.le _))
        (fun n => ?_) (summable_sum_mul_antidiagonal_of_summable_mul
          (f := fun i => ‖a1 i‖ * (ρ / 2) ^ i) (g := fun j => ‖d j‖ * (ρ / 2) ^ j) hprod_norm)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (‖a1 i‖ * (ρ / 2) ^ i) * (‖d j‖ * (ρ / 2) ^ j))]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hs0_pos.le _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hsub : m + (n - m) = n := by omega
      rw [norm_mul]
      conv_lhs => rhs; rw [← hsub, pow_add]
      exact le_of_eq (by ring)
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs0_pos.le _))
      (fun n => ?_) (h_anti_summ.add hgeom_summ)
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hs0_pos.le _)).trans ?_
    rw [add_mul]
  have hu_eq := eq_zero_of_hasSum_pow_eq_zero hs0_pos hu_summ hu_zero
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [wComplex]
    | succ n =>
      have hu_n := sub_eq_zero.1 (hu_eq n)
      have h_anti : ∑ m ∈ Finset.range (n + 1), a1 m * d (n - m) =
          d n - (1 / (R : ℂ)) * ∑ m ∈ Finset.range (n + 1), w m * d (n - m) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun m => w m * d (n - m))]
        simp only [a1, ↓reduceIte, one_mul, Nat.sub_zero, hw0, zero_mul, add_zero]
        have h_tail : ∑ x ∈ Finset.range n, (if x + 1 = 0 then 1 else -(w (x + 1) / (R : ℂ))) * d (n - (x + 1)) =
            -(1 / (R : ℂ)) * ∑ x ∈ Finset.range n, w (x + 1) * d (n - (x + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          ring
        rw [h_tail]
        ring
      rw [h_anti, sub_eq_iff_eq_add] at hu_n
      have hd_rec : ((n + 1 : ℕ) : ℂ) * w (n + 1) =
          (M : ℂ) / (r : ℂ) ^ n + (1 / (R : ℂ)) * ∑ m ∈ Finset.range (n + 1),
            w m * (((n - m + 1 : ℕ) : ℂ) * w (n - m + 1)) := by
        dsimp only [d] at hu_n ⊢
        rw [hu_n]
      have hmaj_rec := congrArg (fun x : ℝ => (x : ℂ)) (majorantCoeff_succ_rec M r R hR.ne' n)
      push_cast at hmaj_rec
      have ih' : ∀ m < n + 1, w m = (majorantCoeff M r R m : ℂ) := fun m hm => ih m hm
      have hsum_eq : ∑ m ∈ Finset.range (n + 1), w m * (((n - m + 1 : ℕ) : ℂ) * w (n - m + 1)) =
          ∑ m ∈ Finset.range (n + 1), (majorantCoeff M r R m : ℂ) *
            ((((n - m : ℕ) : ℂ) + 1) * (majorantCoeff M r R (n - m + 1) : ℂ)) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', hw0, majorantCoeff_zero,
          Complex.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [ih' (m + 1) (by omega), ih' (n - (m + 1) + 1) (by omega)]
        push_cast
        rfl
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      exact mul_left_cancel₀ hn1 (by rw [hd_rec, hsum_eq, ← hmaj_rec]; push_cast; rfl)

/-- On `‖z‖ < majRadius M r R`, the majorant series `∑' n, majorantCoeff M r R n * ‖z‖ ^ n`
is summable and strictly less than `R`. -/
theorem majorant_summable_and_lt {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (majRadius M r R)) :
    Summable (fun n => majorantCoeff M r R n * ‖z‖ ^ n) ∧
      (∑' n, majorantCoeff M r R n * ‖z‖ ^ n) < R := by
  have hz_norm : ‖z‖ < majRadius M r R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzn_mem : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) (majRadius M r R) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg (norm_nonneg z)]
    exact hz_norm
  have hw_diff := wComplex_differentiableOn hM hr hR
  have htaylor := Complex.hasSum_taylorSeries_on_ball hw_diff hzn_mem
  have htaylor' : HasSum (fun n : ℕ => ((majorantCoeff M r R n * ‖z‖ ^ n : ℝ) : ℂ))
      (wComplex M r R (‖z‖ : ℂ)) := by
    convert htaylor using 1
    ext n
    have hcoeff := wComplex_taylor_eq_majorantCoeff hM hr hR n
    simp only [sub_zero, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← hcoeff]
    ring
  have hsumm_C : Summable (fun n : ℕ => ((majorantCoeff M r R n * ‖z‖ ^ n : ℝ) : ℂ)) :=
    htaylor'.summable
  have hsumm_R : Summable (fun n : ℕ => majorantCoeff M r R n * ‖z‖ ^ n) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.summable hsumm_C
  have hsum_eq : (∑' n : ℕ, majorantCoeff M r R n * ‖z‖ ^ n) = (wComplex M r R (‖z‖ : ℂ)).re := by
    rw [← htaylor'.tsum_eq]
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using (Complex.reCLM.map_tsum hsumm_C).symm
  refine ⟨hsumm_R, ?_⟩
  rw [hsum_eq]
  have hu_pos : 0 < 1 + (2 * M * r / R) * Real.log (1 - ‖z‖ / r) := by
    have hu_C := wComplex_u_re_pos hM hr hR
      (by simpa [Complex.norm_of_nonneg (norm_nonneg z)] using hz_norm :
        ‖(‖z‖ : ℂ)‖ < majRadius M r R)
    have h1_sub_pos : 0 < 1 - ‖z‖ / r := by
      have : ‖z‖ < r := hz_norm.trans (majRadius_lt hr)
      linarith [(div_lt_one hr).2 this]
    have hlog_eq : Complex.log (1 - (‖z‖ : ℂ) / (r : ℂ)) = (Real.log (1 - ‖z‖ / r) : ℂ) := by
      rw [show (1 - (‖z‖ : ℂ) / (r : ℂ)) = ((1 - ‖z‖ / r : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_log h1_sub_pos.le]
    simpa [hlog_eq] using hu_C
  have hw_eq_real : wComplex M r R (‖z‖ : ℂ) =
      ((R * (1 - Real.sqrt (1 + (2 * M * r / R) * Real.log (1 - ‖z‖ / r))) : ℝ) : ℂ) := by
    have h1_sub_pos : 0 < 1 - ‖z‖ / r := by
      have : ‖z‖ < r := hz_norm.trans (majRadius_lt hr)
      linarith [(div_lt_one hr).2 this]
    have hlog_eq : Complex.log (1 - (‖z‖ : ℂ) / (r : ℂ)) = (Real.log (1 - ‖z‖ / r) : ℂ) := by
      rw [show (1 - (‖z‖ : ℂ) / (r : ℂ)) = ((1 - ‖z‖ / r : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_log h1_sub_pos.le]
    simp only [wComplex, hlog_eq]
    rw [show (1 + ((2 * M * r / R : ℝ) : ℂ) * (Real.log (1 - ‖z‖ / r) : ℂ)) =
        ((1 + (2 * M * r / R) * Real.log (1 - ‖z‖ / r) : ℝ) : ℂ) by push_cast; ring,
      show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hu_pos.le, ← Real.sqrt_eq_rpow]
    push_cast
    rfl
  rw [hw_eq_real, Complex.ofReal_re]
  have hsqrt_pos : 0 < Real.sqrt (1 + (2 * M * r / R) * Real.log (1 - ‖z‖ / r)) :=
    Real.sqrt_pos.2 hu_pos
  nlinarith

/-- Convergence of the formal ODE solution series `∑' n, odeCoeff c n * z ^ n` on `Metric.ball 0 (majRadius M r R)`. -/
theorem cauchy_kowalevski_series_summable {c : ℕ → ℕ → ℂ} {M r R : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (majRadius M r R)) :
    Summable (fun n => odeCoeff c n * z ^ n) := by
  have hmaj := (majorant_summable_and_lt hM hr hR hz).1
  refine Summable.of_norm_bounded hmaj fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_odeCoeff_le hM.le hr hR hc n) (pow_nonneg (norm_nonneg _) _)

/-- The local analytic ODE solution `y(z) = ∑' n, odeCoeff c n * z ^ n`. -/
noncomputable def odeSol (c : ℕ → ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, odeCoeff c n * z ^ n

lemma odeSol_zero (c : ℕ → ℕ → ℂ) : odeSol c 0 = 0 := by
  unfold odeSol
  rw [tsum_eq_single 0]
  · simp [odeCoeff_zero]
  · intro n hn; simp [hn]

theorem odeSol_norm_lt {c : ℕ → ℕ → ℂ} {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (majRadius M r R)) :
    ‖odeSol c z‖ < R := by
  have hmaj := majorant_summable_and_lt hM hr hR hz
  have hsumm_norm : Summable (fun n => ‖odeCoeff c n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj.1
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_odeCoeff_le hM.le hr hR hc n) (pow_nonneg (norm_nonneg _) _)
  have hle : ‖odeSol c z‖ ≤ ∑' n, majorantCoeff M r R n * ‖z‖ ^ n := by
    calc ‖odeSol c z‖ ≤ ∑' n, ‖odeCoeff c n * z ^ n‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n, majorantCoeff M r R n * ‖z‖ ^ n :=
        hsumm_norm.tsum_le_tsum (fun n => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (norm_odeCoeff_le hM.le hr hR hc n) (pow_nonneg (norm_nonneg _) _)) hmaj.1
  exact hle.trans_lt hmaj.2

/-- Term-by-term power series for `y(z) ^ k` when `y(z) = ∑' n, s n * z ^ n` is absolutely summable. -/
lemma hasSum_pow_of_hasSum_powSeries {s : ℕ → ℂ} {z y : ℂ}
    (hs : Summable (fun n => ‖s n * z ^ n‖)) (hy : HasSum (fun n => s n * z ^ n) y) :
    ∀ k : ℕ, HasSum (fun d => powCoeff s k d * z ^ d) (y ^ k) ∧
      Summable (fun d => ‖powCoeff s k d * z ^ d‖) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero]
      have h0 : HasSum (fun d : ℕ => if d = 0 then (1 : ℂ) else 0) 1 :=
        hasSum_single 0 (fun d hd => by simp [hd])
      convert h0 using 1
      ext d; unfold powCoeff; split_ifs <;> simp [*]
    · refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
      have hd0 : d ≠ 0 := by simpa using hd
      simp [powCoeff, hd0]
  | succ k ih =>
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs ih.2
    rw [hy.tsum_eq, ih.1.tsum_eq, ← pow_succ'] at hprod
    have hsumm : Summable (fun d => ‖powCoeff s (k + 1) d * z ^ d‖) := by
      have hprod_norm : Summable (fun x : ℕ × ℕ => ‖s x.1 * z ^ x.1‖ * ‖powCoeff s k x.2 * z ^ x.2‖) :=
        hs.mul_of_nonneg ih.2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
        (summable_sum_mul_antidiagonal_of_summable_mul
          (f := fun i => ‖s i * z ^ i‖) (g := fun j => ‖powCoeff s k j * z ^ j‖) hprod_norm)
      simp only [powCoeff, Finset.sum_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ‖s i * z ^ i‖ * ‖powCoeff s k j * z ^ j‖)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [Finset.mem_range] at hm
      have hsub : m + (d - m) = d := by omega
      rw [norm_mul, norm_pow]
      calc ‖s m * powCoeff s k (d - m)‖ * ‖z‖ ^ d
          = (‖s m‖ * ‖z‖ ^ m) * (‖powCoeff s k (d - m)‖ * ‖z‖ ^ (d - m)) := by
            rw [norm_mul]
            conv_lhs => rhs; rw [← hsub, pow_add]
            ring
        _ ≤ ‖s m * z ^ m‖ * ‖powCoeff s k (d - m) * z ^ (d - m)‖ := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
    refine ⟨?_, hsumm⟩
    have hsumm' : Summable (fun d => powCoeff s (k + 1) d * z ^ d) := hsumm.of_norm
    rw [hprod]
    convert hsumm'.hasSum using 1
    refine tsum_congr fun d => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (s i * z ^ i) * (powCoeff s k j * z ^ j))]
    simp only [powCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hsub : m + (d - m) = d := by omega
    calc s m * z ^ m * (powCoeff s k (d - m) * z ^ (d - m))
        = s m * powCoeff s k (d - m) * (z ^ m * z ^ (d - m)) := by ring
      _ = s m * powCoeff s k (d - m) * z ^ d := by
          conv_rhs => rhs; rw [← hsub, pow_add]

lemma powCoeff_ofReal (b : ℕ → ℝ) :
    ∀ k d, powCoeff (fun m => (b m : ℂ)) k d = (powCoeffReal b k d : ℂ) := by
  intro k
  induction k with
  | zero => intro d; unfold powCoeff powCoeffReal; split_ifs <;> simp
  | succ k ih =>
    intro d
    simp only [powCoeff, powCoeffReal, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ih (d - m)]

private lemma hasSum_powCoeffReal {a : ℕ → ℝ} {δ : ℝ} (ha_nonneg : ∀ n, 0 ≤ a n) (hδ : 0 ≤ δ)
    (hsumm : Summable (fun n => a n * δ ^ n)) (k : ℕ) :
    HasSum (fun d => powCoeffReal a k d * δ ^ d) ((∑' n, a n * δ ^ n) ^ k) := by
  have h_c_summ : Summable (fun n => ‖(a n : ℂ) * (δ : ℂ) ^ n‖) := by
    simpa only [Complex.norm_mul, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (ha_nonneg _), Real.norm_of_nonneg hδ] using hsumm
  have h_c_sum : HasSum (fun n => (a n : ℂ) * (δ : ℂ) ^ n) ((∑' n, a n * δ ^ n : ℝ) : ℂ) := by
    simpa [Function.comp_def] using hsumm.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  have hC := (hasSum_pow_of_hasSum_powSeries h_c_summ h_c_sum k).1
  simpa [Function.comp_def, powCoeff_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using
    hC.map Complex.reCLM Complex.reCLM.continuous

private lemma hasSum_triple_diag {s : ℕ → ℂ} (hs0 : s 0 = 0) {c : ℕ → ℕ → ℂ} {z y : ℂ}
    (hpow_z : ∀ k : ℕ, HasSum (fun d => powCoeff s k d * z ^ d) (y ^ k) ∧
      Summable (fun d => ‖powCoeff s k d * z ^ d‖))
    (h_outer : Summable (fun jk : ℕ × ℕ => ∑' d, ‖c jk.1 jk.2 * powCoeff s jk.2 d * z ^ (jk.1 + d)‖)) :
    HasSum (fun n : ℕ => (∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1 - j), c j k * powCoeff s k (n - j)) * z ^ n)
      (∑' jk : ℕ × ℕ, c jk.1 jk.2 * z ^ jk.1 * y ^ jk.2) := by
  let F3 : ℕ × ℕ × ℕ → ℂ := fun p => c p.1 p.2.1 * powCoeff s p.2.1 p.2.2 * z ^ (p.1 + p.2.2)
  have h_inner_summ : ∀ jk : ℕ × ℕ, Summable (fun d => ‖F3 (jk.1, jk.2, d)‖) := by
    intro ⟨j, k⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
      ((hpow_z k).2.mul_left (‖c j k‖ * ‖z‖ ^ j))
    simp only [F3, norm_mul, norm_pow, pow_add]
    exact le_of_eq (by ring)
  have hF3_norm_pair : Summable (fun p : (ℕ × ℕ) × ℕ => ‖F3 (p.1.1, p.1.2, p.2)‖) :=
    (summable_prod_of_nonneg (f := fun p : (ℕ × ℕ) × ℕ => ‖F3 (p.1.1, p.1.2, p.2)‖)
      (fun _ => norm_nonneg _)).2 ⟨h_inner_summ, h_outer⟩
  have hF3_norm_summ : Summable (fun p : ℕ × ℕ × ℕ => ‖F3 p‖) :=
    (Equiv.prodAssoc ℕ ℕ ℕ).symm.summable_iff.2 hF3_norm_pair
  have hF3_summ : Summable F3 := hF3_norm_summ.of_norm
  have h_eq1 : (∑' p : ℕ × ℕ × ℕ, F3 p) = ∑' jk : ℕ × ℕ, c jk.1 jk.2 * z ^ jk.1 * y ^ jk.2 := by
    have hF3_assoc : Summable (fun p : (ℕ × ℕ) × ℕ => F3 (p.1.1, p.1.2, p.2)) :=
      (Equiv.prodAssoc ℕ ℕ ℕ).summable_iff.2 hF3_summ
    rw [← (Equiv.prodAssoc ℕ ℕ ℕ).tsum_eq F3]
    dsimp only [Equiv.prodAssoc, Equiv.coe_fn_mk]
    rw [hF3_assoc.tsum_prod' fun b => (h_inner_summ b).of_norm]
    refine tsum_congr fun jk => ?_
    have h_fac : ∑' d : ℕ, F3 (jk.1, jk.2, d) =
        c jk.1 jk.2 * z ^ jk.1 * ∑' d : ℕ, powCoeff s jk.2 d * z ^ d := by
      rw [← tsum_mul_left]
      refine tsum_congr fun d => ?_
      simp only [F3, pow_add]
      ring
    rw [h_fac, (hpow_z jk.2).1.tsum_eq]
  rw [← h_eq1]
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ × ℕ => p.1 + p.2.2)
  let f3_sig : (n : ℕ) → {p : ℕ × ℕ × ℕ // p.1 + p.2.2 = n} → ℂ := fun _ p => F3 p.1
  have hF3_sig : Summable (fun x : Σ n : ℕ, {p : ℕ × ℕ × ℕ // p.1 + p.2.2 = n} => f3_sig x.1 x.2) :=
    e.summable_iff.2 hF3_summ
  have h_fib : HasSum (fun n : ℕ => ∑' p : {p : ℕ × ℕ × ℕ // p.1 + p.2.2 = n}, f3_sig n p)
      (∑' p : ℕ × ℕ × ℕ, F3 p) := by
    rw [← e.tsum_eq F3]
    change HasSum (fun n : ℕ => ∑' p : {p : ℕ × ℕ × ℕ // p.1 + p.2.2 = n}, f3_sig n p)
      (∑' x : Σ n : ℕ, {p : ℕ × ℕ × ℕ // p.1 + p.2.2 = n}, f3_sig x.1 x.2)
    rw [hF3_sig.tsum_sigma' fun n => hF3_sig.comp_injective sigma_mk_injective]
    exact hF3_sig.sigma.hasSum
  refine h_fib.congr_fun fun n => ?_
  let S_sub : Finset {p : ℕ × ℕ × ℕ // p.1 + p.2.2 = n} :=
    (Finset.range (n + 1)).attach.biUnion fun ⟨j, hj⟩ =>
      (Finset.range (n + 1 - j)).map
        ⟨fun k => ⟨(j, k, n - j), by have := Finset.mem_range.1 hj; dsimp only; omega⟩,
          fun a b h => by cases h; rfl⟩
  rw [tsum_eq_sum (s := S_sub)]
  swap
  · intro ⟨⟨j, k, d⟩, hjd⟩ hp
    dsimp only at hjd
    have hk_ge : n + 1 - j ≤ k := by
      by_contra hlt
      rw [not_le] at hlt
      apply hp
      simp only [S_sub, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_range, Finset.mem_map,
        true_and, Subtype.exists]
      refine ⟨j, by omega, k, hlt, Subtype.ext ?_⟩
      change (j, k, n - j) = (j, k, d)
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have h_d_lt : d < k := by omega
    simp [f3_sig, F3, powCoeff_eq_zero_of_lt hs0 k d h_d_lt]
  rw [Finset.sum_biUnion]
  swap
  · intro ⟨j₁, _⟩ _ ⟨j₂, _⟩ _ hne s hs₁ hs₂ p hp
    have h1 := hs₁ hp
    have h2 := hs₂ hp
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨k₁, _, h1'⟩
    rcases h2 with ⟨k₂, _, h2'⟩
    have h12 : (j₁, k₁, n - j₁) = (j₂, k₂, n - j₂) := congrArg Subtype.val (h1'.trans h2'.symm)
    exact False.elim (hne (Subtype.ext (congrArg Prod.fst h12)))
  rw [Finset.sum_mul]
  rw [← Finset.sum_attach (Finset.range (n + 1)) fun j =>
    (∑ k ∈ Finset.range (n + 1 - j), c j k * powCoeff s k (n - j)) * z ^ n]
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.sum_map, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change c j k * powCoeff s k (n - j) * z ^ n =
    c j k * powCoeff s k (n - j) * z ^ (j + (n - j))
  rw [show j + (n - j) = n by omega]

/-- **Cauchy-Kowalevski ODE solution theorem**: on `Metric.ball 0 (majRadius M r R)`,
`odeSol c` is differentiable and satisfies `HasDerivAt (odeSol c) (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (odeSol c z) ^ p.2) z`. -/
theorem odeSol_hasDerivAt {c : ℕ → ℕ → ℂ} {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (majRadius M r R)) :
    HasDerivAt (odeSol c)
      (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (odeSol c z) ^ p.2) z := by
  let ρ := majRadius M r R
  have hz_norm : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨s, hzs, hsρ⟩ := exists_between hz_norm
  have hs_pos : 0 < s := (norm_nonneg z).trans_lt hzs
  obtain ⟨s', hss', hs'ρ⟩ := exists_between hsρ
  have hs'_pos : 0 < s' := hs_pos.trans hss'
  have hs'_mem : (s' : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hs'_pos.le]
    exact hs'ρ
  have hmaj_s' := (majorant_summable_and_lt hM hr hR hs'_mem).1
  have hmaj_s'_norm : Summable (fun n => majorantCoeff M r R n * s' ^ n) := by
    simpa only [Complex.norm_of_nonneg hs'_pos.le] using hmaj_s'
  -- Bound `‖n * odeCoeff c n * s ^ (n - 1)‖` using `majorantCoeff M r R n * s' ^ n`
  have h_deriv_summ : Summable (fun n : ℕ => (n : ℝ) * majorantCoeff M r R n * s ^ (n - 1)) := by
    have h_ratio_tend : Tendsto (fun n : ℕ => (n : ℝ) * (s / s') ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (div_nonneg hs_pos.le hs'_pos.le)
        ((div_lt_one hs'_pos).2 hss')
    obtain ⟨C, hC⟩ := h_ratio_tend.bddAbove_range
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (majorantCoeff_nonneg hM.le hr hR n)) (pow_nonneg hs_pos.le _)) (fun n => ?_)
      (hmaj_s'_norm.mul_left (max C 0 / s))
    cases n with
    | zero => simp
    | succ n =>
      have hle : ((n + 1 : ℕ) : ℝ) * (s / s') ^ (n + 1) ≤ max C 0 := by
        refine le_trans ?_ (le_max_left C 0)
        exact hC ⟨n + 1, rfl⟩
      rw [Nat.add_sub_cancel]
      calc ((n + 1 : ℕ) : ℝ) * majorantCoeff M r R (n + 1) * s ^ n
          = (max C 0 / s) * (majorantCoeff M r R (n + 1) * s' ^ (n + 1)) *
              (((n + 1 : ℕ) : ℝ) * (s / s') ^ (n + 1) / max C 0) := by
            by_cases hC0 : max C 0 = 0
            · have hpos : 0 < ((n + 1 : ℕ) : ℝ) * (s / s') ^ (n + 1) :=
                mul_pos (Nat.cast_pos.2 (Nat.succ_pos n)) (pow_pos (div_pos hs_pos hs'_pos) _)
              linarith
            · rw [div_pow]; field_simp [hs_pos.ne', hs'_pos.ne', hC0]; ring
        _ ≤ (max C 0 / s) * (majorantCoeff M r R (n + 1) * s' ^ (n + 1)) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (le_max_right C 0) hs_pos.le)
              (mul_nonneg (majorantCoeff_nonneg hM.le hr hR _) (pow_nonneg hs'_pos.le _)))
            rcases eq_or_lt_of_le (le_max_right C 0) with hC0 | hC0
            · simp [← hC0]
            · exact (div_le_one hC0).2 hle
        _ = (max C 0 / s) * (majorantCoeff M r R (n + 1) * s' ^ (n + 1)) := mul_one _
  have hderiv_raw := hasDerivAt_tsum_of_isPreconnected h_deriv_summ Metric.isOpen_ball
    (convex_ball (0 : ℂ) s).isPreconnected
    (g := fun n w => odeCoeff c n * w ^ n)
    (g' := fun n w => (n : ℂ) * odeCoeff c n * w ^ (n - 1))
    (fun n w _ => by
      simpa only [mul_assoc, mul_left_comm] using ((hasDerivAt_pow n w).const_mul (odeCoeff c n)))
    (fun n w hw => by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_odeCoeff_le hM.le hr hR hc n)
        (Nat.cast_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _)
          (majorantCoeff_nonneg hM.le hr hR n)))
    (Metric.mem_ball_self hs_pos)
    (cauchy_kowalevski_series_summable hM hr hR hc (Metric.mem_ball_self (majRadius_pos hM hr hR)))
    (by simpa [Metric.mem_ball, dist_zero_right] using hzs)
  have hderiv_shift : ∑' n : ℕ, (n : ℂ) * odeCoeff c n * z ^ (n - 1) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * odeCoeff c (n + 1) * z ^ n := by
    have hsumm_d : Summable (fun n : ℕ => (n : ℂ) * odeCoeff c n * z ^ (n - 1)) := by
      refine Summable.of_norm_bounded h_deriv_summ fun n => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_odeCoeff_le hM.le hr hR hc n)
        (Nat.cast_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hzs.le _)
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _)
          (majorantCoeff_nonneg hM.le hr hR n))
    rw [hsumm_d.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
  have hmaj_z := majorant_summable_and_lt hM hr hR hz
  have hy_norm_summ : Summable (fun n => ‖odeCoeff c n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj_z.1
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_odeCoeff_le hM.le hr hR hc n) (pow_nonneg (norm_nonneg _) _)
  have hy_hasSum : HasSum (fun n => odeCoeff c n * z ^ n) (odeSol c z) :=
    hy_norm_summ.of_norm.hasSum
  have hpow_z := hasSum_pow_of_hasSum_powSeries hy_norm_summ hy_hasSum
  have h_pow_maj : ∀ k d, ‖powCoeff (odeCoeff c) k d‖ ≤ powCoeffReal (majorantCoeff M r R) k d :=
    fun k d => norm_powCoeff_le k d fun m _ => norm_odeCoeff_le hM.le hr hR hc m
  have h_pow_sum_b := hasSum_powCoeffReal (majorantCoeff_nonneg hM.le hr hR) (norm_nonneg z) hmaj_z.1
  have h_inner_summ : ∀ jk : ℕ × ℕ,
      Summable (fun d => ‖c jk.1 jk.2 * powCoeff (odeCoeff c) jk.2 d * z ^ (jk.1 + d)‖) := by
    intro ⟨j, k⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
      ((hpow_z k).2.mul_left (‖c j k‖ * ‖z‖ ^ j))
    simp only [norm_mul, norm_pow, pow_add]
    exact le_of_eq (by ring)
  have h_outer_summ : Summable (fun jk : ℕ × ℕ =>
      ∑' d, ‖c jk.1 jk.2 * powCoeff (odeCoeff c) jk.2 d * z ^ (jk.1 + d)‖) := by
    have hr_lt : ‖z‖ / r < 1 := (div_lt_one hr).2 (hz_norm.trans (majRadius_lt hr))
    have hR_lt : (∑' n, majorantCoeff M r R n * ‖z‖ ^ n) / R < 1 :=
      (div_lt_one hR).2 hmaj_z.2
    have hW_nonneg : 0 ≤ ∑' n, majorantCoeff M r R n * ‖z‖ ^ n :=
      tsum_nonneg fun n => mul_nonneg (majorantCoeff_nonneg hM.le hr hR n) (pow_nonneg (norm_nonneg _) _)
    have hgeom2 : Summable (fun jk : ℕ × ℕ =>
        M * (‖z‖ / r) ^ jk.1 * ((∑' n, majorantCoeff M r R n * ‖z‖ ^ n) / R) ^ jk.2) :=
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le) hr_lt).mul_left M).mul_of_nonneg
        (summable_geometric_of_lt_one (div_nonneg hW_nonneg hR.le) hR_lt)
        (fun _ => mul_nonneg hM.le (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _))
        (fun _ => pow_nonneg (div_nonneg hW_nonneg hR.le) _)
    refine Summable.of_nonneg_of_le (fun jk => tsum_nonneg fun _ => norm_nonneg _)
      (fun ⟨j, k⟩ => ?_) hgeom2
    have h_term_le : ∀ d, ‖c j k * powCoeff (odeCoeff c) k d * z ^ (j + d)‖ ≤
        (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * (powCoeffReal (majorantCoeff M r R) k d * ‖z‖ ^ d) := by
      intro d
      simp only [norm_mul, norm_pow, pow_add]
      calc ‖c j k‖ * ‖powCoeff (odeCoeff c) k d‖ * (‖z‖ ^ j * ‖z‖ ^ d)
          ≤ (M / (r ^ j * R ^ k)) * powCoeffReal (majorantCoeff M r R) k d * (‖z‖ ^ j * ‖z‖ ^ d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hc j k) (h_pow_maj k d) (norm_nonneg _)
              (div_nonneg hM.le (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hR.le _)))) (by positivity)
        _ = (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * (powCoeffReal (majorantCoeff M r R) k d * ‖z‖ ^ d) := by ring
    have h_tsum_le : ∑' d, ‖c j k * powCoeff (odeCoeff c) k d * z ^ (j + d)‖ ≤
        (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * ((∑' n, majorantCoeff M r R n * ‖z‖ ^ n) ^ k) := by
      calc ∑' d, ‖c j k * powCoeff (odeCoeff c) k d * z ^ (j + d)‖
          ≤ ∑' d, (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * (powCoeffReal (majorantCoeff M r R) k d * ‖z‖ ^ d) :=
            (h_inner_summ (j, k)).tsum_le_tsum h_term_le
              ((h_pow_sum_b k).summable.mul_left (M / (r ^ j * R ^ k) * ‖z‖ ^ j))
        _ = (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * ∑' d, powCoeffReal (majorantCoeff M r R) k d * ‖z‖ ^ d :=
            tsum_mul_left
        _ = (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * ((∑' n, majorantCoeff M r R n * ‖z‖ ^ n) ^ k) := by
            rw [(h_pow_sum_b k).tsum_eq]
    refine h_tsum_le.trans_eq ?_
    rw [div_pow, div_pow]
    field_simp [hr.ne', hR.ne']
  have h_diag := hasSum_triple_diag (odeCoeff_zero c) hpow_z h_outer_summ
  have h_diag' : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * odeCoeff c (n + 1) * z ^ n)
      (∑' jk : ℕ × ℕ, c jk.1 jk.2 * z ^ jk.1 * (odeSol c z) ^ jk.2) := by
    convert h_diag using 1
    ext n
    rw [odeCoeff_succ]
  rw [← h_diag'.tsum_eq, ← hderiv_shift]
  exact hderiv_raw

theorem odeSol_analyticOnNhd {c : ℕ → ℕ → ℂ} {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k)) :
    AnalyticOnNhd ℂ (odeSol c) (Metric.ball (0 : ℂ) (majRadius M r R)) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (odeSol_hasDerivAt hM hr hR hc hz).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball

/-- **Cauchy-Kowalevski uniqueness theorem**: any analytic solution `y` on a preconnected open
neighborhood `U ⊆ Metric.ball 0 (majRadius M r R)` of `0` with `y 0 = 0` and
`∀ z ∈ U, HasDerivAt y (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (y z) ^ p.2) z`
equals `odeSol c` on `U`. -/
theorem cauchy_kowalevski_unique {c : ℕ → ℕ → ℂ} {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k))
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hU_sub : U ⊆ Metric.ball (0 : ℂ) (majRadius M r R))
    {y : ℂ → ℂ} (hy_an : AnalyticOnNhd ℂ y U) (hy0 : y 0 = 0)
    (hy_ode : ∀ z ∈ U, HasDerivAt y (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (y z) ^ p.2) z) :
    Set.EqOn y (odeSol c) U := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hU_open 0 h0U
  have hy_diff : DifferentiableOn ℂ y (Metric.ball (0 : ℂ) δ) :=
    (hy_an.mono hδ_ball).differentiableOn
  let yn : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n y 0
  have hy_taylor : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasSum (fun n => yn n * z ^ n) (y z) := by
    intro z hz
    have H := Complex.hasSum_taylorSeries_on_ball hy_diff hz
    convert H using 1
    ext n
    simp only [sub_zero, smul_eq_mul, yn]
    ring
  have hyn0 : yn 0 = 0 := by simp [yn, hy0]
  -- Choose `0 < δ₁ < δ` small enough that `∑' n, ‖yn n‖ * δ₁ ^ n < R` and `δ₁ < majRadius M r R`
  have hδ_half : 0 < δ / 2 := by positivity
  have hyn_summ_half : Summable (fun n => ‖yn n‖ * (δ / 2) ^ n) :=
    summable_norm_mul_pow_of_ball hδ_half.le (by linarith) hy_taylor
  -- Bound `∑' n, ‖yn n‖ * t ^ n` as `t → 0+`: since `yn 0 = 0`, it tends to `0 < R`!
  have htend_norm : Tendsto (fun t : ℝ => ∑' n : ℕ, ‖yn n‖ * t ^ n) (𝓝[>] 0) (𝓝 0) := by
    have h_eq : ∀ t ∈ Set.Ioo 0 (δ / 2),
        (∑' n : ℕ, ‖yn n‖ * t ^ n) = t * ∑' m : ℕ, ‖yn (m + 1)‖ * t ^ m := by
      intro t ht
      have hsumm_t : Summable (fun n : ℕ => ‖yn n‖ * t ^ n) :=
        summable_norm_mul_pow_of_ball ht.1.le (by linarith [ht.2]) hy_taylor
      rw [hsumm_t.tsum_eq_zero_add, hyn0, norm_zero, zero_mul, zero_add, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [pow_succ']
      ring
    have h_bnd : ∀ t ∈ Set.Ioo 0 (δ / 2),
        0 ≤ t * ∑' m : ℕ, ‖yn (m + 1)‖ * t ^ m ∧
          t * ∑' m : ℕ, ‖yn (m + 1)‖ * t ^ m ≤ t * ∑' m : ℕ, ‖yn (m + 1)‖ * (δ / 2) ^ m := by
      intro t ht
      have hsumm_m_half : Summable (fun m : ℕ => ‖yn (m + 1)‖ * (δ / 2) ^ m) := by
        have hshift := (summable_nat_add_iff 1).2 hyn_summ_half
        refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ_half.le _))
          (fun m => ?_) (hshift.mul_left (δ / 2)⁻¹)
        rw [pow_succ]
        exact le_of_eq (by field_simp [hδ_half.ne'])
      have hsumm_m_t : Summable (fun m : ℕ => ‖yn (m + 1)‖ * t ^ m) := by
        refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht.1.le _))
          (fun m => ?_) hsumm_m_half
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)
      refine ⟨mul_nonneg ht.1.le (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht.1.le _)),
        mul_le_mul_of_nonneg_left (hsumm_m_t.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht.1.le ht.2.le _) (norm_nonneg _)) hsumm_m_half) ht.1.le⟩
    refine squeeze_zero' (g := fun t : ℝ => t * ∑' m : ℕ, ‖yn (m + 1)‖ * (δ / 2) ^ m) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ_half] with t ht
      rw [h_eq t ht]
      exact (h_bnd t ht).1
    · filter_upwards [Ioo_mem_nhdsGT hδ_half] with t ht
      rw [h_eq t ht]
      exact (h_bnd t ht).2
    · simpa using (continuous_id.tendsto' 0 0 rfl |>.mono_left nhdsWithin_le_nhds).mul_const
        (∑' m : ℕ, ‖yn (m + 1)‖ * (δ / 2) ^ m)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_R⟩ :
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < min (δ / 2) (majRadius M r R) ∧
        (∑' n : ℕ, ‖yn n‖ * δ₁ ^ n) < R := by
    have hmem : Set.Iio R ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hR
    have hev := (htend_norm.eventually hmem).and (Ioo_mem_nhdsGT (lt_min hδ_half (majRadius_pos hM hr hR)))
    obtain ⟨δ₁, h1, h2⟩ := hev.exists
    exact ⟨δ₁, h2.1, h2.2, h1⟩
  have hδ₁_δ : δ₁ < δ := hδ₁_lt.trans_le ((min_le_left _ _).trans (by linarith))
  have hδ₁_ρ : δ₁ < majRadius M r R := hδ₁_lt.trans_le (min_le_right _ _)
  -- Prove `yn n = odeCoeff c n` by strong induction on `n`
  -- First, `deriv y` has Taylor series `∑' n, (n + 1) * yn (n + 1) * z ^ n` on `ball 0 δ₁`
  have hdy_diff : DifferentiableOn ℂ (deriv y) (Metric.ball (0 : ℂ) δ) :=
    (hy_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have hdy_taylor : ∀ z ∈ Metric.ball (0 : ℂ) δ,
      HasSum (fun n => ((n + 1 : ℕ) : ℂ) * yn (n + 1) * z ^ n) (deriv y z) := by
    intro z hz
    have H := Complex.hasSum_taylorSeries_on_ball hdy_diff hz
    convert H using 1
    ext n
    simp only [yn, sub_zero, smul_eq_mul, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    field_simp [hn1]
  -- Also on `ball 0 δ₁`, `∑' p, c p.1 p.2 * z^p.1 * (y z)^p.2 = ∑' n, (∑ j ≤ n, ∑ k ≤ n - j, c j k * powCoeff yn k (n - j)) * z^n`
  have h_ode_taylor : ∀ z ∈ Metric.ball (0 : ℂ) δ₁,
      HasSum (fun n : ℕ => (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j),
        c j k * powCoeff yn k (n - j)) * z ^ n) (deriv y z) := by
    intro z hz
    have hz_δ : z ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball hδ₁_δ.le hz
    have hz_U : z ∈ U := hδ_ball hz_δ
    have hz_norm : ‖z‖ < δ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [(hy_ode z hz_U).deriv]
    have hy_norm_z : Summable (fun n => ‖yn n * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_norm_mul_pow_of_ball hδ₁_pos.le hδ₁_δ hy_taylor)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_norm.le _) (norm_nonneg _)
    have hy_hasSum_z := hy_taylor z hz_δ
    have hpow_z := hasSum_pow_of_hasSum_powSeries hy_norm_z hy_hasSum_z
    let F3 : ℕ × ℕ × ℕ → ℂ := fun p => c p.1 p.2.1 * powCoeff yn p.2.1 p.2.2 * z ^ (p.1 + p.2.2)
    have h_inner_summ : ∀ jk : ℕ × ℕ, Summable (fun d => ‖F3 (jk.1, jk.2, d)‖) := by
      intro ⟨j, k⟩
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
        ((hpow_z k).2.mul_left (‖c j k‖ * ‖z‖ ^ j))
      simp only [F3, norm_mul, norm_pow, pow_add]
      exact le_of_eq (by ring)
    have h_outer_summ : Summable (fun jk : ℕ × ℕ => ∑' d, ‖F3 (jk.1, jk.2, d)‖) := by
      have hr_lt : ‖z‖ / r < 1 := (div_lt_one hr).2 ((hz_norm.trans hδ₁_ρ).trans (majRadius_lt hr))
      have hW_nonneg : 0 ≤ ∑' n, ‖yn n‖ * δ₁ ^ n :=
        tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ₁_pos.le _)
      have hR_lt : (∑' n, ‖yn n‖ * δ₁ ^ n) / R < 1 := (div_lt_one hR).2 hδ₁_R
      have hgeom2 : Summable (fun jk : ℕ × ℕ =>
          M * (‖z‖ / r) ^ jk.1 * ((∑' n, ‖yn n‖ * δ₁ ^ n) / R) ^ jk.2) :=
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le) hr_lt).mul_left M).mul_of_nonneg
          (summable_geometric_of_lt_one (div_nonneg hW_nonneg hR.le) hR_lt)
          (fun _ => mul_nonneg hM.le (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _))
          (fun _ => pow_nonneg (div_nonneg hW_nonneg hR.le) _)
      have h_pow_norm_sum := hasSum_powCoeffReal (fun _ => norm_nonneg _) hδ₁_pos.le
        (summable_norm_mul_pow_of_ball hδ₁_pos.le hδ₁_δ hy_taylor)
      refine Summable.of_nonneg_of_le (fun jk => tsum_nonneg fun _ => norm_nonneg _)
        (fun ⟨j, k⟩ => ?_) hgeom2
      have h_term_le : ∀ d, ‖c j k * powCoeff yn k d * z ^ (j + d)‖ ≤
          (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * (powCoeffReal (fun m => ‖yn m‖) k d * δ₁ ^ d) := by
        intro d
        simp only [norm_mul, norm_pow, pow_add]
        calc ‖c j k‖ * ‖powCoeff yn k d‖ * (‖z‖ ^ j * ‖z‖ ^ d)
            ≤ (M / (r ^ j * R ^ k)) * powCoeffReal (fun m => ‖yn m‖) k d * (‖z‖ ^ j * δ₁ ^ d) :=
              mul_le_mul (mul_le_mul (hc j k) (norm_powCoeff_le k d fun _ _ => le_rfl)
                (norm_nonneg _) (div_nonneg hM.le (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hR.le _))))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_norm.le _)
                  (pow_nonneg (norm_nonneg _) _))
                (by positivity) (mul_nonneg (div_nonneg hM.le (mul_nonneg (pow_nonneg hr.le _)
                  (pow_nonneg hR.le _))) (powCoeffReal_nonneg (fun _ => norm_nonneg _) _ _))
          _ = (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * (powCoeffReal (fun m => ‖yn m‖) k d * δ₁ ^ d) := by ring
      have h_tsum_le : ∑' d, ‖c j k * powCoeff yn k d * z ^ (j + d)‖ ≤
          (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * ((∑' n, ‖yn n‖ * δ₁ ^ n) ^ k) := by
        calc ∑' d, ‖c j k * powCoeff yn k d * z ^ (j + d)‖
            ≤ ∑' d, (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * (powCoeffReal (fun m => ‖yn m‖) k d * δ₁ ^ d) :=
              (h_inner_summ (j, k)).tsum_le_tsum h_term_le
                ((h_pow_norm_sum k).summable.mul_left (M / (r ^ j * R ^ k) * ‖z‖ ^ j))
          _ = (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * ∑' d, powCoeffReal (fun m => ‖yn m‖) k d * δ₁ ^ d :=
              tsum_mul_left
          _ = (M / (r ^ j * R ^ k) * ‖z‖ ^ j) * ((∑' n, ‖yn n‖ * δ₁ ^ n) ^ k) := by
              rw [(h_pow_norm_sum k).tsum_eq]
      refine h_tsum_le.trans_eq ?_
      rw [div_pow, div_pow]
      field_simp [hr.ne', hR.ne']
    exact hasSum_triple_diag hyn0 hpow_z h_outer_summ
  -- Equate `((n + 1 : ℕ) : ℂ) * yn (n + 1)` with `∑ j ≤ n, ∑ k ≤ n - j, c j k * powCoeff yn k (n - j)`
  have h_rec : ∀ n, ((n + 1 : ℕ) : ℂ) * yn (n + 1) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j), c j k * powCoeff yn k (n - j) := by
    let δ₂ : ℝ := δ₁ / 2
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hδ₂_lt : δ₂ < δ₁ := half_lt_self hδ₁_pos
    let v : ℕ → ℂ := fun n =>
      ((n + 1 : ℕ) : ℂ) * yn (n + 1) -
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j), c j k * powCoeff yn k (n - j)
    have hv_zero : ∀ z ∈ Metric.ball (0 : ℂ) δ₂, HasSum (fun n => v n * z ^ n) 0 := by
      intro z hz
      have hz₁ : z ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hδ₂_lt.le hz
      have hz_δ : z ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball hδ₁_δ.le hz₁
      simpa only [v, sub_mul, sub_self] using (hdy_taylor z hz_δ).sub (h_ode_taylor z hz₁)
    have hv_summ : Summable (fun n => ‖v n‖ * δ₂ ^ n) := by
      have h1 : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * yn (n + 1)‖ * δ₂ ^ n) :=
        summable_norm_mul_pow_of_ball hδ₂_pos.le (hδ₂_lt.trans hδ₁_δ) hdy_taylor
      have h2 : Summable (fun n => ‖∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - j),
          c j k * powCoeff yn k (n - j)‖ * δ₂ ^ n) :=
        summable_norm_mul_pow_of_ball hδ₂_pos.le hδ₂_lt h_ode_taylor
      refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ₂_pos.le _))
        (fun n => ?_) (h1.add h2)
      refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hδ₂_pos.le _)).trans ?_
      rw [add_mul]
    intro n
    exact sub_eq_zero.1 (eq_zero_of_hasSum_pow_eq_zero hδ₂_pos hv_summ hv_zero n)
  have hyn_eq : ∀ n, yn n = odeCoeff c n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [hyn0, odeCoeff_zero]
      | succ n =>
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        apply mul_left_cancel₀ hn1
        rw [h_rec n, odeCoeff_succ]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mem_range] at hj
        congr 1
        exact powCoeff_eq_of_eq_on k (n - j) fun m hm => ih m (by omega)
  -- Therefore `y` agrees with `odeSol c` on `ball 0 δ₁`
  have heq_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ₁, y z = odeSol c z := by
    intro z hz
    have h1 := (hy_taylor z (Metric.ball_subset_ball hδ₁_δ.le hz)).tsum_eq
    rw [← h1]
    unfold odeSol
    refine tsum_congr fun n => ?_
    rw [hyn_eq n]
  have hsol_an : AnalyticOnNhd ℂ (odeSol c) U :=
    (odeSol_analyticOnNhd hM hr hR hc).mono hU_sub
  refine hy_an.eqOn_of_preconnected_of_frequently_eq hsol_an hU_conn h0U ?_
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), y z = odeSol c z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ₁_pos] with z hz
    exact heq_ball z hz
  exact (hev.filter_mono nhdsWithin_le_nhds).frequently

/-- **Cauchy-Kowalevski theorem** (`Q1614464`): for analytic right-hand side
`F(t, y) = ∑' p : ℕ × ℕ, c p.1 p.2 * t ^ p.1 * y ^ p.2` with Cauchy majorant bound
`‖c j k‖ ≤ M / (r ^ j * R ^ k)` (`M, r, R > 0`), there exists a unique analytic solution `y`
on `Metric.ball 0 (majRadius M r R)` with `y 0 = 0`, `‖y z‖ < R`, and `y'(z) = F(z, y(z))`. -/
theorem cauchy_kowalevski {c : ℕ → ℕ → ℂ} {M r R : ℝ} (hM : 0 < M) (hr : 0 < r) (hR : 0 < R)
    (hc : ∀ j k, ‖c j k‖ ≤ M / (r ^ j * R ^ k)) :
    ∃ y : ℂ → ℂ,
      AnalyticOnNhd ℂ y (Metric.ball (0 : ℂ) (majRadius M r R)) ∧
      y 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (majRadius M r R), ‖y z‖ < R) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (majRadius M r R),
        HasDerivAt y (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (y z) ^ p.2) z) ∧
      (∀ y' : ℂ → ℂ, AnalyticOnNhd ℂ y' (Metric.ball (0 : ℂ) (majRadius M r R)) → y' 0 = 0 →
        (∀ z ∈ Metric.ball (0 : ℂ) (majRadius M r R),
          HasDerivAt y' (∑' p : ℕ × ℕ, c p.1 p.2 * z ^ p.1 * (y' z) ^ p.2) z) →
        Set.EqOn y' y (Metric.ball (0 : ℂ) (majRadius M r R))) := by
  refine ⟨odeSol c, odeSol_analyticOnNhd hM hr hR hc, odeSol_zero c,
    fun z hz => odeSol_norm_lt hM hr hR hc hz,
    fun z hz => odeSol_hasDerivAt hM hr hR hc hz, ?_⟩
  intro y' hy'_an hy'0 hy'_ode
  exact cauchy_kowalevski_unique hM hr hR hc Metric.isOpen_ball
    (convex_ball (0 : ℂ) (majRadius M r R)).isPreconnected
    (Metric.mem_ball_self (majRadius_pos hM hr hR)) (Set.Subset.refl _) hy'_an hy'0 hy'_ode

end CauchyKowalevski
