module

public import Mathlib

public section

/-!
# Kronecker's theorem (Diophantine approximation)

This file proves **Kronecker's theorem** on simultaneous inhomogeneous Diophantine approximation
(`Q848810`), via Harald Bohr's trigonometric-polynomial / mean-square proof:

* `KroneckerApproximation.kronecker_approximation`: if `1, θ_1, ..., θ_n ∈ ℝ` are
  `ℚ`-linearly independent (`LinearIndependent ℚ (Fin.cons 1 θ)`), then for any `α : Fin n → ℝ`
  and `ε > 0`, there exist `q : ℤ` and `p : Fin n → ℤ` such that
  `∀ i, |q * θ i - p i - α i| < ε`.
* `KroneckerApproximation.kronecker_approximation_1d`: the 1D specialization for any
  `Irrational θ`.
* `KroneckerApproximation.denseRange_torus`: density of `{ (q * θ_i mod 1) | q ∈ ℤ }` in
  `Fin n → AddCircle (1 : ℝ)`.
-/

namespace KroneckerApproximation

noncomputable section

open Complex Real

/-- If `1, θ_0, ..., θ_{n-1}` are `ℚ`-linearly independent and `k : Fin n → ℤ` satisfies
`∑ i, (k i : ℝ) * θ i ∈ Set.range ((↑) : ℤ → ℝ)`, then `k = 0`. -/
private lemma int_comb_mem_int_eq_zero {n : ℕ} {θ : Fin n → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) {k : Fin n → ℤ}
    (hk : ∃ m : ℤ, ∑ i, (k i : ℝ) * θ i = (m : ℝ)) : k = 0 := by
  obtain ⟨m, hm⟩ := hk
  let c : Fin (n + 1) → ℚ := Fin.cons (-m : ℚ) (fun i => (k i : ℚ))
  have hsum : ∑ j : Fin (n + 1), c j • (Fin.cons (α := fun _ => ℝ) (1 : ℝ) θ) j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, mul_one]
    push_cast
    linarith
  have hc := (Fintype.linearIndependent_iff.mp hli) c hsum
  ext i
  have hci := hc i.succ
  simp only [c, Fin.cons_succ, Int.cast_eq_zero] at hci
  exact hci

/-- Geometric sum bound on the unit circle: if `exp (2 * π * I * r) ≠ 1`, then for all `M : ℕ`,
`‖∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), exp (2 * π * I * (t : ℝ) * r)‖ ≤ 2 / ‖exp (2 * π * I * r) - 1‖`. -/
private lemma norm_geom_sum_Ico_le {r : ℝ} (hr : Complex.exp (2 * π * I * r) ≠ 1) (M : ℕ) :
    ‖∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
        Complex.exp (2 * π * I * (t : ℝ) * r)‖ ≤
      2 / ‖Complex.exp (2 * π * I * r) - 1‖ := by
  let z : ℂ := Complex.exp (2 * π * I * r)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show (2 : ℂ) * π * I * r = ((2 * π * r : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum_eq : ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
        Complex.exp (2 * π * I * (t : ℝ) * r) =
      Complex.exp (2 * π * I * (-(M : ℤ) : ℝ) * r) * ∑ k ∈ Finset.range (2 * M + 1), z ^ k := by
    have hbij : Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1) =
        (Finset.range (2 * M + 1)).image (fun k : ℕ => -(M : ℤ) + (k : ℤ)) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨(t + M).toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hbij, Finset.sum_image (fun a _ b _ hab => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [z]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsum_eq, norm_mul]
  have hpref : ‖Complex.exp (2 * π * I * (-(M : ℤ) : ℝ) * r)‖ = 1 := by
    rw [show (2 : ℂ) * π * I * (-(M : ℤ) : ℝ) * r = ((2 * π * (-(M : ℤ) : ℝ) * r : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hpref, one_mul, geom_sum_eq hr, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ (2 * M + 1) - 1‖ ≤ ‖z ^ (2 * M + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow, norm_one]
    _ = 2 := by norm_num

/-- Average of `exp (2 * π * I * t * r)` over `[-M, M]` tends to `0` when `exp (2 * π * I * r) ≠ 1`. -/
private lemma tendsto_avg_exp_eq_zero {r : ℝ} (hr : Complex.exp (2 * π * I * r) ≠ 1) :
    Filter.Tendsto (fun M : ℕ =>
        (1 / ((2 * M + 1 : ℕ) : ℝ)) •
          ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
            Complex.exp (2 * π * I * (t : ℝ) * r))
      Filter.atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let C : ℝ := 2 / ‖Complex.exp (2 * π * I * r) - 1‖
  have hC : 0 ≤ C := div_nonneg (by norm_num) (norm_nonneg _)
  refine squeeze_zero (g := fun M : ℕ => C / ((2 * M + 1 : ℕ) : ℝ))
    (fun M => norm_nonneg _) (fun M => ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle := norm_geom_sum_Ico_le hr M
    calc (1 / ((2 * M + 1 : ℕ) : ℝ)) *
          ‖∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), Complex.exp (2 * π * I * (t : ℝ) * r)‖
        ≤ (1 / ((2 * M + 1 : ℕ) : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C / ((2 * M + 1 : ℕ) : ℝ) := by ring
  · have h1 : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / ((2 * (M : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have h2M : Filter.Tendsto (fun M : ℕ => 2 * M) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun M : ℕ => Nat.le_mul_of_pos_left M (by decide)) Filter.tendsto_id
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h2M
      exact ht.congr (fun M => by simp [Nat.cast_mul, Nat.cast_ofNat])
    have h2 : Filter.Tendsto (fun M : ℕ => C * (1 / ((2 * (M : ℝ) + 1)))) Filter.atTop (nhds 0) := by
      simpa using Filter.Tendsto.const_mul C h1
    exact h2.congr (fun M => by
      dsimp only [C]
      push_cast
      ring)

/-- Polynomial expansion of `(1 + ∑ i : Fin n, a i) ^ P` with nonnegative real coefficients
summing to `(n + 1) ^ P` and support of cardinality at most `(P + 1) ^ n`. -/
private lemma exists_poly_expansion (n P : ℕ) :
    ∃ (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ),
      S.card ≤ (P + 1) ^ n ∧
      (∀ k ∈ S, 0 ≤ c k) ∧
      (∑ k ∈ S, c k = ((n + 1 : ℝ)) ^ P) ∧
      (∀ a : Fin n → ℂ,
        (1 + ∑ i : Fin n, a i) ^ P =
          ∑ k ∈ S, (c k : ℂ) * ∏ i : Fin n, (a i) ^ (k i)) := by
  induction n generalizing P with
  | zero =>
    refine ⟨{0}, fun _ => 1, by simp, fun _ _ => zero_le_one, by simp, fun a => ?_⟩
    simp
  | succ n ih =>
    let T_fun : ℕ → Finset (Fin n → ℕ) := fun m => (ih m).choose
    let c_fun : ℕ → (Fin n → ℕ) → ℝ := fun m => (ih m).choose_spec.choose
    let snoc : ℕ → (Fin n → ℕ) → (Fin (n + 1) → ℕ) := fun m k => Fin.snoc k (P - m)
    let S : Finset (Fin (n + 1) → ℕ) :=
      (Finset.range (P + 1)).biUnion fun m =>
        (T_fun m).image (snoc m)
    let c : (Fin (n + 1) → ℕ) → ℝ := fun k' =>
      let m := P - k' (Fin.last n)
      if k' (Fin.last n) ≤ P ∧ Fin.init k' ∈ T_fun m then
        (Nat.choose P m : ℝ) * c_fun m (Fin.init k')
      else 0
    have hsnoc_inj : ∀ m, Function.Injective (snoc m) := by
      intro m k₁ k₂ heq
      ext i
      have := congrFun heq i.castSucc
      simpa [snoc, Fin.snoc_castSucc] using this
    have hdisj : ∀ m₁ ∈ Finset.range (P + 1), ∀ m₂ ∈ Finset.range (P + 1), m₁ ≠ m₂ →
        Disjoint ((T_fun m₁).image (snoc m₁)) ((T_fun m₂).image (snoc m₂)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      rw [Finset.disjoint_left]
      intro k' hk₁ hk₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hk₁
      obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hk₂
      have hlast := congrFun heq (Fin.last n)
      simp only [snoc, Fin.snoc_last] at hlast
      have hm₁_le : m₁ ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
      have hm₂_le : m₂ ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
      omega
    have hinit_snoc : ∀ (k : Fin n → ℕ) (r : ℕ), Fin.init (Fin.snoc (α := fun _ => ℕ) k r) = k := by
      intro k r; ext i; simp [Fin.init, Fin.snoc_castSucc]
    refine ⟨S, c, ?_, ?_, ?_, ?_⟩
    · calc S.card ≤ ∑ m ∈ Finset.range (P + 1), ((T_fun m).image (snoc m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ m ∈ Finset.range (P + 1), (P + 1) ^ n := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.card_image_of_injective _ (hsnoc_inj m)]
            have hm_le : m ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            calc (T_fun m).card ≤ (m + 1) ^ n := (ih m).choose_spec.choose_spec.1
              _ ≤ (P + 1) ^ n := Nat.pow_le_pow_left (by omega) n
        _ = (P + 1) * (P + 1) ^ n := by simp
        _ = (P + 1) ^ (n + 1) := by ring
    · intro k' _
      dsimp only [c]
      split_ifs with hcond
      · exact mul_nonneg (Nat.cast_nonneg _) ((ih _).choose_spec.choose_spec.2.1 _ hcond.2)
      · exact le_rfl
    · rw [Finset.sum_biUnion hdisj]
      have hterm : ∀ m ∈ Finset.range (P + 1),
          (∑ k' ∈ (T_fun m).image (snoc m), c k') =
            (Nat.choose P m : ℝ) * ((n + 1 : ℝ)) ^ m := by
        intro m hm
        have hm_le : m ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Finset.sum_image (fun a _ b _ hab => hsnoc_inj m hab)]
        have hsub : ∀ k ∈ T_fun m, c (snoc m k) = (Nat.choose P m : ℝ) * c_fun m k := by
          intro k hk
          dsimp only [c, snoc]
          simp only [Fin.snoc_last]
          have hsub_eq : P - (P - m) = m := Nat.sub_sub_self hm_le
          have hle : P - m ≤ P := Nat.sub_le P m
          simp only [hle, hsub_eq, hinit_snoc, hk, and_self, ↓reduceIte]
        rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, (ih m).choose_spec.choose_spec.2.2.1]
      rw [Finset.sum_congr rfl hterm]
      have hbin := add_pow ((n + 1 : ℝ)) (1 : ℝ) P
      simp only [one_pow, mul_one] at hbin
      push_cast
      rw [hbin]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    · intro a
      rw [Fin.sum_univ_castSucc, ← add_assoc, add_pow]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.sum_image (fun x _ y _ hxy => hsnoc_inj m hxy)]
      have hih_m := (ih m).choose_spec.choose_spec.2.2.2 (fun i => a i.castSucc)
      rw [hih_m, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      dsimp only [c, snoc]
      simp only [Fin.snoc_last, hinit_snoc]
      have hsub_eq : P - (P - m) = m := Nat.sub_sub_self hm_le
      have hle : P - m ≤ P := Nat.sub_le P m
      simp only [hle, hsub_eq, hk, and_self, ↓reduceIte]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      ring

/-- **Kronecker's theorem** on simultaneous inhomogeneous Diophantine approximation (`Q848810`):
if `1, θ_0, ..., θ_{n-1} ∈ ℝ` are `ℚ`-linearly independent, then for any `α : Fin n → ℝ` and `ε > 0`,
there exist `q : ℤ` and `p : Fin n → ℤ` such that `|q * θ i - p i - α i| < ε` for all `i`. -/
theorem kronecker_approximation (n : ℕ) (θ α : Fin n → ℝ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℤ) (p : Fin n → ℤ), ∀ i, |(q : ℝ) * θ i - (p i : ℝ) - α i| < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0⟩
  let F : ℤ → ℂ := fun q =>
    1 + ∑ i : Fin n, Complex.exp (2 * π * I * ((q : ℝ) * θ i - α i))
  have hF_le : ∀ q : ℤ, ‖F q‖ ≤ (n + 1 : ℝ) := by
    intro q
    calc ‖F q‖ = ‖(1 : ℂ) + ∑ i : Fin n, Complex.exp (2 * π * I * ((q : ℝ) * θ i - α i))‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ i : Fin n, Complex.exp (2 * π * I * ((q : ℝ) * θ i - α i))‖ := norm_add_le _ _
      _ ≤ 1 + ∑ i : Fin n, ‖Complex.exp (2 * π * I * ((q : ℝ) * θ i - α i))‖ :=
          add_le_add (by simp) (norm_sum_le _ _)
      _ = 1 + ∑ _i : Fin n, (1 : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (2 : ℂ) * π * I * ((q : ℝ) * θ i - α i) =
            ((2 * π * ((q : ℝ) * θ i - α i) : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
      _ = (n + 1 : ℝ) := by simp [add_comm]
  let δ : ℝ := min 1 (ε ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos hε)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_sq : δ ≤ ε ^ 2 := min_le_right _ _
  have hex_q : ∃ q : ℤ, (n + 1 : ℝ) - δ < ‖F q‖ := by
    by_contra hno
    push Not at hno
    let M₀ : ℝ := (n + 1 : ℝ) - δ
    have hM₀_nonneg : 0 ≤ M₀ := by
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    have hM₀_lt : M₀ < (n + 1 : ℝ) := by linarith
    have hpow_le : ∀ P : ℕ, ((n + 1 : ℝ)) ^ (2 * P) ≤ ((P + 1 : ℝ)) ^ n * M₀ ^ (2 * P) := by
      intro P
      obtain ⟨S, c, hS_card, hc_nonneg, hc_sum, hpoly⟩ := exists_poly_expansion n P
      let avg : ℕ → ℝ := fun M =>
        (1 / ((2 * M + 1 : ℕ) : ℝ)) *
          ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), ‖F t‖ ^ (2 * P)
      have havg_le : ∀ M : ℕ, avg M ≤ M₀ ^ (2 * P) := by
        intro M
        have hpos : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
        have hsum_le : ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), ‖F t‖ ^ (2 * P) ≤
            ((2 * M + 1 : ℕ) : ℝ) * M₀ ^ (2 * P) := by
          calc ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), ‖F t‖ ^ (2 * P)
              ≤ ∑ _t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), M₀ ^ (2 * P) :=
                Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hno t) (2 * P)
            _ = ((Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1)).card : ℝ) * M₀ ^ (2 * P) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((2 * M + 1 : ℕ) : ℝ) * M₀ ^ (2 * P) := by
                congr 2
                rw [Int.card_Ico]
                omega
        dsimp only [avg]
        rw [one_div, inv_mul_le_iff₀ hpos]
        linarith
      let coeff : (Fin n → ℕ) → ℂ := fun k =>
        (c k : ℂ) * Complex.exp (-2 * π * I * ∑ i : Fin n, (k i : ℝ) * α i)
      have hF_pow : ∀ t : ℤ, F t ^ P = ∑ k ∈ S,
          coeff k * Complex.exp (2 * π * I * (t : ℝ) * ∑ i : Fin n, (k i : ℝ) * θ i) := by
        intro t
        have h := hpoly (fun i => Complex.exp (2 * π * I * ((t : ℝ) * θ i - α i)))
        dsimp only [F]
        rw [h]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [coeff]
        have hprod : ∏ i : Fin n, (Complex.exp (2 * π * I * ((t : ℝ) * θ i - α i))) ^ (k i) =
            Complex.exp (∑ i : Fin n, (k i : ℂ) * (2 * π * I * ((t : ℝ) * θ i - α i))) := by
          rw [Complex.exp_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Complex.exp_natCast_mul]
        rw [hprod, mul_assoc (c k : ℂ), ← Complex.exp_add]
        congr 2
        push_cast
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hnorm_sq : ∀ t : ℤ, (‖F t‖ ^ (2 * P) : ℂ) =
          ∑ k ∈ S, ∑ k' ∈ S,
            coeff k * star (coeff k') *
              Complex.exp (2 * π * I * (t : ℝ) *
                ∑ i : Fin n, ((k i : ℤ) - (k' i : ℤ) : ℝ) * θ i) := by
        intro t
        have h1 : (‖F t‖ ^ (2 * P) : ℂ) = ↑(‖F t ^ P‖ ^ 2) := by
          rw [← Complex.ofReal_pow, norm_pow, ← pow_mul, mul_comm P 2]
        rw [h1, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        have hstar : (starRingEnd ℂ) (F t ^ P) = ∑ k' ∈ S, star (coeff k') *
            Complex.exp (-2 * π * I * (t : ℝ) * ∑ i : Fin n, (k' i : ℝ) * θ i) := by
          rw [hF_pow t, map_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          have hexp : starRingEnd ℂ (Complex.exp (2 * π * I * (t : ℝ) * ∑ i : Fin n, (k' i : ℝ) * θ i)) =
              Complex.exp (-2 * π * I * (t : ℝ) * ∑ i : Fin n, (k' i : ℝ) * θ i) := by
            rw [← Complex.exp_conj]
            congr 1
            simp [map_sum, Complex.conj_ofReal, map_intCast, map_natCast, map_ofNat]
          rw [map_mul, hexp, ← Complex.star_def]
        rw [hstar, hF_pow t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [mul_mul_mul_comm, ← Complex.exp_add]
        congr 1
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring_nf
      have havg_tendsto : Filter.Tendsto avg Filter.atTop (nhds (∑ k ∈ S, c k ^ 2)) := by
        have havg_complex : ∀ M : ℕ, (avg M : ℂ) =
            ∑ k ∈ S, ∑ k' ∈ S, coeff k * star (coeff k') *
              ((1 / ((2 * M + 1 : ℕ) : ℝ)) •
                ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
                  Complex.exp (2 * π * I * (t : ℝ) *
                    ∑ i : Fin n, ((k i : ℤ) - (k' i : ℤ) : ℝ) * θ i)) := by
          intro M
          dsimp only [avg]
          rw [Complex.ofReal_mul, Complex.ofReal_sum]
          simp_rw [Complex.ofReal_pow, hnorm_sq, Complex.real_smul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          refine Finset.sum_congr rfl fun t _ => ?_
          exact (mul_left_comm _ _ _).symm
        have hterm_tendsto : ∀ k ∈ S, ∀ k' ∈ S,
            Filter.Tendsto (fun M : ℕ => coeff k * star (coeff k') *
              ((1 / ((2 * M + 1 : ℕ) : ℝ)) •
                ∑ t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
                  Complex.exp (2 * π * I * (t : ℝ) *
                    ∑ i : Fin n, ((k i : ℤ) - (k' i : ℤ) : ℝ) * θ i)))
              Filter.atTop (nhds (if k = k' then (c k : ℂ) ^ 2 else 0)) := by
          intro k _ k' _
          by_cases heq : k = k'
          · subst heq
            have hcard : ∀ M : ℕ, (Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1)).card = 2 * M + 1 := by
              intro M
              rw [Int.card_Ico]
              apply Int.ofNat.inj
              simp only [Int.ofNat_eq_natCast]
              rw [Int.toNat_of_nonneg (by omega)]
              push_cast
              omega
            have hconst : ∀ M : ℕ, coeff k * star (coeff k) *
                ((1 / ((2 * M + 1 : ℕ) : ℝ)) •
                  ∑ _t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
                    Complex.exp (2 * π * I * (_t : ℝ) *
                      ∑ i : Fin n, ((k i : ℤ) - (k i : ℤ) : ℝ) * θ i)) = (c k : ℂ) ^ 2 := by
              intro M
              have hsum1 : ∑ _t ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1),
                  Complex.exp (2 * π * I * (_t : ℝ) *
                    ∑ i : Fin n, ((k i : ℤ) - (k i : ℤ) : ℝ) * θ i) =
                  ((2 * M + 1 : ℕ) : ℂ) := by
                simp [hcard M]
              rw [hsum1, Complex.real_smul]
              have hcsq : coeff k * star (coeff k) = (c k : ℂ) ^ 2 := by
                have hexp : Complex.exp (starRingEnd ℂ (-2 * π * I * ∑ i : Fin n, (k i : ℝ) * α i)) =
                    Complex.exp (2 * π * I * ∑ i : Fin n, (k i : ℝ) * α i) := by
                  congr 1
                  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
                  ring
                calc coeff k * star (coeff k)
                    = (c k : ℂ) ^ 2 * (Complex.exp (-2 * π * I * ∑ i : Fin n, (k i : ℝ) * α i) *
                        Complex.exp (2 * π * I * ∑ i : Fin n, (k i : ℝ) * α i)) := by
                      dsimp only [coeff]
                      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, hexp]
                      ring
                  _ = (c k : ℂ) ^ 2 * Complex.exp 0 := by rw [← Complex.exp_add]; congr 1; ring_nf
                  _ = (c k : ℂ) ^ 2 := by simp
              rw [hcsq]
              have hne0 : (2 * (M : ℂ) + 1) ≠ 0 := by
                exact_mod_cast (by positivity : (2 * M + 1 : ℝ) ≠ 0)
              push_cast
              field_simp [hne0]
            simp only [↓reduceIte]
            exact tendsto_const_nhds.congr (fun M => (hconst M).symm)
          · simp only [heq, ↓reduceIte]
            have hne_one : Complex.exp (2 * π * I *
                ∑ i : Fin n, ((k i : ℤ) - (k' i : ℤ) : ℝ) * θ i) ≠ 1 := by
              intro h1
              rw [mul_comm (2 * π * I)] at h1
              obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
              have hm_real : ∑ i : Fin n, ((k i : ℝ) - (k' i : ℝ)) * θ i = (m : ℝ) := by
                have him := congrArg Complex.im hm
                simp at him
                exact him
              have hk0 := int_comb_mem_int_eq_zero hli (k := fun i => (k i : ℤ) - (k' i : ℤ))
                ⟨m, by simpa only [Int.cast_sub, Int.cast_natCast] using hm_real⟩
              apply heq
              ext i
              have := congrFun hk0 i
              dsimp at this
              omega
            simpa using tendsto_const_nhds.mul (tendsto_avg_exp_eq_zero hne_one)
        have hsum_tendsto : Filter.Tendsto (fun M : ℕ => (avg M : ℂ)) Filter.atTop
            (nhds (∑ k ∈ S, (c k : ℂ) ^ 2)) := by
          have hlim_eq : ∑ k ∈ S, (c k : ℂ) ^ 2 =
              ∑ k ∈ S, ∑ k' ∈ S, (if k = k' then (c k : ℂ) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.sum_ite_eq]
            simp [hk]
          rw [hlim_eq]
          simp_rw [havg_complex]
          have hsum_single : ∀ (A : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → ℕ → ℂ)
              (L : (Fin n → ℕ) → ℂ),
              (∀ k ∈ A, Filter.Tendsto (f k) Filter.atTop (nhds (L k))) →
              Filter.Tendsto (fun M => ∑ k ∈ A, f k M) Filter.atTop (nhds (∑ k ∈ A, L k)) := by
            intro A f L hf
            classical
            induction A using Finset.induction_on with
            | empty => simp
            | @insert k A hk ih =>
              simp only [Finset.sum_insert hk]
              exact (hf k (Finset.mem_insert_self _ _)).add
                (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))
          exact hsum_single S _ _ fun k hk =>
            hsum_single S _ _ fun k' hk' => hterm_tendsto k hk k' hk'
        have hre := (Complex.continuous_re.continuousAt.tendsto.comp hsum_tendsto)
        simpa [Function.comp_def, ← Complex.ofReal_pow] using hre
      have hsum_sq_le : ∑ k ∈ S, c k ^ 2 ≤ M₀ ^ (2 * P) :=
        le_of_tendsto havg_tendsto (Filter.Eventually.of_forall havg_le)
      have hcs : (∑ k ∈ S, c k) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, c k ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hc_sum] at hcs
      have hS_real : (S.card : ℝ) ≤ ((P + 1 : ℝ)) ^ n := by exact_mod_cast hS_card
      calc ((n + 1 : ℝ)) ^ (2 * P) = (((n + 1 : ℝ)) ^ P) ^ 2 := by rw [← pow_mul, mul_comm P 2]
        _ ≤ (S.card : ℝ) * ∑ k ∈ S, c k ^ 2 := hcs
        _ ≤ ((P + 1 : ℝ)) ^ n * M₀ ^ (2 * P) :=
            mul_le_mul hS_real hsum_sq_le (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    rcases eq_or_lt_of_le hM₀_nonneg with hM₀_zero | hM₀_pos
    · have h1 := hpow_le 1
      rw [← hM₀_zero] at h1
      simp at h1
      linarith
    · let r : ℝ := (M₀ / (n + 1 : ℝ)) ^ 2
      have hr_pos : 0 < r := sq_pos_of_pos (div_pos hM₀_pos (by positivity))
      have hr_lt : r < 1 := by
        have hlt1 : M₀ / (n + 1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hM₀_lt
        have hnn : 0 ≤ M₀ / (n + 1 : ℝ) := div_nonneg hM₀_nonneg (by positivity)
        simpa [r] using pow_lt_one₀ hnn hlt1 two_ne_zero
      have hlim : Filter.Tendsto (fun P : ℕ => ((P + 1 : ℝ)) ^ n * r ^ (P + 1)) Filter.atTop (nhds 0) := by
        have ht := tendsto_pow_const_mul_const_pow_of_lt_one n hr_pos.le hr_lt
        exact (ht.comp (Filter.tendsto_add_atTop_nat 1)).congr (fun P => by simp [Nat.cast_add, Nat.cast_one])
      obtain ⟨P, hP⟩ := (hlim.eventually (gt_mem_nhds hr_pos)).exists
      have hP_le := hpow_le P
      have hdiv : 1 ≤ ((P + 1 : ℝ)) ^ n * r ^ P := by
        have hpos_pow : 0 < ((n + 1 : ℝ)) ^ (2 * P) := by positivity
        have h1 : 1 ≤ ((P + 1 : ℝ)) ^ n * M₀ ^ (2 * P) / ((n + 1 : ℝ)) ^ (2 * P) :=
          (one_le_div hpos_pow).mpr hP_le
        calc 1 ≤ ((P + 1 : ℝ)) ^ n * M₀ ^ (2 * P) / ((n + 1 : ℝ)) ^ (2 * P) := h1
          _ = ((P + 1 : ℝ)) ^ n * (M₀ / (n + 1 : ℝ)) ^ (2 * P) := by rw [div_pow]; ring
          _ = ((P + 1 : ℝ)) ^ n * r ^ P := by simp only [r, ← pow_mul, mul_comm 2 P]
      have hmul : r ≤ ((P + 1 : ℝ)) ^ n * r ^ (P + 1) := by
        calc r = 1 * r := (one_mul r).symm
          _ ≤ (((P + 1 : ℝ)) ^ n * r ^ P) * r := mul_le_mul_of_nonneg_right hdiv hr_pos.le
          _ = ((P + 1 : ℝ)) ^ n * r ^ (P + 1) := by rw [pow_succ]; ring
      linarith
  obtain ⟨q, hq⟩ := hex_q
  -- Extract coordinatewise closeness from ‖F q‖ > n + 1 - δ
  have hcoord : ∀ i₀ : Fin n,
      Real.cos (2 * π * ((q : ℝ) * θ i₀ - α i₀)) > 1 - 2 * δ := by
    intro i₀
    let z : Fin n → ℂ := fun i => Complex.exp (2 * π * I * ((q : ℝ) * θ i - α i))
    have hz_norm : ∀ i, ‖z i‖ = 1 := fun i => by
      dsimp only [z]
      rw [show (2 : ℂ) * π * I * ((q : ℝ) * θ i - α i) =
        ((2 * π * ((q : ℝ) * θ i - α i) : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsplit : F q = (1 + z i₀) + ∑ i ∈ Finset.univ.erase i₀, z i := by
      dsimp only [F, z]
      rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀)]
      ring
    have hle_sum : ‖∑ i ∈ Finset.univ.erase i₀, z i‖ ≤ (n : ℝ) - 1 := by
      calc ‖∑ i ∈ Finset.univ.erase i₀, z i‖
          ≤ ∑ i ∈ Finset.univ.erase i₀, ‖z i‖ := norm_sum_le _ _
        _ = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hz_norm i
        _ = ((Finset.univ.erase i₀).card : ℝ) := by simp
        _ = (n : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            have : 1 ≤ n := hn
            rw [Nat.cast_sub this, Nat.cast_one]
    have h1z : 2 - δ < ‖1 + z i₀‖ := by
      have htri : ‖F q‖ ≤ ‖1 + z i₀‖ + ‖∑ i ∈ Finset.univ.erase i₀, z i‖ := by
        rw [hsplit]; exact norm_add_le _ _
      linarith
    have h1z_sq : (2 - δ) ^ 2 < ‖1 + z i₀‖ ^ 2 :=
      pow_lt_pow_left₀ h1z (by linarith) two_ne_zero
    have hnorm_formula : ‖1 + z i₀‖ ^ 2 = 2 + 2 * (z i₀).re := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      have hz_sq : (z i₀).re * (z i₀).re + (z i₀).im * (z i₀).im = 1 := by
        have := Complex.normSq_eq_norm_sq (z i₀)
        rw [hz_norm i₀, one_pow, Complex.normSq_apply] at this
        exact this
      linarith
    have hre_gt : 1 - 2 * δ < (z i₀).re := by
      have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      linarith
    have hcos : (z i₀).re = Real.cos (2 * π * ((q : ℝ) * θ i₀ - α i₀)) := by
      dsimp only [z]
      rw [show (2 : ℂ) * π * I * ((q : ℝ) * θ i₀ - α i₀) =
        ((2 * π * ((q : ℝ) * θ i₀ - α i₀) : ℝ) : ℂ) * I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I_re]
    linarith
  refine ⟨q, fun i => round ((q : ℝ) * θ i - α i), fun i => ?_⟩
  let r : ℝ := (q : ℝ) * θ i - α i
  let p₀ : ℤ := round r
  let v : ℝ := r - (p₀ : ℝ)
  have hv_le : |v| ≤ 1 / 2 := abs_sub_round r
  have hcos_eq : Real.cos (2 * π * r) = Real.cos (2 * π * v) := by
    have hr_eq : 2 * π * r = 2 * π * v + (p₀ : ℝ) * (2 * π) := by
      dsimp only [v]; ring
    rw [hr_eq, Real.cos_add_int_mul_two_pi]
  have hcos_gt : 1 - 2 * δ < Real.cos (2 * π * v) := by
    rw [← hcos_eq]; exact hcoord i
  have hcos_ub : Real.cos (2 * π * v) ≤ 1 - 8 * v ^ 2 := by
    have hsin_sq : Real.cos (2 * π * v) = 1 - 2 * Real.sin (π * v) ^ 2 := by
      have := Real.cos_two_mul (π * v)
      have h1 : Real.cos (π * v) ^ 2 = 1 - Real.sin (π * v) ^ 2 := Real.cos_sq' (π * v)
      rw [show 2 * π * v = 2 * (π * v) by ring, this, h1]
      ring
    have hjordan : 2 * |v| ≤ |Real.sin (π * v)| := by
      have h0 : 0 ≤ π * |v| := mul_nonneg Real.pi_pos.le (abs_nonneg v)
      have hpi : π * |v| ≤ π / 2 := by nlinarith [Real.pi_pos]
      have hsin := Real.mul_le_sin h0 hpi
      rw [show 2 / π * (π * |v|) = 2 * |v| by field_simp] at hsin
      have hsin_abs : Real.sin (π * |v|) = |Real.sin (π * v)| := by
        rcases le_total 0 v with hv0 | hv0
        · have hv1 : v ≤ 1 / 2 := (abs_le.mp hv_le).2
          rw [abs_of_nonneg hv0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hv0) (by nlinarith [Real.pi_pos, hv1]))]
        · rw [abs_of_nonpos hv0] at hv_le
          have hpi_v : 0 ≤ -(π * v) ∧ -(π * v) ≤ π := by
            refine ⟨?_, ?_⟩
            · rw [← mul_neg]; exact mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hv0)
            · calc -(π * v) = π * (-v) := by ring
                _ ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hv_le Real.pi_pos.le
                _ ≤ π := by linarith [Real.pi_pos]
          have hsin_eq : |Real.sin (π * v)| = Real.sin (-(π * v)) := by
            rw [← abs_neg, ← Real.sin_neg,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpi_v.1 hpi_v.2)]
          rw [abs_of_nonpos hv0, mul_neg, hsin_eq]
      linarith
    have hsq : 4 * v ^ 2 ≤ Real.sin (π * v) ^ 2 := by
      have h1 : (2 * |v|) ^ 2 ≤ |Real.sin (π * v)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hjordan 2
      rw [mul_pow, sq_abs, sq_abs] at h1
      linarith
    linarith
  have hv_sq : v ^ 2 < ε ^ 2 / 4 := by linarith
  have hv_abs : |v| < ε / 2 := by
    rw [← Real.sqrt_sq (abs_nonneg v), ← Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
    rw [sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
  have hgoal : |(q : ℝ) * θ i - (p₀ : ℝ) - α i| = |v| := by
    congr 1; dsimp only [v, r]; ring
  rw [hgoal]
  linarith

/-- **Kronecker's theorem (1D)** (`Q848810`): if `θ : ℝ` is irrational, then for any `α : ℝ` and
`ε > 0`, there exist `q p : ℤ` such that `|q * θ - p - α| < ε`. -/
theorem kronecker_approximation_1d {θ : ℝ} (hθ : Irrational θ) (α : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q p : ℤ, |(q : ℝ) * θ - (p : ℝ) - α| < ε := by
  have hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun _ : Fin 1 => θ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Fin.cons_zero, Rat.smul_def, mul_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hθ
      refine ⟨-c 0 / c 1, ?_⟩
      have hne' : (c 1 : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast
      field_simp
      linarith [show (c 0 : ℝ) + (c 1 : ℝ) * θ = 0 from by simpa using hc]
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hc
      exact Rat.cast_eq_zero.mp hc
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  obtain ⟨q, p, hp⟩ := kronecker_approximation 1 (fun _ => θ) (fun _ => α) hli hε
  exact ⟨q, p 0, hp 0⟩

/-- **Kronecker's theorem on the n-torus** (`Q848810`): if `1, θ_0, ..., θ_{n-1} ∈ ℝ` are
`ℚ`-linearly independent, then `{ fun i => ((q : ℝ) * θ i : AddCircle (1 : ℝ)) | q : ℤ }`
is dense in `Fin n → AddCircle (1 : ℝ)`. -/
theorem denseRange_torus (n : ℕ) (θ : Fin n → ℝ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    DenseRange (fun q : ℤ => fun i : Fin n => ((q : ℝ) * θ i : AddCircle (1 : ℝ))) := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp
    (AddCircle.continuous_mk' (1 : ℝ)).continuousAt ε hε
  choose α hα using fun i => QuotientAddGroup.mk_surjective (y i)
  obtain ⟨q, p, hp⟩ := kronecker_approximation n θ α hli hδ
  refine ⟨q, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [← hα i]
  have hq_eq : ((q : ℝ) * θ i : AddCircle (1 : ℝ)) - (α i : AddCircle (1 : ℝ)) =
      (((q : ℝ) * θ i - (p i : ℝ) - α i : ℝ) : AddCircle (1 : ℝ)) := by
    have hp_coe : ((p i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h1 : ((p i : ℝ) : AddCircle (1 : ℝ)) = (p i) • ((1 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← zsmul_one (p i)]
        rfl
      rw [h1, AddCircle.coe_period, smul_zero]
    calc ((q : ℝ) * θ i : AddCircle (1 : ℝ)) - (α i : AddCircle (1 : ℝ))
        = (((q : ℝ) * θ i - α i : ℝ) : AddCircle (1 : ℝ)) - 0 := by
          rw [← AddCircle.coe_sub, sub_zero]
      _ = (((q : ℝ) * θ i - α i : ℝ) : AddCircle (1 : ℝ)) - ((p i : ℝ) : AddCircle (1 : ℝ)) := by
          rw [hp_coe]
      _ = (((q : ℝ) * θ i - (p i : ℝ) - α i : ℝ) : AddCircle (1 : ℝ)) := by
          rw [← AddCircle.coe_sub]; congr 1; ring
  rw [dist_eq_norm, norm_sub_rev, hq_eq, ← dist_zero_right]
  have hdist0 : dist ((q : ℝ) * θ i - (p i : ℝ) - α i) 0 < δ := by
    simpa [Real.dist_eq, sub_zero] using hp i
  simpa [AddCircle.coe_zero] using hδ_map hdist0

end

end KroneckerApproximation
