module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

namespace RungeTheorem

open Complex MeasureTheory intervalIntegral Filter Topology

/-- A function `r : ℂ → ℂ` is rational with poles in `E` if it is a polynomial plus a finite
linear combination of `(z - p) ^ (-m)` with `p ∈ E` and `m ≥ 1`. -/
def IsRationalWithPolesIn (E : Set ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ (p : Polynomial ℂ) (terms : List (ℂ × ℕ × ℂ)),
    (∀ t ∈ terms, t.1 ∈ E ∧ 1 ≤ t.2.1) ∧
      ∀ z : ℂ, r z = p.eval z + (terms.map fun t => t.2.2 * (z - t.1) ^ (-(t.2.1 : ℤ))).sum

lemma isRationalWithPolesIn_poly (E : Set ℂ) (p : Polynomial ℂ) :
    IsRationalWithPolesIn E (fun z => p.eval z) :=
  ⟨p, [], by simp, fun z => by simp⟩

lemma isRationalWithPolesIn_empty_iff (r : ℂ → ℂ) :
    IsRationalWithPolesIn ∅ r ↔ ∃ p : Polynomial ℂ, ∀ z, r z = p.eval z := by
  constructor
  · rintro ⟨p, terms, hterms, hr⟩
    have h_nil : terms = [] := by
      cases terms with
      | nil => rfl
      | cons t ts => exact False.elim ((hterms t (by simp)).1)
    subst h_nil
    exact ⟨p, fun z => by simpa using hr z⟩
  · rintro ⟨p, hr⟩
    exact ⟨p, [], by simp, fun z => by simp [hr z]⟩

lemma isRationalWithPolesIn_add {E : Set ℂ} {r₁ r₂ : ℂ → ℂ}
    (h₁ : IsRationalWithPolesIn E r₁) (h₂ : IsRationalWithPolesIn E r₂) :
    IsRationalWithPolesIn E (fun z => r₁ z + r₂ z) := by
  obtain ⟨p₁, t₁, ht₁, hr₁⟩ := h₁
  obtain ⟨p₂, t₂, ht₂, hr₂⟩ := h₂
  refine ⟨p₁ + p₂, t₁ ++ t₂, ?_, fun z => ?_⟩
  · intro t ht
    rw [List.mem_append] at ht
    exact ht.elim (ht₁ t) (ht₂ t)
  · simp [hr₁ z, hr₂ z, List.map_append, List.sum_append]
    ring

lemma isRationalWithPolesIn_smul {E : Set ℂ} (c : ℂ) {r : ℂ → ℂ}
    (h : IsRationalWithPolesIn E r) :
    IsRationalWithPolesIn E (fun z => c * r z) := by
  obtain ⟨p, terms, hterms, hr⟩ := h
  refine ⟨Polynomial.C c * p, terms.map (fun t => (t.1, t.2.1, c * t.2.2)), ?_, fun z => ?_⟩
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    exact hterms t' ht'
  · simp only [hr z, Polynomial.eval_mul, Polynomial.eval_C, mul_add]
    congr 1
    have h_list : ∀ l : List (ℂ × ℕ × ℂ),
        c * (l.map (fun t => t.2.2 * (z - t.1) ^ (-(t.2.1 : ℤ)))).sum =
        ((l.map (fun t => (t.1, t.2.1, c * t.2.2))).map
          (fun t => t.2.2 * (z - t.1) ^ (-(t.2.1 : ℤ)))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    exact h_list terms

lemma isRationalWithPolesIn_finset_sum {E : Set ℂ} {ι : Type*} (s : Finset ι)
    (r : ι → ℂ → ℂ) (hr : ∀ i ∈ s, IsRationalWithPolesIn E (r i)) :
    IsRationalWithPolesIn E (fun z => ∑ i ∈ s, r i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isRationalWithPolesIn_poly E 0
  | insert a s ha ih =>
    have ha' : IsRationalWithPolesIn E (r a) := hr a (Finset.mem_insert_self a s)
    have hs' : IsRationalWithPolesIn E (fun z => ∑ i ∈ s, r i z) :=
      ih fun i hi => hr i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using isRationalWithPolesIn_add ha' hs'

/-! ### Uniform approximation transitivity -/

def ApproxBy (K E : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℂ → ℂ, IsRationalWithPolesIn E r ∧ ∀ z ∈ K, ‖f z - r z‖ < ε

lemma approxBy_of_isRational {K E : Set ℂ} {f : ℂ → ℂ} (hf : IsRationalWithPolesIn E f) :
    ApproxBy K E f :=
  fun _ hε => ⟨f, hf, fun z _ => by simpa using hε⟩

lemma approxBy_add {K E : Set ℂ} {f g : ℂ → ℂ}
    (hf : ApproxBy K E f) (hg : ApproxBy K E g) : ApproxBy K E (fun z => f z + g z) := by
  intro ε hε
  obtain ⟨r₁, hr₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨fun z => r₁ z + r₂ z, isRationalWithPolesIn_add hr₁ hr₂, fun z hz => ?_⟩
  calc ‖(f z + g z) - (r₁ z + r₂ z)‖
      = ‖(f z - r₁ z) + (g z - r₂ z)‖ := by ring_nf
    _ ≤ ‖f z - r₁ z‖ + ‖g z - r₂ z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h₁ z hz) (h₂ z hz)
    _ = ε := add_halves ε

lemma approxBy_smul {K E : Set ℂ} (c : ℂ) {f : ℂ → ℂ}
    (hf : ApproxBy K E f) : ApproxBy K E (fun z => c * f z) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    exact ⟨fun _ => 0, by simpa using isRationalWithPolesIn_poly E 0, fun z _ => by simpa using hε⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨r, hr, h⟩ := hf (ε / ‖c‖) (div_pos hε hc_pos)
  refine ⟨fun z => c * r z, isRationalWithPolesIn_smul c hr, fun z hz => ?_⟩
  rw [← mul_sub, norm_mul]
  calc ‖c‖ * ‖f z - r z‖ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (h z hz) hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

lemma approxBy_finset_sum {K E : Set ℂ} {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, ApproxBy K E (f i)) :
    ApproxBy K E (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using approxBy_of_isRational (isRationalWithPolesIn_poly E 0)
  | insert a s ha ih =>
    have ha' : ApproxBy K E (f a) := hf a (Finset.mem_insert_self a s)
    have hs' : ApproxBy K E (fun z => ∑ i ∈ s, f i z) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using approxBy_add ha' hs'

lemma approxBy_trans {K E₁ E₂ : Set ℂ} {f : ℂ → ℂ}
    (hf : ApproxBy K E₁ f)
    (h_poles : ∀ p ∈ E₁, ∀ m : ℕ, 1 ≤ m → ApproxBy K E₂ (fun z => (z - p) ^ (-(m : ℤ)))) :
    ApproxBy K E₂ f := by
  intro ε hε
  obtain ⟨r, hr, h_fr⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨p, terms, hterms, hr_eq⟩ := hr
  have h_r_approx : ApproxBy K E₂ r := by
    have h_eq : r = fun z => p.eval z + (terms.map fun t => t.2.2 * (z - t.1) ^ (-(t.2.1 : ℤ))).sum :=
      funext hr_eq
    rw [h_eq]
    have h_list : ∀ l : List (ℂ × ℕ × ℂ), (∀ t ∈ l, t.1 ∈ E₁ ∧ 1 ≤ t.2.1) →
        ApproxBy K E₂ (fun z => (l.map fun t => t.2.2 * (z - t.1) ^ (-(t.2.1 : ℤ))).sum) := by
      intro l
      induction l with
      | nil => intro _; simpa using approxBy_of_isRational (isRationalWithPolesIn_poly E₂ 0)
      | cons t ts ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        have ht := hl t (by simp)
        exact approxBy_add (approxBy_smul t.2.2 (h_poles t.1 ht.1 t.2.1 ht.2))
          (ih fun t' ht' => hl t' (by simp [ht']))
    exact approxBy_add (approxBy_of_isRational (isRationalWithPolesIn_poly E₂ p)) (h_list terms hterms)
  obtain ⟨r₂, hr₂, h_rr₂⟩ := h_r_approx (ε / 2) (half_pos hε)
  refine ⟨r₂, hr₂, fun z hz => ?_⟩
  calc ‖f z - r₂ z‖
      = ‖(f z - r z) + (r z - r₂ z)‖ := by ring_nf
    _ ≤ ‖f z - r z‖ + ‖r z - r₂ z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h_fr z hz) (h_rr₂ z hz)
    _ = ε := add_halves ε

/-! ### Part 1: Pole-pushing lemmas -/

private lemma geom_partial_sum_sub_inv (u : ℂ) (hu : u ≠ 1) (N : ℕ) :
    (1 - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k = u ^ N * (1 - u)⁻¹ := by
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have h2 : (∑ k ∈ Finset.range N, u ^ k) * (1 - u) = 1 - u ^ N := by
    have := geom_sum_mul u N
    linear_combination -this
  rw [← mul_left_inj' h1]
  calc ((1 - u)⁻¹ - ∑ k ∈ Finset.range N, u ^ k) * (1 - u)
      = (1 - u)⁻¹ * (1 - u) - (∑ k ∈ Finset.range N, u ^ k) * (1 - u) := sub_mul _ _ _
    _ = 1 - (1 - u ^ N) := by rw [inv_mul_cancel₀ h1, h2]
    _ = (u ^ N * (1 - u)⁻¹) * (1 - u) := by
        rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]; ring

private lemma pow_diff_bound (x y : ℂ) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ∀ m : ℕ, ‖x ^ m - y ^ m‖ ≤ (m : ℝ) * M ^ (m - 1) * ‖x - y‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hM : 0 ≤ M := (norm_nonneg x).trans hx
    have h_id : x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + (x - y) * y ^ m := by ring
    rw [h_id]
    calc ‖x * (x ^ m - y ^ m) + (x - y) * y ^ m‖
        ≤ ‖x‖ * ‖x ^ m - y ^ m‖ + ‖x - y‖ * ‖y ^ m‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * ((m : ℝ) * M ^ (m - 1) * ‖x - y‖) + ‖x - y‖ * M ^ m := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hx ih (norm_nonneg _) hM
          · exact mul_le_mul_of_nonneg_left ((norm_pow_le' y (Nat.succ_pos m) |> fun _ => by
              exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hy m))) (norm_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) * M ^ m * ‖x - y‖ := by
          cases m with
          | zero => simp
          | succ k =>
            rw [Nat.add_sub_cancel, pow_succ']
            push_cast
            ring

/-- **Runge's single-disk pole-pushing lemma**: if `K` is compact, `b ∉ K`, and
`∀ z ∈ K, dist a b < dist b z`, then `(z - a) ^ (-m)` is uniformly approximable on `K`
by rational functions with poles only at `b`. -/
theorem pole_push_disk {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (hb : b ∉ K)
    (h_rad : ∀ z ∈ K, dist a b < dist b z) {m : ℕ} (hm : 1 ≤ m) :
    ApproxBy K {b} (fun z => (z - a) ^ (-(m : ℤ))) := by
  by_cases hK_empty : K = ∅
  · subst hK_empty
    exact fun _ hε => ⟨fun _ => 0, by simpa using isRationalWithPolesIn_poly {b} 0,
      fun _ h => False.elim h⟩
  have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
  have h_dist_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ dist z b := by
    have h_cont : ContinuousOn (fun z => dist z b) K := (continuous_id.dist continuous_const).continuousOn
    obtain ⟨z₀, hz₀, h_min⟩ := hK.exists_isMinOn hK_ne h_cont
    have h0 : 0 < dist z₀ b := dist_pos.mpr (fun h => hb (h ▸ hz₀))
    exact ⟨dist z₀ b, h0, fun z hz => h_min hz⟩
  obtain ⟨δ, hδ, h_min_dist⟩ := h_dist_pos
  have h_theta : ∃ θ : ℝ, θ < 1 ∧ 0 ≤ θ ∧ ∀ z ∈ K, ‖a - b‖ / ‖z - b‖ ≤ θ := by
    by_cases hab : a = b
    · subst hab
      exact ⟨0, by norm_num, le_rfl, fun z _ => by simp⟩
    have h_cont : ContinuousOn (fun z => ‖a - b‖ / ‖z - b‖) K := by
      refine continuousOn_const.div (continuous_id.sub continuous_const).norm.continuousOn ?_
      intro z hz
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hb (h ▸ hz)))
    obtain ⟨z₀, hz₀, h_max⟩ := hK.exists_isMaxOn hK_ne h_cont
    refine ⟨‖a - b‖ / ‖z₀ - b‖, ?_, div_nonneg (norm_nonneg _) (norm_nonneg _), fun z hz => h_max hz⟩
    rw [div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hb (by rw [← h]; exact hz₀))))]
    simpa [dist_eq_norm, norm_sub_rev] using h_rad z₀ hz₀
  obtain ⟨θ, hθ_lt, hθ_nonneg, h_ratio⟩ := h_theta
  -- Build single-pole approximation S_N(z) for (z - a)⁻¹, then raise to m
  have h_inv_approx : ∀ ε' > 0, ∃ N : ℕ, ∀ z ∈ K,
      ‖(z - a)⁻¹ - ∑ k ∈ Finset.range N, (a - b) ^ k * (z - b) ^ (-(k + 1 : ℤ))‖ < ε' := by
    intro ε' hε'
    have h_tend : Tendsto (fun N : ℕ => θ ^ N / (δ * (1 - θ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => θ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt
      simpa using h0.div_const (δ * (1 - θ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_tend (Iio_mem_nhds hε'))
    refine ⟨N, fun z hz => ?_⟩
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun h => hb (h ▸ hz)
    have hzb_norm : δ ≤ ‖z - b‖ := by simpa [dist_eq_norm] using h_min_dist z hz
    have hu_lt : ‖(a - b) / (z - b)‖ ≤ θ := by
      simpa [norm_div] using h_ratio z hz
    have hu_ne1 : (a - b) / (z - b) ≠ 1 := by
      intro h1
      have h_n : ‖(a - b) / (z - b)‖ = 1 := by rw [h1, norm_one]
      linarith
    have h_id : (z - a)⁻¹ = (z - b)⁻¹ * (1 - (a - b) / (z - b))⁻¹ := by
      have hza : z - a ≠ 0 := by
        intro h0
        have : z = a := sub_eq_zero.mp h0
        subst this
        have h_lt := h_rad z hz
        rw [dist_comm] at h_lt
        exact lt_irrefl _ h_lt
      field_simp [hza, hzb]
      ring
    have h_sum_id : ∑ k ∈ Finset.range N, (a - b) ^ k * (z - b) ^ (-(k + 1 : ℤ)) =
        (z - b)⁻¹ * ∑ k ∈ Finset.range N, ((a - b) / (z - b)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_succ']
      field_simp [hzb]
    rw [h_id, h_sum_id, ← mul_sub, norm_mul, geom_partial_sum_sub_inv _ hu_ne1 N, norm_mul]
    have h_inv_bound : ‖(1 - (a - b) / (z - b))⁻¹‖ ≤ (1 - θ)⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) ((a - b) / (z - b))
      simp only [norm_one] at this
      linarith
    have h_zb_inv : ‖(z - b)⁻¹‖ ≤ δ⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hδ hzb_norm
    have h_pow_u : ‖((a - b) / (z - b)) ^ N‖ ≤ θ ^ N := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu_lt N
    calc ‖(z - b)⁻¹‖ * (‖((a - b) / (z - b)) ^ N‖ * ‖(1 - (a - b) / (z - b))⁻¹‖)
        ≤ δ⁻¹ * (θ ^ N * (1 - θ)⁻¹) := by
          refine mul_le_mul h_zb_inv (mul_le_mul h_pow_u h_inv_bound (norm_nonneg _)
            (pow_nonneg hθ_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (inv_nonneg.mpr hδ.le)
      _ = θ ^ N / (δ * (1 - θ)) := by
          have hδ0 : δ ≠ 0 := hδ.ne'
          have hθ0 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ_lt.ne'
          field_simp [hδ0, hθ0]
      _ < ε' := hN N le_rfl
  -- Now raise S_N to the m-th power
  intro ε hε
  let M : ℝ := 1 / (δ * (1 - θ)) + 1
  have hM_pos : 0 < M := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ε' : ℝ := min 1 (ε / ((m : ℝ) * M ^ (m - 1)))
  have hε' : 0 < ε' := lt_min zero_lt_one (div_pos hε (mul_pos hm_pos (pow_pos hM_pos _)))
  obtain ⟨N, hN⟩ := h_inv_approx ε' hε'
  -- S_N(z)^m is a polynomial in (z - b)⁻¹ with no constant term (since m ≥ 1)
  -- Express S_N(z)^m as a rational function with pole at b:
  let S : ℂ → ℂ := fun z => ∑ k ∈ Finset.range N, (a - b) ^ k * (z - b) ^ (-(k + 1 : ℤ))
  have hS_rat : IsRationalWithPolesIn {b} (fun z => (S z) ^ m) := by
    -- Write S(z) = (z - b)⁻¹ * Q((z - b)⁻¹) where Q is a polynomial
    let Q : Polynomial ℂ := ∑ k ∈ Finset.range N, Polynomial.C ((a - b) ^ k) * Polynomial.X ^ k
    have hS_eq : ∀ z, S z = (z - b)⁻¹ * Q.eval (z - b)⁻¹ := by
      intro z
      simp only [S, Q]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h_eq1 : (a - b) ^ k * (z - b) ^ (-(k + 1 : ℤ)) =
          (z - b)⁻¹ * ((a - b) ^ k * (z - b)⁻¹ ^ k) := by
        rw [show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]
        ring
      exact h_eq1
    have hSm_eq : ∀ z, (S z) ^ m = ∑ j ∈ Finset.range ((Q ^ m).natDegree + 1),
        (Q ^ m).coeff j * (z - b) ^ (-((j + m : ℕ) : ℤ)) := by
      intro z
      rw [hS_eq z, mul_pow, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zpow_neg, zpow_natCast, pow_add, inv_pow, mul_inv, ← inv_pow, ← inv_pow]
      ring
    refine ⟨0, (List.range ((Q ^ m).natDegree + 1)).map
        (fun j => (b, j + m, (Q ^ m).coeff j)), ?_, fun z => ?_⟩
    · intro t ht
      rw [List.mem_map] at ht
      obtain ⟨j, _, rfl⟩ := ht
      exact ⟨Set.mem_singleton b, hm.trans (Nat.le_add_left m j)⟩
    · simp only [Polynomial.eval_zero, zero_add, List.map_map]
      rw [hSm_eq z]
      have h_range : ∀ n (f : ℕ → ℂ), ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]
      exact h_range _ _
  refine ⟨fun z => (S z) ^ m, hS_rat, fun z hz => ?_⟩
  have hza_bound : ‖(z - a)⁻¹‖ ≤ M := by
    have h1 := hN z hz
    -- Actually easier: ‖(z - b)⁻¹‖ ≤ 1/δ and ‖(1 - u)⁻¹‖ ≤ 1/(1 - θ), so ‖(z - a)⁻¹‖ ≤ 1/(δ*(1-θ)) ≤ M
    have hzb_norm : δ ≤ ‖z - b‖ := by simpa [dist_eq_norm] using h_min_dist z hz
    have hu_lt : ‖(a - b) / (z - b)‖ ≤ θ := by simpa [norm_div] using h_ratio z hz
    have hza : z - a ≠ 0 := by
      intro h0; have hza_eq := sub_eq_zero.mp h0
      have h_lt := h_rad z hz; rw [hza_eq, dist_comm b a] at h_lt; exact lt_irrefl _ h_lt
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun h => hb (h ▸ hz)
    have h_id : (z - a)⁻¹ = (z - b)⁻¹ * (1 - (a - b) / (z - b))⁻¹ := by
      field_simp [hza, hzb]; ring
    rw [h_id, norm_mul, norm_inv, norm_inv]
    have h_inv1 : (‖z - b‖)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hzb_norm
    have h_inv2 : (‖1 - (a - b) / (z - b)‖)⁻¹ ≤ (1 - θ)⁻¹ := by
      refine inv_anti₀ (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) ((a - b) / (z - b))
      simp only [norm_one] at this; linarith
    calc (‖z - b‖)⁻¹ * (‖1 - (a - b) / (z - b)‖)⁻¹
        ≤ δ⁻¹ * (1 - θ)⁻¹ := mul_le_mul h_inv1 h_inv2 (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hδ.le)
      _ = 1 / (δ * (1 - θ)) := by
          field_simp [hδ.ne', sub_ne_zero.mpr hθ_lt.ne']
      _ ≤ M := by linarith
  have hS_bound : ‖S z‖ ≤ M := by
    have h1 := hN z hz
    have h2 : ‖S z‖ ≤ ‖(z - a)⁻¹‖ + ‖(z - a)⁻¹ - S z‖ := by
      have : S z = (z - a)⁻¹ - ((z - a)⁻¹ - S z) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have h3 : 1 / (δ * (1 - θ)) + 1 = M := rfl
    have h_za1 : ‖(z - a)⁻¹‖ ≤ 1 / (δ * (1 - θ)) := by
      have hzb_norm : δ ≤ ‖z - b‖ := by simpa [dist_eq_norm] using h_min_dist z hz
      have hu_lt : ‖(a - b) / (z - b)‖ ≤ θ := by simpa [norm_div] using h_ratio z hz
      have hza : z - a ≠ 0 := by
        intro h0; have hza_eq := sub_eq_zero.mp h0
        have h_lt := h_rad z hz; rw [hza_eq, dist_comm b a] at h_lt; exact lt_irrefl _ h_lt
      have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun h => hb (h ▸ hz)
      have h_id : (z - a)⁻¹ = (z - b)⁻¹ * (1 - (a - b) / (z - b))⁻¹ := by
        field_simp [hza, hzb]; ring
      rw [h_id, norm_mul, norm_inv, norm_inv]
      have h_inv1 : (‖z - b‖)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hzb_norm
      have h_inv2 : (‖1 - (a - b) / (z - b)‖)⁻¹ ≤ (1 - θ)⁻¹ := by
        refine inv_anti₀ (by linarith) ?_
        have := norm_sub_norm_le (1 : ℂ) ((a - b) / (z - b))
        simp only [norm_one] at this; linarith
      calc (‖z - b‖)⁻¹ * (‖1 - (a - b) / (z - b)‖)⁻¹
          ≤ δ⁻¹ * (1 - θ)⁻¹ := mul_le_mul h_inv1 h_inv2 (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hδ.le)
        _ = 1 / (δ * (1 - θ)) := by
            field_simp [hδ.ne', sub_ne_zero.mpr hθ_lt.ne']
    linarith [min_le_left 1 (ε / ((m : ℝ) * M ^ (m - 1)))]
  have h_pow_diff := pow_diff_bound (z - a)⁻¹ (S z) M hza_bound hS_bound m
  dsimp only
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  calc ‖((z - a)⁻¹) ^ m - (S z) ^ m‖
      ≤ (m : ℝ) * M ^ (m - 1) * ‖(z - a)⁻¹ - S z‖ := h_pow_diff
    _ < (m : ℝ) * M ^ (m - 1) * ε' := by
        exact mul_lt_mul_of_pos_left (hN z hz) (mul_pos hm_pos (pow_pos hM_pos _))
    _ ≤ (m : ℝ) * M ^ (m - 1) * (ε / ((m : ℝ) * M ^ (m - 1))) := by
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hm_pos.le (pow_nonneg hM_pos.le _))
    _ = ε := mul_div_cancel₀ ε (mul_pos hm_pos (pow_pos hM_pos _)).ne'

/-- **Polynomial pole-pushing at `∞`**: if `K` is compact and `∀ z ∈ K, ‖z‖ < ‖a‖`,
then `(z - a) ^ (-m)` is uniformly approximable on `K` by polynomials (`IsRationalWithPolesIn ∅`). -/
theorem pole_push_to_poly {K : Set ℂ} (hK : IsCompact K) {a : ℂ}
    (ha : ∀ z ∈ K, ‖z‖ < ‖a‖) {m : ℕ} (hm : 1 ≤ m) :
    ApproxBy K ∅ (fun z => (z - a) ^ (-(m : ℤ))) := by
  by_cases hK_empty : K = ∅
  · subst hK_empty
    exact fun _ hε => ⟨fun _ => 0, by simpa using isRationalWithPolesIn_poly ∅ 0,
      fun _ h => False.elim h⟩
  have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
  have ha_pos : 0 < ‖a‖ := by
    obtain ⟨z₀, hz₀⟩ := hK_ne
    exact (norm_nonneg z₀).trans_lt (ha z₀ hz₀)
  have h_theta : ∃ θ : ℝ, θ < 1 ∧ 0 ≤ θ ∧ ∀ z ∈ K, ‖z‖ / ‖a‖ ≤ θ := by
    obtain ⟨z₀, hz₀, h_max⟩ := hK.exists_isMaxOn hK_ne (continuous_id.norm.div_const ‖a‖).continuousOn
    refine ⟨‖z₀‖ / ‖a‖, ?_, div_nonneg (norm_nonneg _) ha_pos.le, fun z hz => h_max hz⟩
    exact (div_lt_one ha_pos).mpr (ha z₀ hz₀)
  obtain ⟨θ, hθ_lt, hθ_nonneg, h_ratio⟩ := h_theta
  have h_inv_approx : ∀ ε' > 0, ∃ N : ℕ, ∀ z ∈ K,
      ‖(z - a)⁻¹ - (- ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k)‖ < ε' := by
    intro ε' hε'
    have h_tend : Tendsto (fun N : ℕ => θ ^ N / (‖a‖ * (1 - θ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => θ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt
      simpa using h0.div_const (‖a‖ * (1 - θ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_tend (Iio_mem_nhds hε'))
    refine ⟨N, fun z hz => ?_⟩
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
    have hza : z - a ≠ 0 := by
      intro h0
      have : z = a := sub_eq_zero.mp h0
      subst this
      exact lt_irrefl _ (ha z hz)
    have hu_lt : ‖z / a‖ ≤ θ := by simpa [norm_div] using h_ratio z hz
    have hu_ne1 : z / a ≠ 1 := by
      intro h1
      have : ‖z / a‖ = 1 := by rw [h1, norm_one]
      linarith
    have h_id : (z - a)⁻¹ = (-a⁻¹) * (1 - z / a)⁻¹ := by
      have hza_eq : z - a = (-a) * (1 - z / a) := by field_simp [ha0]; ring
      rw [hza_eq, mul_inv, neg_inv]
    have h_sum_id : - ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k =
        (-a⁻¹) * ∑ k ∈ Finset.range N, (z / a) ^ k := by
      rw [neg_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_succ']
      field_simp [ha0]
    rw [h_id, h_sum_id, ← mul_sub, norm_mul, geom_partial_sum_sub_inv _ hu_ne1 N, norm_mul]
    have h_a_inv : ‖-a⁻¹‖ = ‖a‖⁻¹ := by rw [norm_neg, norm_inv]
    have h_inv_bound : ‖(1 - z / a)⁻¹‖ ≤ (1 - θ)⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) (z / a)
      simp only [norm_one] at this; linarith
    have h_pow_u : ‖(z / a) ^ N‖ ≤ θ ^ N := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu_lt N
    calc ‖-a⁻¹‖ * (‖(z / a) ^ N‖ * ‖(1 - z / a)⁻¹‖)
        ≤ ‖a‖⁻¹ * (θ ^ N * (1 - θ)⁻¹) := by
          rw [h_a_inv]
          refine mul_le_mul_of_nonneg_left (mul_le_mul h_pow_u h_inv_bound (norm_nonneg _)
            (pow_nonneg hθ_nonneg _)) (inv_nonneg.mpr ha_pos.le)
      _ = θ ^ N / (‖a‖ * (1 - θ)) := by
          field_simp [ha_pos.ne', sub_ne_zero.mpr hθ_lt.ne']
      _ < ε' := hN N le_rfl
  intro ε hε
  let M : ℝ := 1 / (‖a‖ * (1 - θ)) + 1
  have hM_pos : 0 < M := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ε' : ℝ := min 1 (ε / ((m : ℝ) * M ^ (m - 1)))
  have hε' : 0 < ε' := lt_min zero_lt_one (div_pos hε (mul_pos hm_pos (pow_pos hM_pos _)))
  obtain ⟨N, hN⟩ := h_inv_approx ε' hε'
  let P : Polynomial ℂ := - ∑ k ∈ Finset.range N, Polynomial.C (a ^ (-(k + 1 : ℤ))) * Polynomial.X ^ k
  refine ⟨fun z => (P ^ m).eval z, isRationalWithPolesIn_poly ∅ (P ^ m), fun z hz => ?_⟩
  have hP_eval : P.eval z = - ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k := by
    simp only [P, Polynomial.eval_neg]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have h_za_bound : ‖(z - a)⁻¹‖ ≤ 1 / (‖a‖ * (1 - θ)) := by
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
    have hza : z - a ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; subst this; exact lt_irrefl _ (ha z hz)
    have h_id : (z - a)⁻¹ = (-a⁻¹) * (1 - z / a)⁻¹ := by
      have hza_eq : z - a = (-a) * (1 - z / a) := by field_simp [ha0]; ring
      rw [hza_eq, mul_inv, neg_inv]
    rw [h_id, norm_mul, norm_neg, norm_inv, norm_inv]
    have h_inv_bound : (‖1 - z / a‖)⁻¹ ≤ (1 - θ)⁻¹ := by
      refine inv_anti₀ (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) (z / a)
      simp only [norm_one] at this
      have hu_lt : ‖z / a‖ ≤ θ := by simpa [norm_div] using h_ratio z hz
      linarith
    calc ‖a‖⁻¹ * (‖1 - z / a‖)⁻¹ ≤ ‖a‖⁻¹ * (1 - θ)⁻¹ :=
          mul_le_mul_of_nonneg_left h_inv_bound (inv_nonneg.mpr ha_pos.le)
      _ = 1 / (‖a‖ * (1 - θ)) := by
          field_simp [ha_pos.ne', sub_ne_zero.mpr hθ_lt.ne']
  have hza_M : ‖(z - a)⁻¹‖ ≤ M := h_za_bound.trans (by linarith)
  have hP_M : ‖P.eval z‖ ≤ M := by
    rw [hP_eval]
    have h1 := hN z hz
    have h2 : ‖- ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k‖ ≤
        ‖(z - a)⁻¹‖ + ‖(z - a)⁻¹ - (- ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k)‖ := by
      have : - ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k =
          (z - a)⁻¹ - ((z - a)⁻¹ - (- ∑ k ∈ Finset.range N, a ^ (-(k + 1 : ℤ)) * z ^ k)) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith [min_le_left 1 (ε / ((m : ℝ) * M ^ (m - 1)))]
  dsimp only
  rw [Polynomial.eval_pow, zpow_neg, zpow_natCast, ← inv_pow]
  have h_pow_diff := pow_diff_bound (z - a)⁻¹ (P.eval z) M hza_M hP_M m
  calc ‖((z - a)⁻¹) ^ m - (P.eval z) ^ m‖
      ≤ (m : ℝ) * M ^ (m - 1) * ‖(z - a)⁻¹ - P.eval z‖ := h_pow_diff
    _ < (m : ℝ) * M ^ (m - 1) * ε' := by
        rw [hP_eval]
        exact mul_lt_mul_of_pos_left (hN z hz) (mul_pos hm_pos (pow_pos hM_pos _))
    _ ≤ (m : ℝ) * M ^ (m - 1) * (ε / ((m : ℝ) * M ^ (m - 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hm_pos.le (pow_nonneg hM_pos.le _))
    _ = ε := mul_div_cancel₀ ε (mul_pos hm_pos (pow_pos hM_pos _)).ne'

/-- **Runge's connected-component pole-pushing lemma**: if `K` is compact and `a, b` lie in
the same connected component of `ℂ \ K`, then `(z - a) ^ (-m)` is uniformly approximable on `K`
by rational functions with poles only at `b`. -/
theorem pole_push_connectedComponent {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (ha : a ∈ Kᶜ) (hb : b ∈ connectedComponentIn Kᶜ a) {m : ℕ} (hm : 1 ≤ m) :
    ApproxBy K {b} (fun z => (z - a) ^ (-(m : ℤ))) := by
  let S : Set ℂ := {x ∈ Kᶜ | ∀ m' : ℕ, 1 ≤ m' → ApproxBy K {x} (fun z => (z - a) ^ (-(m' : ℤ)))}
  have h_open_K : IsOpen Kᶜ := isOpen_compl_iff.mpr hK.isClosed
  have h_dist_half : ∀ x ∈ Kᶜ, ∃ δ : ℝ, 0 < δ ∧ ∀ y, dist x y < δ →
      y ∈ Kᶜ ∧ (∀ z ∈ K, dist x y < dist y z) ∧ (∀ z ∈ K, dist y x < dist x z) := by
    intro x hx
    obtain ⟨r, hr, h_ball⟩ := Metric.isOpen_iff.mp h_open_K x hx
    refine ⟨r / 3, by linarith, fun y hy => ?_⟩
    have hy_in : y ∈ Kᶜ := h_ball (by rw [Metric.mem_ball, dist_comm]; linarith)
    refine ⟨hy_in, fun z hz => ?_, fun z hz => ?_⟩
    · have hxz : r ≤ dist x z := by
        by_contra hlt
        push Not at hlt
        exact (h_ball (by rw [Metric.mem_ball, dist_comm]; exact hlt)) hz
      have hyz : (2 / 3 : ℝ) * r < dist y z := by
        have := dist_triangle x y z
        linarith
      linarith
    · have hxz : r ≤ dist x z := by
        by_contra hlt
        push Not at hlt
        exact (h_ball (by rw [Metric.mem_ball, dist_comm]; exact hlt)) hz
      rw [dist_comm]
      linarith
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨δ, hδ, h_prop⟩ := h_dist_half x hx.1
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    obtain ⟨hy_in, h_rad, _⟩ := h_prop y hy
    refine ⟨hy_in, fun m' hm' => ?_⟩
    exact approxBy_trans (hx.2 m' hm') fun p hp k hk => by
      rcases hp with rfl
      exact pole_push_disk hK hy_in h_rad hk
  have hS_closed_in : IsClosed (((↑) : ↥(Kᶜ) → ℂ) ⁻¹' S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨x, hx⟩ hx_not
    obtain ⟨δ, hδ, h_prop⟩ := h_dist_half x hx
    refine ⟨((↑) : ↥(Kᶜ) → ℂ) ⁻¹' Metric.ball x δ, ?_,
      (Metric.isOpen_ball.preimage continuous_subtypeVal), ?_⟩
    · rintro ⟨y, hy⟩ hy_ball hyS
      rw [Set.mem_preimage, Metric.mem_ball, dist_comm] at hy_ball
      obtain ⟨_, _, h_rad_yx⟩ := h_prop y hy_ball
      apply hx_not
      refine ⟨hx, fun m' hm' => ?_⟩
      exact approxBy_trans (hyS.2 m' hm') fun p hp k hk => by
        rcases hp with rfl
        exact pole_push_disk hK hx h_rad_yx hk
    · simp [hδ]
  have hS_open_in : IsOpen (((↑) : ↥(Kᶜ) → ℂ) ⁻¹' S) := hS_open.preimage continuous_subtypeVal
  have ha_in_S : (⟨a, ha⟩ : ↥(Kᶜ)) ∈ ((↑) : ↥(Kᶜ) → ℂ) ⁻¹' S := by
    refine ⟨ha, fun m' hm' => approxBy_of_isRational ⟨0, [(a, m', 1)], ?_, fun z => by simp⟩⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨rfl, hm'⟩
  have h_sub_cc : connectedComponent (⟨a, ha⟩ : ↥(Kᶜ)) ⊆ ((↑) : ↥(Kᶜ) → ℂ) ⁻¹' S :=
    IsClopen.connectedComponent_subset ⟨hS_closed_in, hS_open_in⟩ ha_in_S
  have hb_in_K : b ∈ Kᶜ := connectedComponentIn_subset Kᶜ a hb
  have hb_cc : (⟨b, hb_in_K⟩ : ↥(Kᶜ)) ∈ connectedComponent (⟨a, ha⟩ : ↥(Kᶜ)) := by
    rw [connectedComponentIn_eq_image ha] at hb
    obtain ⟨⟨b', hb'⟩, hb_cc, h_eq⟩ := hb
    have : (⟨b, hb_in_K⟩ : ↥(Kᶜ)) = ⟨b', hb'⟩ := Subtype.ext h_eq.symm
    rwa [this]
  have hb_S := h_sub_cc hb_cc
  exact hb_S.2 m hm

/-! ### Part 2: Cauchy integral formula on a rectangle & grid -/

/-- Boundary integral of `f` around the rectangle with opposite corners `a + c * I` and `b + d * I`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma hasDerivAt_half_log_sq_add_sq {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - x₀) ^ 2 + c ^ 2))
      ((x - x₀) / ((x - x₀) ^ 2 + c ^ 2)) x := by
  have h_pos : 0 < (x - x₀) ^ 2 + c ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (t - x₀) ^ 2 + c ^ 2) (2 * (x - x₀)) x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).pow 2 |>.add_const (c ^ 2)
  have h2 := (Real.hasDerivAt_log h_pos.ne').comp x h1
  convert h2.const_mul (1 / 2 : ℝ) using 1
  · funext t; simp [Function.comp_apply]
  · field_simp [h_pos.ne']

private lemma hasDerivAt_arctan_div {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan ((t - x₀) / c))
      (c / ((x - x₀) ^ 2 + c ^ 2)) x := by
  have h_pos : 0 < (x - x₀) ^ 2 + c ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (t - x₀) / c) (1 / c) x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).div_const c
  have h2 := (Real.hasDerivAt_arctan ((x - x₀) / c)).comp x h1
  convert h2 using 1
  · funext t; simp
  · field_simp [hc, h_pos.ne']; ring

private lemma integral_inv_sub_horiz {a b c x₀ y₀ : ℝ} (hc : c ≠ y₀) :
    (∫ x : ℝ in a..b, ((x : ℂ) + c * I - (x₀ + y₀ * I))⁻¹) =
      (((1 / 2 : ℝ) * Real.log ((b - x₀) ^ 2 + (c - y₀) ^ 2) -
        (1 / 2 : ℝ) * Real.log ((a - x₀) ^ 2 + (c - y₀) ^ 2)) : ℝ) -
      I * ((Real.arctan ((b - x₀) / (c - y₀)) - Real.arctan ((a - x₀) / (c - y₀))) : ℝ) := by
  have hcy : c - y₀ ≠ 0 := sub_ne_zero.mpr hc
  let F : ℂ → ℂ := fun _ => 0
  let φ : ℝ → ℂ := fun t =>
    ((1 / 2 : ℝ) * Real.log ((t - x₀) ^ 2 + (c - y₀) ^ 2) : ℂ) -
      I * (Real.arctan ((t - x₀) / (c - y₀)) : ℂ)
  have h_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt φ ((t + c * I - (x₀ + y₀ * I))⁻¹) t := by
    intro t _
    have hR := (hasDerivAt_half_log_sq_add_sq hcy x₀ t).ofReal_comp
    have hI := ((hasDerivAt_arctan_div hcy x₀ t).ofReal_comp).const_mul I
    have h_comb := hR.sub hI
    convert h_comb using 1
    · funext u; simp [φ]
    have h_pos : ((t - x₀) ^ 2 + (c - y₀) ^ 2 : ℝ) ≠ 0 := by positivity
    have h_den : (t : ℂ) + c * I - (x₀ + y₀ * I) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      exact hcy (by simpa using him)
    have h_norm_sq : ((t : ℂ) - x₀) ^ 2 + ((c : ℂ) - y₀) ^ 2 ≠ 0 := by
      exact_mod_cast h_pos
    rw [eq_comm]
    apply eq_inv_of_mul_eq_one_left
    push_cast
    field_simp [h_norm_sq]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h_int : IntervalIntegrable (fun t : ℝ => ((t : ℂ) + c * I - (x₀ + y₀ * I))⁻¹)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ ?_ fun t _ => ?_
    · exact (Complex.continuous_ofReal.add continuous_const).sub continuous_const |>.continuousOn
    · intro h0
      have him := congrArg Complex.im h0
      exact hcy (by simpa using him)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
  simp only [φ]
  push_cast
  ring

private lemma integral_inv_sub_vert {c d x x₀ y₀ : ℝ} (hx : x ≠ x₀) :
    I * (∫ y : ℝ in c..d, ((x : ℂ) + y * I - (x₀ + y₀ * I))⁻¹) =
      (((1 / 2 : ℝ) * Real.log ((x - x₀) ^ 2 + (d - y₀) ^ 2) -
        (1 / 2 : ℝ) * Real.log ((x - x₀) ^ 2 + (c - y₀) ^ 2)) : ℝ) +
      I * ((Real.arctan ((d - y₀) / (x - x₀)) - Real.arctan ((c - y₀) / (x - x₀))) : ℝ) := by
  have hxx : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  let ψ : ℝ → ℂ := fun t =>
    ((1 / 2 : ℝ) * Real.log ((t - y₀) ^ 2 + (x - x₀) ^ 2) : ℂ) +
      I * (Real.arctan ((t - y₀) / (x - x₀)) : ℂ)
  have h_deriv : ∀ t ∈ Set.uIcc c d,
      HasDerivAt ψ (I * (x + t * I - (x₀ + y₀ * I))⁻¹) t := by
    intro t _
    have hR := (hasDerivAt_half_log_sq_add_sq hxx y₀ t).ofReal_comp
    have hI := ((hasDerivAt_arctan_div hxx y₀ t).ofReal_comp).const_mul I
    have h_comb := hR.add hI
    convert h_comb using 1
    · funext u; simp [ψ]
    have h_pos : ((t - y₀) ^ 2 + (x - x₀) ^ 2 : ℝ) ≠ 0 := by positivity
    have h_den : (x : ℂ) + t * I - (x₀ + y₀ * I) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      exact hxx (by simpa using hre)
    have h_norm_sq : ((t : ℂ) - y₀) ^ 2 + ((x : ℂ) - x₀) ^ 2 ≠ 0 := by
      exact_mod_cast h_pos
    rw [eq_comm, ← mul_left_inj' h_den, mul_assoc, inv_mul_cancel₀ h_den, mul_one]
    push_cast
    field_simp [h_norm_sq]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h_int : IntervalIntegrable (fun t : ℝ => I * ((x : ℂ) + t * I - (x₀ + y₀ * I))⁻¹)
      MeasureTheory.volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun t _ => ?_)
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const |>.continuousOn
    · intro h0
      have hre := congrArg Complex.re h0
      exact hxx (by simpa using hre)
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
  simp only [ψ]
  push_cast
  rw [add_comm ((d - y₀) ^ 2) ((x - x₀) ^ 2), add_comm ((c - y₀) ^ 2) ((x - x₀) ^ 2)]
  ring

/-- The boundary integral of `(w - z₀)⁻¹` around a rectangle containing `z₀` in its interior
equals `2 * π * I`. -/
theorem rectIntegral_inv_sub {a b c d : ℝ} {z₀ : ℂ}
    (hx : a < z₀.re ∧ z₀.re < b) (hy : c < z₀.im ∧ z₀.im < d) :
    rectIntegral (fun w => (w - z₀)⁻¹) a b c d = 2 * Real.pi * I := by
  have hz₀ : z₀ = z₀.re + z₀.im * I := (Complex.re_add_im z₀).symm
  rw [rectIntegral]
  have hb1 : c ≠ z₀.im := hy.1.ne
  have hb2 : d ≠ z₀.im := hy.2.ne'
  have hb3 : b ≠ z₀.re := hx.2.ne'
  have hb4 : a ≠ z₀.re := hx.1.ne
  have h_eq : ∀ (x y : ℝ), (x + y * I - z₀)⁻¹ = (x + y * I - (z₀.re + z₀.im * I))⁻¹ := by
    intro x y; rw [← hz₀]
  simp_rw [h_eq]
  rw [integral_inv_sub_horiz hb1, integral_inv_sub_horiz hb2,
    integral_inv_sub_vert hb3, integral_inv_sub_vert hb4]
  have h_arc1 : Real.arctan ((b - z₀.re) / (d - z₀.im)) +
      Real.arctan ((d - z₀.im) / (b - z₀.re)) = Real.pi / 2 := by
    have hpos : 0 < (b - z₀.re) / (d - z₀.im) := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    have := Real.arctan_inv_of_pos hpos
    rw [inv_div] at this
    linarith
  have h_arc2 : Real.arctan ((a - z₀.re) / (c - z₀.im)) +
      Real.arctan ((c - z₀.im) / (a - z₀.re)) = Real.pi / 2 := by
    have hpos : 0 < (a - z₀.re) / (c - z₀.im) :=
      div_pos_of_neg_of_neg (sub_neg.mpr hx.1) (sub_neg.mpr hy.1)
    have := Real.arctan_inv_of_pos hpos
    rw [inv_div] at this
    linarith
  have h_arc3 : Real.arctan ((b - z₀.re) / (c - z₀.im)) +
      Real.arctan ((c - z₀.im) / (b - z₀.re)) = -(Real.pi / 2) := by
    have hneg : (b - z₀.re) / (c - z₀.im) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr hx.2) (sub_neg.mpr hy.1)
    have := Real.arctan_inv_of_neg hneg
    rw [inv_div] at this
    linarith
  have h_arc4 : Real.arctan ((a - z₀.re) / (d - z₀.im)) +
      Real.arctan ((d - z₀.im) / (a - z₀.re)) = -(Real.pi / 2) := by
    have hneg : (a - z₀.re) / (d - z₀.im) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hx.1) (sub_pos.mpr hy.2)
    have := Real.arctan_inv_of_neg hneg
    rw [inv_div] at this
    linarith
  have h_arc_sum : (-(Real.arctan ((b - z₀.re) / (c - z₀.im)) -
      Real.arctan ((a - z₀.re) / (c - z₀.im))) +
      (Real.arctan ((b - z₀.re) / (d - z₀.im)) - Real.arctan ((a - z₀.re) / (d - z₀.im))) +
      (Real.arctan ((d - z₀.im) / (b - z₀.re)) - Real.arctan ((c - z₀.im) / (b - z₀.re))) -
      (Real.arctan ((d - z₀.im) / (a - z₀.re)) - Real.arctan ((c - z₀.im) / (a - z₀.re)))) =
      2 * Real.pi := by
    linarith
  calc (((1 / 2 : ℝ) * Real.log ((b - z₀.re) ^ 2 + (c - z₀.im) ^ 2) -
        (1 / 2 : ℝ) * Real.log ((a - z₀.re) ^ 2 + (c - z₀.im) ^ 2) : ℝ) : ℂ) -
      I * (Real.arctan ((b - z₀.re) / (c - z₀.im)) - Real.arctan ((a - z₀.re) / (c - z₀.im)) : ℝ) -
      ((((1 / 2 : ℝ) * Real.log ((b - z₀.re) ^ 2 + (d - z₀.im) ^ 2) -
        (1 / 2 : ℝ) * Real.log ((a - z₀.re) ^ 2 + (d - z₀.im) ^ 2) : ℝ) : ℂ) -
      I * (Real.arctan ((b - z₀.re) / (d - z₀.im)) - Real.arctan ((a - z₀.re) / (d - z₀.im)) : ℝ)) +
      ((((1 / 2 : ℝ) * Real.log ((b - z₀.re) ^ 2 + (d - z₀.im) ^ 2) -
        (1 / 2 : ℝ) * Real.log ((b - z₀.re) ^ 2 + (c - z₀.im) ^ 2) : ℝ) : ℂ) +
      I * (Real.arctan ((d - z₀.im) / (b - z₀.re)) - Real.arctan ((c - z₀.im) / (b - z₀.re)) : ℝ)) -
      ((((1 / 2 : ℝ) * Real.log ((a - z₀.re) ^ 2 + (d - z₀.im) ^ 2) -
        (1 / 2 : ℝ) * Real.log ((a - z₀.re) ^ 2 + (c - z₀.im) ^ 2) : ℝ) : ℂ) +
      I * (Real.arctan ((d - z₀.im) / (a - z₀.re)) - Real.arctan ((c - z₀.im) / (a - z₀.re)) : ℝ))
      = I * (((-(Real.arctan ((b - z₀.re) / (c - z₀.im)) -
          Real.arctan ((a - z₀.re) / (c - z₀.im))) +
          (Real.arctan ((b - z₀.re) / (d - z₀.im)) - Real.arctan ((a - z₀.re) / (d - z₀.im))) +
          (Real.arctan ((d - z₀.im) / (b - z₀.re)) - Real.arctan ((c - z₀.im) / (b - z₀.re))) -
          (Real.arctan ((d - z₀.im) / (a - z₀.re)) - Real.arctan ((c - z₀.im) / (a - z₀.re)))) : ℝ) : ℂ) := by
          push_cast; ring
    _ = I * ((2 * Real.pi : ℝ) : ℂ) := by rw [h_arc_sum]
    _ = 2 * Real.pi * I := by push_cast; ring

/-- **Cauchy's integral formula on a rectangle**: for `f` holomorphic on an open set `U`
containing `[a, b] × [c, d]`:
1. if `z₀ ∉ [a, b] × [c, d]`, the boundary integral of `w ↦ f w / (w - z₀)` is `0`;
2. if `z₀ ∈ (a, b) × (c, d)`, it equals `2 * π * I * f z₀`. -/
theorem cauchy_rect_exterior {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h_sub : Set.Icc a b ×ℂ Set.Icc c d ⊆ U) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Set.Icc a b ×ℂ Set.Icc c d) :
    rectIntegral (fun w => f w / (w - z₀)) a b c d = 0 := by
  have h_rect_diff : DifferentiableOn ℂ (fun w => f w / (w - z₀)) (Set.Icc a b ×ℂ Set.Icc c d) := by
    refine (hf.mono h_sub).div (differentiableOn_id.sub (differentiableOn_const z₀)) ?_
    intro w hw
    exact sub_ne_zero.mpr fun h => hz₀ (h ▸ hw)
  have h_eq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w => f w / (w - z₀)) (a + c * I) (b + d * I) ?_
  · simpa [rectIntegral] using h_eq
  · convert h_rect_diff using 1
    simp [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]

theorem cauchy_rect_interior {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h_sub : Set.Icc a b ×ℂ Set.Icc c d ⊆ U) {z₀ : ℂ}
    (hx : a < z₀.re ∧ z₀.re < b) (hy : c < z₀.im ∧ z₀.im < d) :
    rectIntegral (fun w => f w / (w - z₀)) a b c d = 2 * Real.pi * I * f z₀ := by
  have hz₀_in : z₀ ∈ Set.Icc a b ×ℂ Set.Icc c d :=
    ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
  have hz₀_U : z₀ ∈ U := h_sub hz₀_in
  let g : ℂ → ℂ := fun w => if w = z₀ then deriv f z₀ else (f w - f z₀) / (w - z₀)
  have hg_cont : ContinuousOn g (Set.Icc a b ×ℂ Set.Icc c d) := by
    intro w hw
    by_cases hwz : w = z₀
    · subst hwz
      have h_deriv : HasDerivAt f (deriv f w) w :=
        (hf.differentiableAt (hU.mem_nhds hz₀_U)).hasDerivAt
      have h_tend := hasDerivAt_iff_tendsto_slope.mp h_deriv
      have h_tend' : ContinuousWithinAt g {w}ᶜ w := by
        simp only [ContinuousWithinAt, g, ↓reduceIte]
        refine h_tend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy' : y ≠ w := hy
        simp [hy', slope_def_field]
      exact (continuousWithinAt_compl_self.mp h_tend').continuousWithinAt
    · have hwU : w ∈ U := h_sub hw
      have h_diff_at : DifferentiableAt ℂ (fun y => (f y - f z₀) / (y - z₀)) w :=
        ((hf.differentiableAt (hU.mem_nhds hwU)).sub (differentiableAt_const _)).div
          ((differentiableAt_id).sub (differentiableAt_const _)) (sub_ne_zero.mpr hwz)
      have h_ev : g =ᶠ[𝓝 w] (fun y => (f y - f z₀) / (y - z₀)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hwz] with y hy
        simp [g, Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
        simp [hy]
      exact (h_diff_at.continuousAt.congr h_ev.symm).continuousWithinAt
  have hg_zero : rectIntegral g a b c d = 0 := by
    have h_eq := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g (a + c * I) (b + d * I) {z₀} (Set.countable_singleton z₀) ?_ ?_
    · simpa [rectIntegral] using h_eq
    · convert hg_cont using 1
      simp [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
    · intro w hw
      have hw_ne : w ≠ z₀ := hw.2
      have hw_rect : w ∈ Set.Icc a b ×ℂ Set.Icc c d := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          sub_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          zero_add, add_zero, min_eq_left hab.le, max_eq_right hab.le,
          min_eq_left hcd.le, max_eq_right hcd.le] at hw
        exact ⟨⟨hw.1.1.1.le, hw.1.1.2.le⟩, ⟨hw.1.2.1.le, hw.1.2.2.le⟩⟩
      have hwU : w ∈ U := h_sub hw_rect
      have h_diff_at : DifferentiableAt ℂ (fun y => (f y - f z₀) / (y - z₀)) w :=
        ((hf.differentiableAt (hU.mem_nhds hwU)).sub (differentiableAt_const _)).div
          ((differentiableAt_id).sub (differentiableAt_const _)) (sub_ne_zero.mpr hw_ne)
      refine h_diff_at.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hw_ne] with y hy
      have hy' : y ≠ z₀ := hy
      simp [g, hy']
  have h_split : ∀ w : ℂ, w ≠ z₀ → f w / (w - z₀) = g w + f z₀ * (w - z₀)⁻¹ := by
    intro w hw
    simp only [g, hw, ↓reduceIte]
    field_simp [sub_ne_zero.mpr hw]
    ring
  have h_horiz : ∀ y : ℝ, y ∈ Set.Icc c d → y ≠ z₀.im →
      (∫ x : ℝ in a..b, f (x + y * I) / (x + y * I - z₀)) =
        (∫ x : ℝ in a..b, g (x + y * I)) +
          f z₀ * (∫ x : ℝ in a..b, (x + y * I - z₀)⁻¹) := by
    intro y hy_in hy'
    have h_ne : ∀ x : ℝ, (x : ℂ) + y * I ≠ z₀ := by
      intro x h0
      have him := congrArg Complex.im h0
      exact hy' (by simpa using him)
    have h_inv_int : IntervalIntegrable (fun x : ℝ => (x + y * I - z₀)⁻¹)
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ ?_ fun x _ => sub_ne_zero.mpr (h_ne x))
      exact (Complex.continuous_ofReal.add continuous_const).sub continuous_const |>.continuousOn
    have h_g_int : IntervalIntegrable (fun x : ℝ => g (x + y * I))
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
      intro x hx'
      rw [Set.uIcc_of_le hab.le] at hx'
      exact ⟨by simpa using hx', by simpa using hy_in⟩
    have h_congr : Set.EqOn (fun x : ℝ => f (x + y * I) / (x + y * I - z₀))
        (fun x : ℝ => g (x + y * I) + f z₀ * (x + y * I - z₀)⁻¹) (Set.uIcc a b) :=
      fun x _ => h_split _ (h_ne x)
    rw [intervalIntegral.integral_congr h_congr,
      intervalIntegral.integral_add h_g_int (h_inv_int.const_mul (f z₀)),
      intervalIntegral.integral_const_mul]
  have h_vert : ∀ x : ℝ, x ∈ Set.Icc a b → x ≠ z₀.re →
      (∫ y : ℝ in c..d, f (x + y * I) / (x + y * I - z₀)) =
        (∫ y : ℝ in c..d, g (x + y * I)) +
          f z₀ * (∫ y : ℝ in c..d, (x + y * I - z₀)⁻¹) := by
    intro x hx_in hx'
    have h_ne : ∀ y : ℝ, (x : ℂ) + y * I ≠ z₀ := by
      intro y h0
      have hre := congrArg Complex.re h0
      exact hx' (by simpa using hre)
    have h_inv_int : IntervalIntegrable (fun y : ℝ => (x + y * I - z₀)⁻¹)
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ ?_ fun y _ => sub_ne_zero.mpr (h_ne y))
      exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const |>.continuousOn
    have h_g_int : IntervalIntegrable (fun y : ℝ => g (x + y * I))
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      intro y hy'
      rw [Set.uIcc_of_le hcd.le] at hy'
      exact ⟨by simpa using hx_in, by simpa using hy'⟩
    have h_congr : Set.EqOn (fun y : ℝ => f (x + y * I) / (x + y * I - z₀))
        (fun y : ℝ => g (x + y * I) + f z₀ * (x + y * I - z₀)⁻¹) (Set.uIcc c d) :=
      fun y _ => h_split _ (h_ne y)
    rw [intervalIntegral.integral_congr h_congr,
      intervalIntegral.integral_add h_g_int (h_inv_int.const_mul (f z₀)),
      intervalIntegral.integral_const_mul]
  have h_rect_split : rectIntegral (fun w => f w / (w - z₀)) a b c d =
      rectIntegral g a b c d + f z₀ * rectIntegral (fun w => (w - z₀)⁻¹) a b c d := by
    simp only [rectIntegral]
    rw [h_horiz c (Set.left_mem_Icc.mpr hcd.le) hy.1.ne,
      h_horiz d (Set.right_mem_Icc.mpr hcd.le) hy.2.ne',
      h_vert b (Set.right_mem_Icc.mpr hab.le) hx.2.ne',
      h_vert a (Set.left_mem_Icc.mpr hab.le) hx.1.ne]
    ring
  rw [h_rect_split, hg_zero, zero_add, rectIntegral_inv_sub hx hy]
  ring

/-! ### Part 3: Riemann sum approximation, grid Cauchy formula, and Runge's theorems -/

lemma approxBy_mono {K E₁ E₂ : Set ℂ} (hE : E₁ ⊆ E₂) {f : ℂ → ℂ}
    (hf : ApproxBy K E₁ f) : ApproxBy K E₂ f := by
  intro ε hε
  obtain ⟨r, ⟨p, terms, hterms, hr⟩, h⟩ := hf ε hε
  exact ⟨r, ⟨p, terms, fun t ht => ⟨hE (hterms t ht).1, (hterms t ht).2⟩, hr⟩, h⟩

private lemma approxBy_intervalIntegral {K : Set ℂ} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) {γ g : ℝ → ℂ}
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_disj : γ '' Set.Icc a b ⊆ Kᶜ)
    (hg_cont : ContinuousOn g (Set.Icc a b)) :
    ApproxBy K (γ '' Set.Icc a b) (fun z => ∫ s in a..b, g s / (γ s - z)) := by
  intro ε hε
  by_cases hK_empty : K = ∅
  · subst hK_empty
    exact ⟨fun _ => 0, by simpa using isRationalWithPolesIn_poly _ 0, fun _ h => False.elim h⟩
  by_cases hab_eq : a = b
  · subst hab_eq
    refine ⟨fun _ => 0, by simpa using isRationalWithPolesIn_poly _ 0, fun z _ => ?_⟩
    simpa using hε
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
  let F : ℝ × ℂ → ℂ := fun p => g p.1 / (γ p.1 - p.2)
  have hF_cont : ContinuousOn F (Set.Icc a b ×ˢ K) := by
    refine (hg_cont.comp continuousOn_fst (fun p (hp : p ∈ Set.Icc a b ×ˢ K) => hp.1)).div ?_ ?_
    · exact (hγ_cont.comp continuousOn_fst (fun p (hp : p ∈ Set.Icc a b ×ˢ K) => hp.1)).sub
        continuousOn_snd
    · intro p hp
      exact sub_ne_zero.mpr fun h0 => hγ_disj ⟨p.1, hp.1, rfl⟩ (h0 ▸ hp.2)
  have hF_uc : UniformContinuousOn F (Set.Icc a b ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF_cont
  let η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc η hη
  obtain ⟨M, hM_lt⟩ := exists_nat_one_div_lt (div_pos hδ (sub_pos.mpr hab_lt))
  let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  have h_step_lt : (b - a) / N < δ := by
    have h1 : (1 : ℝ) / N < δ / (b - a) := by simpa [N] using hM_lt
    calc (b - a) / N = (b - a) * (1 / N) := by ring
      _ < (b - a) * (δ / (b - a)) := mul_lt_mul_of_pos_left h1 (sub_pos.mpr hab_lt)
      _ = δ := mul_div_cancel₀ δ (sub_pos.mpr hab_lt).ne'
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / N
  have ht_mem : ∀ k ≤ N, t k ∈ Set.Icc a b := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (k : ℝ) * (b - a) / N := by positivity
      dsimp [t]; linarith
    · dsimp [t]
      have : (k : ℝ) * (b - a) / N ≤ b - a := by
        rw [div_le_iff₀ hN_pos, mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_right hkN (sub_nonneg.mpr hab)
      linarith
  let terms : List (ℂ × ℕ × ℂ) := (List.range N).map fun k =>
    (γ (t k), 1, -(((b - a : ℝ) / N : ℂ) * g (t k)))
  have h_rat : IsRationalWithPolesIn (γ '' Set.Icc a b)
      (fun z => ∑ k ∈ Finset.range N, ((b - a : ℝ) / N : ℂ) * g (t k) / (γ (t k) - z)) := by
    refine ⟨0, terms, ?_, fun z => ?_⟩
    · intro p hp
      simp only [terms, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact ⟨⟨t k, ht_mem k hk.le, rfl⟩, le_rfl⟩
    · simp only [Polynomial.eval_zero, zero_add, terms, List.map_map]
      have h_range : ∀ n (φ : ℕ → ℂ), ∑ k ∈ Finset.range n, φ k = ((List.range n).map φ).sum := by
        intro n φ
        induction n with
        | zero => simp
        | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]
      rw [h_range N]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, zpow_neg, zpow_natCast, pow_one]
      by_cases h0 : γ (t k) - z = 0
      · have h0' : z - γ (t k) = 0 := by linear_combination -h0
        simp [h0, h0']
      · have h0' : z - γ (t k) ≠ 0 := fun h => h0 (by linear_combination -h)
        field_simp [h0, h0']
        ring
  refine ⟨fun z => ∑ k ∈ Finset.range N, ((b - a : ℝ) / N : ℂ) * g (t k) / (γ (t k) - z),
    h_rat, fun z hz => ?_⟩
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    simp only [t]
    rw [mul_div_cancel_left₀ _ hN_pos.ne']
    ring
  have h_sub_int : ∀ k < N, IntervalIntegrable (fun s => g s / (γ s - z))
      MeasureTheory.volume (t k) (t (k + 1)) := by
    intro k hk
    refine ContinuousOn.intervalIntegrable ?_
    have h_step_nonneg : t k ≤ t (k + 1) := by
      have : t (k + 1) - t k = (b - a) / N := by dsimp [t]; push_cast; ring
      linarith [div_nonneg (sub_nonneg.mpr hab) hN_pos.le]
    have h_sub_icc : Set.uIcc (t k) (t (k + 1)) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le h_step_nonneg]
      exact Set.Icc_subset_Icc (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2
    refine (hg_cont.mono h_sub_icc).div ((hγ_cont.mono h_sub_icc).sub continuousOn_const) ?_
    intro s hs
    exact sub_ne_zero.mpr fun h0 => hγ_disj ⟨s, h_sub_icc hs, rfl⟩ (h0 ▸ hz)
  have h_sum_int : (∫ s in a..b, g s / (γ s - z)) =
      ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), g s / (γ s - z) := by
    rw [← ht0, ← htN]
    exact (intervalIntegral.sum_integral_adjacent_intervals h_sub_int).symm
  have h_term_int : ∀ k ∈ Finset.range N,
      ((b - a : ℝ) / N : ℂ) * g (t k) / (γ (t k) - z) =
        ∫ _ in t k..t (k + 1), g (t k) / (γ (t k) - z) := by
    intro k _
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have h_diff : t (k + 1) - t k = (b - a) / N := by
      dsimp [t]; push_cast; ring
    rw [h_diff]
    push_cast
    ring
  dsimp only
  rw [h_sum_int]
  have h_diff_eq : (∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), g s / (γ s - z)) -
      ∑ k ∈ Finset.range N, ((b - a : ℝ) / N : ℂ) * g (t k) / (γ (t k) - z) =
      ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), (g s / (γ s - z) - g (t k) / (γ (t k) - z)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h_term_int k hk, ← intervalIntegral.integral_sub (h_sub_int k (Finset.mem_range.mp hk))
      intervalIntegrable_const]
  rw [h_diff_eq]
  have h_bound_each : ∀ k ∈ Finset.range N,
      ‖∫ s in t k..t (k + 1), (g s / (γ s - z) - g (t k) / (γ (t k) - z))‖ ≤
        η * ((b - a) / N) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have h_tk_le : t k ≤ t (k + 1) := by
      have : t (k + 1) - t k = (b - a) / N := by dsimp [t]; push_cast; ring
      linarith [div_nonneg (sub_nonneg.mpr hab) hN_pos.le]
    have h_step_eq : t (k + 1) - t k = (b - a) / N := by dsimp [t]; push_cast; ring
    calc ‖∫ s in t k..t (k + 1), (g s / (γ s - z) - g (t k) / (γ (t k) - z))‖
        ≤ η * |t (k + 1) - t k| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          rw [Set.uIoc_of_le h_tk_le] at hs
          have hs_mem : s ∈ Set.Icc a b :=
            ⟨(ht_mem k hk_lt.le).1.trans hs.1.le, hs.2.trans (ht_mem (k + 1) hk_lt).2⟩
          have h_dist : dist (s, z) (t k, z) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
            linarith [hs.2, h_step_eq, h_step_lt]
          simpa [F, dist_eq_norm] using
            (hδ_uc (s, z) ⟨hs_mem, hz⟩ (t k, z) ⟨ht_mem k hk_lt.le, hz⟩ h_dist).le
      _ = η * ((b - a) / N) := by rw [abs_of_nonneg (by positivity), h_step_eq]
  calc ‖∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), (g s / (γ s - z) - g (t k) / (γ (t k) - z))‖
      ≤ ∑ k ∈ Finset.range N, ‖∫ s in t k..t (k + 1), (g s / (γ s - z) - g (t k) / (γ (t k) - z))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, η * ((b - a) / N) := Finset.sum_le_sum h_bound_each
    _ = (N : ℝ) * (η * ((b - a) / N)) := by simp
    _ = (b - a) * (ε / (b - a + 1)) := by
        dsimp [η]; field_simp [hN_pos.ne']
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

private lemma finset_sum_shift_sub {α : Type*} [DecidableEq α] (G : Finset α)
    (next prev : α → α) (h_inv : ∀ q, prev (next q) = q ∧ next (prev q) = q)
    (F : α → ℂ) :
    ∑ q ∈ G, (F q - F (next q)) =
      (∑ q ∈ G.filter (fun q => prev q ∉ G), F q) -
      (∑ q ∈ G.filter (fun q => next q ∉ G), F (next q)) := by
  have h1 : ∑ q ∈ G, F q =
      (∑ q ∈ G.filter (fun q => prev q ∈ G), F q) +
      (∑ q ∈ G.filter (fun q => prev q ∉ G), F q) :=
    (Finset.sum_filter_add_sum_filter_not G (fun q => prev q ∈ G) F).symm
  have h2 : ∑ q ∈ G, F (next q) =
      (∑ q ∈ G.filter (fun q => next q ∈ G), F (next q)) +
      (∑ q ∈ G.filter (fun q => next q ∉ G), F (next q)) :=
    (Finset.sum_filter_add_sum_filter_not G (fun q => next q ∈ G) (fun q => F (next q))).symm
  have h_bij : ∑ q ∈ G.filter (fun q => next q ∈ G), F (next q) =
      ∑ q ∈ G.filter (fun q => prev q ∈ G), F q := by
    refine Finset.sum_bij (fun q _ => next q) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.2, by rw [(h_inv q).1]; exact hq.1⟩
    · intro q₁ _ q₂ _ h
      calc q₁ = prev (next q₁) := (h_inv q₁).1.symm
        _ = prev (next q₂) := by rw [h]
        _ = q₂ := (h_inv q₂).1
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact ⟨prev q, Finset.mem_filter.mpr ⟨hq.2, by rw [(h_inv q).2]; exact hq.1⟩, (h_inv q).2⟩
    · intro q _; rfl
  rw [Finset.sum_sub_distrib, h1, h2, h_bij]
  ring

private def gridSq (δ : ℝ) (q : ℤ × ℤ) : Set ℂ :=
  Set.Icc ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ) ×ℂ
    Set.Icc ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ)

private noncomputable def gridHorizEdge (f : ℂ → ℂ) (δ : ℝ) (q : ℤ × ℤ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in (q.1 : ℝ) * δ..((q.1 + 1 : ℤ) : ℝ) * δ,
    f (x + ((q.2 : ℝ) * δ) * I) / (x + ((q.2 : ℝ) * δ) * I - z)

private noncomputable def gridVertEdge (f : ℂ → ℂ) (δ : ℝ) (q : ℤ × ℤ) (z : ℂ) : ℂ :=
  I * ∫ y : ℝ in (q.2 : ℝ) * δ..((q.2 + 1 : ℤ) : ℝ) * δ,
    f (((q.1 : ℝ) * δ) + y * I) / (((q.1 : ℝ) * δ) + y * I - z)

private noncomputable def gridRhs (f : ℂ → ℂ) (δ : ℝ) (G : Finset (ℤ × ℤ)) (z : ℂ) : ℂ :=
  (∑ q ∈ G.filter (fun q => (q.1, q.2 - 1) ∉ G), gridHorizEdge f δ q z) -
  (∑ q ∈ G.filter (fun q => (q.1, q.2 + 1) ∉ G), gridHorizEdge f δ (q.1, q.2 + 1) z) +
  ((∑ q ∈ G.filter (fun q => (q.1 + 1, q.2) ∉ G), gridVertEdge f δ (q.1 + 1, q.2) z) -
  (∑ q ∈ G.filter (fun q => (q.1 - 1, q.2) ∉ G), gridVertEdge f δ q z))

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℂ) (L : ι → ℂ)
    (h : ∀ i ∈ s, Tendsto (F i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i ∈ s, F i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma grid_rect_sum (f : ℂ → ℂ) (δ : ℝ) (G : Finset (ℤ × ℤ)) (z' : ℂ) :
    (∑ q ∈ G, rectIntegral (fun w => f w / (w - z'))
      ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ)
      ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ)) = gridRhs f δ G z' := by
  have h_each : ∀ q ∈ G, rectIntegral (fun w => f w / (w - z'))
      ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ)
      ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) =
      (gridHorizEdge f δ q z' - gridHorizEdge f δ (q.1, q.2 + 1) z') +
      (gridVertEdge f δ (q.1 + 1, q.2) z' - gridVertEdge f δ q z') := by
    intro q _
    simp only [rectIntegral, gridHorizEdge, gridVertEdge, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    ring
  rw [Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
  have h_horiz := finset_sum_shift_sub G (fun q => (q.1, q.2 + 1)) (fun q => (q.1, q.2 - 1))
    (fun ⟨i, j⟩ => by constructor <;> ext <;> simp) (fun q => gridHorizEdge f δ q z')
  have h_vert := finset_sum_shift_sub G (fun q => (q.1 + 1, q.2)) (fun q => (q.1 - 1, q.2))
    (fun ⟨i, j⟩ => by constructor <;> ext <;> simp) (fun q => gridVertEdge f δ q z')
  rw [h_horiz]
  have h_vert' : ∑ q ∈ G, (gridVertEdge f δ (q.1 + 1, q.2) z' - gridVertEdge f δ q z') =
      (∑ q ∈ G.filter (fun q => (q.1 + 1, q.2) ∉ G), gridVertEdge f δ (q.1 + 1, q.2) z') -
      (∑ q ∈ G.filter (fun q => (q.1 - 1, q.2) ∉ G), gridVertEdge f δ q z') := by
    have : ∑ q ∈ G, (gridVertEdge f δ (q.1 + 1, q.2) z' - gridVertEdge f δ q z') =
        - ∑ q ∈ G, (gridVertEdge f δ q z' - gridVertEdge f δ (q.1 + 1, q.2) z') := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [this, h_vert]
    ring
  rw [h_vert']
  rfl

private lemma edge_integral_continuousAt {f : ℂ → ℂ} {U K : Set ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ K)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → ℂ)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) (hγ_sub : γ '' Set.Icc a b ⊆ U \ K) :
    ContinuousAt (fun w₀ => ∫ s : ℝ in a..b, f (γ s) / (γ s - w₀)) z := by
  have hγ_disj : ∀ s ∈ Set.Icc a b, γ s ≠ z := fun s hs h0 =>
    (hγ_sub ⟨s, hs, rfl⟩).2 (h0 ▸ hz)
  have h_pos_dist : ∃ ρ > 0, ∀ s ∈ Set.Icc a b, ρ ≤ dist (γ s) z := by
    have h_img_comp : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hγ_cont
    by_cases h_img_ne : (γ '' Set.Icc a b).Nonempty
    · obtain ⟨w₀, hw₀, h_min⟩ := h_img_comp.exists_isMinOn h_img_ne
        (continuous_id.dist continuous_const).continuousOn
      obtain ⟨s₀, hs₀, rfl⟩ := hw₀
      exact ⟨dist (γ s₀) z, dist_pos.mpr (hγ_disj s₀ hs₀), fun s hs => h_min ⟨s, hs, rfl⟩⟩
    · exact ⟨1, zero_lt_one, fun s hs => False.elim (h_img_ne ⟨γ s, s, hs, rfl⟩)⟩
  obtain ⟨ρ, hρ_pos, hρ_dist⟩ := h_pos_dist
  have h_f_cont : ContinuousOn (fun s => ‖f (γ s)‖) (Set.Icc a b) :=
    (hf.continuousOn.comp hγ_cont fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image h_f_cont
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg (f (γ a))).trans (hM₀ ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  let C : ℝ := (b - a) * (M₀ / ((ρ / 2) * ρ))
  have hC_nonneg : 0 ≤ C := by positivity
  have h_lip : ∀ w₀ ∈ Metric.ball z (ρ / 2),
      dist (∫ s : ℝ in a..b, f (γ s) / (γ s - w₀)) (∫ s : ℝ in a..b, f (γ s) / (γ s - z)) ≤
        C * dist w₀ z := by
    intro w₀ hw₀
    have h_int_w₀ : IntervalIntegrable (fun s => f (γ s) / (γ s - w₀)) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine (hf.continuousOn.comp hγ_cont fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1).div
        (hγ_cont.sub continuousOn_const) fun s hs h0 => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hw₀
      have h1 : ρ ≤ ‖γ s - z‖ := by simpa [dist_eq_norm] using hρ_dist s hs
      have h2 : ‖γ s - z‖ ≤ ‖γ s - w₀‖ + ‖w₀ - z‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (γ s - w₀) (w₀ - z)
      rw [h0, norm_zero, zero_add] at h2
      linarith
    have h_int_z : IntervalIntegrable (fun s => f (γ s) / (γ s - z)) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine (hf.continuousOn.comp hγ_cont fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1).div
        (hγ_cont.sub continuousOn_const) fun s hs h0 => hγ_disj s hs (sub_eq_zero.mp h0)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub h_int_w₀ h_int_z]
    calc ‖∫ s : ℝ in a..b, (f (γ s) / (γ s - w₀) - f (γ s) / (γ s - z))‖
        ≤ (M₀ / ((ρ / 2) * ρ) * dist w₀ z) * |b - a| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          rw [Set.uIoc_of_le hab] at hs
          have hs_icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
          have h_nz1 : γ s - w₀ ≠ 0 := by
            rw [Metric.mem_ball, dist_eq_norm] at hw₀
            have h1 : ρ ≤ ‖γ s - z‖ := by simpa [dist_eq_norm] using hρ_dist s hs_icc
            have h2 : ‖γ s - z‖ ≤ ‖γ s - w₀‖ + ‖w₀ - z‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (γ s - w₀) (w₀ - z)
            intro h0; rw [h0, norm_zero, zero_add] at h2; linarith
          have h_nz2 : γ s - z ≠ 0 := sub_ne_zero.mpr (hγ_disj s hs_icc)
          have h_id : f (γ s) / (γ s - w₀) - f (γ s) / (γ s - z) =
              f (γ s) * (w₀ - z) / ((γ s - w₀) * (γ s - z)) := by
            field_simp [h_nz1, h_nz2]; ring
          rw [h_id, norm_div, norm_mul, norm_mul]
          have h_den1 : ρ / 2 ≤ ‖γ s - w₀‖ := by
            rw [Metric.mem_ball, dist_eq_norm] at hw₀
            have h1 : ρ ≤ ‖γ s - z‖ := by simpa [dist_eq_norm] using hρ_dist s hs_icc
            have h2 : ‖γ s - z‖ ≤ ‖γ s - w₀‖ + ‖w₀ - z‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (γ s - w₀) (w₀ - z)
            linarith
          have h_den2 : ρ ≤ ‖γ s - z‖ := by simpa [dist_eq_norm] using hρ_dist s hs_icc
          have h_num : ‖f (γ s)‖ ≤ M₀ := hM₀ ⟨s, hs_icc, rfl⟩
          calc ‖f (γ s)‖ * ‖w₀ - z‖ / (‖γ s - w₀‖ * ‖γ s - z‖)
              ≤ M₀ * ‖w₀ - z‖ / ((ρ / 2) * ρ) := by
                refine div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right h_num (norm_nonneg _))
                  (by positivity)
                  (mul_le_mul h_den1 h_den2 hρ_pos.le (norm_nonneg _))
            _ = M₀ / ((ρ / 2) * ρ) * dist w₀ z := by
                rw [dist_eq_norm]; ring
      _ = C * dist w₀ z := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]; dsimp [C]; ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (ρ / 2) (ε / (C + 1)), lt_min (half_pos hρ_pos) (div_pos hε (by linarith)),
    fun {w₀} hw₀ => ?_⟩
  have h_ball : w₀ ∈ Metric.ball z (ρ / 2) := hw₀.trans_le (min_le_left _ _)
  have h_lt : dist w₀ z < ε / (C + 1) := hw₀.trans_le (min_le_right _ _)
  calc dist (∫ s : ℝ in a..b, f (γ s) / (γ s - w₀)) (∫ s : ℝ in a..b, f (γ s) / (γ s - z))
      ≤ C * dist w₀ z := h_lip w₀ h_ball
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h_lt.le hC_nonneg
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

set_option maxHeartbeats 800000 in
private lemma grid_cauchy_eq {K U : Set ℂ} (hU : IsOpen U)
    (hKU : K ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (δ : ℝ) (hδ_pos : 0 < δ) (G : Finset (ℤ × ℤ))
    (hG_mem : ∀ q, (gridSq δ q ∩ K).Nonempty → q ∈ G)
    (hG_disj_of_notMem : ∀ q, q ∉ G → gridSq δ q ∩ K = ∅)
    (hG_sub_U : ∀ q ∈ G, gridSq δ q ⊆ U) :
    ∀ z ∈ K, 2 * Real.pi * I * f z = gridRhs f δ G z := by
  intro z hz
  let i₀ : ℤ := ⌊z.re / δ⌋
  let j₀ : ℤ := ⌊z.im / δ⌋
  have hi₀_re : (i₀ : ℝ) * δ ≤ z.re ∧ z.re < ((i₀ + 1 : ℤ) : ℝ) * δ := by
    have h1 : (i₀ : ℝ) ≤ z.re / δ := Int.floor_le _
    have h2 : z.re / δ < (i₀ : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨(le_div_iff₀ hδ_pos).mp h1, by push_cast; exact (div_lt_iff₀ hδ_pos).mp h2⟩
  have hj₀_im : (j₀ : ℝ) * δ ≤ z.im ∧ z.im < ((j₀ + 1 : ℤ) : ℝ) * δ := by
    have h1 : (j₀ : ℝ) ≤ z.im / δ := Int.floor_le _
    have h2 : z.im / δ < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨(le_div_iff₀ hδ_pos).mp h1, by push_cast; exact (div_lt_iff₀ hδ_pos).mp h2⟩
  have hq₀_sq : z ∈ gridSq δ (i₀, j₀) := ⟨⟨hi₀_re.1, hi₀_re.2.le⟩, ⟨hj₀_im.1, hj₀_im.2.le⟩⟩
  have hq₀_G : (i₀, j₀) ∈ G := hG_mem (i₀, j₀) ⟨z, hq₀_sq, hz⟩
  let η : ℝ := min (((i₀ + 1 : ℤ) : ℝ) * δ - z.re) (((j₀ + 1 : ℤ) : ℝ) * δ - z.im)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hi₀_re.2) (sub_pos.mpr hj₀_im.2)
  let z' : ℕ → ℂ := fun n => z + ((η / ((n : ℝ) + 2) : ℝ) : ℂ) * (1 + I)
  have hz'_tend : Tendsto z' atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ => ((η / ((n : ℝ) + 2) : ℝ) : ℂ) * (1 + I)) atTop (𝓝 0) := by
      have h_real : Tendsto (fun n : ℕ => η / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h_real).mul_const (1 + I)
    simpa [z'] using tendsto_const_nhds.add h0
  have hz'_eq : ∀ n : ℕ, 2 * Real.pi * I * f (z' n) = gridRhs f δ G (z' n) := by
    intro n
    have ht_pos : 0 < η / ((n : ℝ) + 2) := by positivity
    have ht_lt : η / ((n : ℝ) + 2) < η := div_lt_self hη_pos (by linarith)
    have hz'_re : (i₀ : ℝ) * δ < (z' n).re ∧ (z' n).re < ((i₀ + 1 : ℤ) : ℝ) * δ := by
      have h_eq : (z' n).re = z.re + η / ((n : ℝ) + 2) := by
        simp only [z', Complex.add_re, Complex.mul_re, Complex.one_re,
          Complex.I_re, Complex.add_im, Complex.one_im, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, add_zero, zero_add, mul_one, sub_zero]
      rw [h_eq]
      exact ⟨by linarith, by linarith [min_le_left (((i₀ + 1 : ℤ) : ℝ) * δ - z.re) (((j₀ + 1 : ℤ) : ℝ) * δ - z.im)]⟩
    have hz'_im : (j₀ : ℝ) * δ < (z' n).im ∧ (z' n).im < ((j₀ + 1 : ℤ) : ℝ) * δ := by
      have h_eq : (z' n).im = z.im + η / ((n : ℝ) + 2) := by
        simp only [z', Complex.add_im, Complex.mul_im, Complex.add_re, Complex.one_re,
          Complex.I_re, Complex.one_im, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, add_zero, zero_add, mul_one]
      rw [h_eq]
      exact ⟨by linarith, by linarith [min_le_right (((i₀ + 1 : ℤ) : ℝ) * δ - z.re) (((j₀ + 1 : ℤ) : ℝ) * δ - z.im)]⟩
    have h_in_sq₀ : rectIntegral (fun w => f w / (w - z' n))
        ((i₀ : ℝ) * δ) (((i₀ + 1 : ℤ) : ℝ) * δ)
        ((j₀ : ℝ) * δ) (((j₀ + 1 : ℤ) : ℝ) * δ) = 2 * Real.pi * I * f (z' n) :=
      cauchy_rect_interior hU hf
        (by push_cast; linarith) (by push_cast; linarith)
        (hG_sub_U (i₀, j₀) hq₀_G) hz'_re hz'_im
    have h_out_sq : ∀ q ∈ G, q ≠ (i₀, j₀) →
        rectIntegral (fun w => f w / (w - z' n))
          ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ)
          ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) = 0 := by
      intro q hq hq_ne
      refine cauchy_rect_exterior hf (by push_cast; linarith) (by push_cast; linarith)
        (hG_sub_U q hq) ?_
      intro h_mem
      apply hq_ne
      have hq1 : q.1 = i₀ := by
        have h1 : (q.1 : ℝ) * δ ≤ (z' n).re ∧ (z' n).re ≤ ((q.1 + 1 : ℤ) : ℝ) * δ := h_mem.1
        have h_lt1 : (q.1 : ℝ) < (i₀ + 1 : ℤ) := by
          by_contra hge; push Not at hge
          have : (((i₀ + 1 : ℤ) : ℝ) * δ) ≤ (q.1 : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hδ_pos.le
          linarith
        have h_lt2 : (i₀ : ℝ) < (q.1 + 1 : ℤ) := by
          by_contra hge; push Not at hge
          have : ((q.1 + 1 : ℤ) : ℝ) * δ ≤ (i₀ : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hδ_pos.le
          linarith
        have h_lt1' : q.1 < i₀ + 1 := by exact_mod_cast h_lt1
        have h_lt2' : i₀ < q.1 + 1 := by exact_mod_cast h_lt2
        omega
      have hq2 : q.2 = j₀ := by
        have h2 : (q.2 : ℝ) * δ ≤ (z' n).im ∧ (z' n).im ≤ ((q.2 + 1 : ℤ) : ℝ) * δ := h_mem.2
        have h_lt1 : (q.2 : ℝ) < (j₀ + 1 : ℤ) := by
          by_contra hge; push Not at hge
          have : (((j₀ + 1 : ℤ) : ℝ) * δ) ≤ (q.2 : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hδ_pos.le
          linarith
        have h_lt2 : (j₀ : ℝ) < (q.2 + 1 : ℤ) := by
          by_contra hge; push Not at hge
          have : ((q.2 + 1 : ℤ) : ℝ) * δ ≤ (j₀ : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hδ_pos.le
          linarith
        have h_lt1' : q.2 < j₀ + 1 := by exact_mod_cast h_lt1
        have h_lt2' : j₀ < q.2 + 1 := by exact_mod_cast h_lt2
        omega
      exact Prod.ext hq1 hq2
    rw [← grid_rect_sum f δ G (z' n), ← Finset.add_sum_erase G _ hq₀_G, h_in_sq₀]
    have h_rest : ∑ q ∈ G.erase (i₀, j₀), rectIntegral (fun w => f w / (w - z' n))
        ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ)
        ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) = 0 :=
      Finset.sum_eq_zero fun q hq =>
        h_out_sq q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    rw [h_rest, add_zero]
  have h_lhs_tend : Tendsto (fun n => 2 * Real.pi * I * f (z' n)) atTop
      (𝓝 (2 * Real.pi * I * f z)) := by
    have hf_cont : ContinuousAt f z := (hf.differentiableAt (hU.mem_nhds (hKU hz))).continuousAt
    exact tendsto_const_nhds.mul (hf_cont.tendsto.comp hz'_tend)
  have h_edge_cont : ∀ (a b : ℝ) (hab : a ≤ b) (γ : ℝ → ℂ),
      ContinuousOn γ (Set.Icc a b) → γ '' Set.Icc a b ⊆ U \ K →
      ContinuousAt (fun w₀ => ∫ s : ℝ in a..b, f (γ s) / (γ s - w₀)) z :=
    fun _ _ hab γ hγ_cont hγ_sub => edge_integral_continuousAt hf hz hab γ hγ_cont hγ_sub
  have h_step_le : ∀ k : ℤ, (k : ℝ) * δ ≤ ((k + 1 : ℤ) : ℝ) * δ := fun k => by
    push_cast; nlinarith
  have h_pred_le : ∀ k : ℤ, ((k - 1 : ℤ) : ℝ) * δ ≤ (k : ℝ) * δ := fun k => by
    push_cast; nlinarith
  have h_rhs_tend : Tendsto (fun n => gridRhs f δ G (z' n)) atTop (𝓝 (gridRhs f δ G z)) := by
    have h_bot : ∀ q ∈ G.filter (fun q => (q.1, q.2 - 1) ∉ G),
        ContinuousAt (fun w₀ => gridHorizEdge f δ q w₀) z := by
      intro q hq
      rw [Finset.mem_filter] at hq
      refine h_edge_cont ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ) (h_step_le q.1)
        (fun s => (s : ℂ) + ((q.2 : ℝ) * δ) * I)
        (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : (s : ℂ) + ((q.2 : ℝ) * δ) * I ∈ gridSq δ q :=
        ⟨by simpa using hs, ⟨by simp, by simpa using h_step_le q.2⟩⟩
      have hw_in_nbr : (s : ℂ) + ((q.2 : ℝ) * δ) * I ∈ gridSq δ (q.1, q.2 - 1) :=
        ⟨by simpa using hs, ⟨by simpa using h_pred_le q.2, by push_cast; simp⟩⟩
      refine ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩
    have h_top : ∀ q ∈ G.filter (fun q => (q.1, q.2 + 1) ∉ G),
        ContinuousAt (fun w₀ => gridHorizEdge f δ (q.1, q.2 + 1) w₀) z := by
      intro q hq
      rw [Finset.mem_filter] at hq
      refine h_edge_cont ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ) (h_step_le q.1)
        (fun s => (s : ℂ) + (((q.2 + 1 : ℤ) : ℝ) * δ) * I)
        (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : (s : ℂ) + (((q.2 + 1 : ℤ) : ℝ) * δ) * I ∈ gridSq δ q :=
        ⟨by simpa using hs, ⟨by simpa using h_step_le q.2, by push_cast; simp⟩⟩
      have hw_in_nbr : (s : ℂ) + (((q.2 + 1 : ℤ) : ℝ) * δ) * I ∈ gridSq δ (q.1, q.2 + 1) :=
        ⟨by simpa using hs, ⟨by simp, by simpa using h_step_le (q.2 + 1)⟩⟩
      refine ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩
    have h_right : ∀ q ∈ G.filter (fun q => (q.1 + 1, q.2) ∉ G),
        ContinuousAt (fun w₀ => gridVertEdge f δ (q.1 + 1, q.2) w₀) z := by
      intro q hq
      rw [Finset.mem_filter] at hq
      refine continuousAt_const.mul ?_
      refine h_edge_cont ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) (h_step_le q.2)
        (fun s => (((q.1 + 1 : ℤ) : ℝ) * δ) + (s : ℂ) * I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : (((q.1 + 1 : ℤ) : ℝ) * δ) + (s : ℂ) * I ∈ gridSq δ q :=
        ⟨⟨by simpa using h_step_le q.1, by push_cast; simp⟩, by simpa using hs⟩
      have hw_in_nbr : (((q.1 + 1 : ℤ) : ℝ) * δ) + (s : ℂ) * I ∈ gridSq δ (q.1 + 1, q.2) :=
        ⟨⟨by simp, by simpa using h_step_le (q.1 + 1)⟩, by simpa using hs⟩
      refine ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩
    have h_left : ∀ q ∈ G.filter (fun q => (q.1 - 1, q.2) ∉ G),
        ContinuousAt (fun w₀ => gridVertEdge f δ q w₀) z := by
      intro q hq
      rw [Finset.mem_filter] at hq
      refine continuousAt_const.mul ?_
      refine h_edge_cont ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) (h_step_le q.2)
        (fun s => ((q.1 : ℝ) * δ) + (s : ℂ) * I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : ((q.1 : ℝ) * δ) + (s : ℂ) * I ∈ gridSq δ q :=
        ⟨⟨by simp, by simpa using h_step_le q.1⟩, by simpa using hs⟩
      have hw_in_nbr : ((q.1 : ℝ) * δ) + (s : ℂ) * I ∈ gridSq δ (q.1 - 1, q.2) :=
        ⟨⟨by simpa using h_pred_le q.1, by push_cast; simp⟩, by simpa using hs⟩
      refine ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩
    have h1 := tendsto_finset_sum_nat (G.filter (fun q => (q.1, q.2 - 1) ∉ G))
      (fun q n => gridHorizEdge f δ q (z' n)) (fun q => gridHorizEdge f δ q z)
      fun q hq => (h_bot q hq).tendsto.comp hz'_tend
    have h2 := tendsto_finset_sum_nat (G.filter (fun q => (q.1, q.2 + 1) ∉ G))
      (fun q n => gridHorizEdge f δ (q.1, q.2 + 1) (z' n)) (fun q => gridHorizEdge f δ (q.1, q.2 + 1) z)
      fun q hq => (h_top q hq).tendsto.comp hz'_tend
    have h3 := tendsto_finset_sum_nat (G.filter (fun q => (q.1 + 1, q.2) ∉ G))
      (fun q n => gridVertEdge f δ (q.1 + 1, q.2) (z' n)) (fun q => gridVertEdge f δ (q.1 + 1, q.2) z)
      fun q hq => (h_right q hq).tendsto.comp hz'_tend
    have h4 := tendsto_finset_sum_nat (G.filter (fun q => (q.1 - 1, q.2) ∉ G))
      (fun q n => gridVertEdge f δ q (z' n)) (fun q => gridVertEdge f δ q z)
      fun q hq => (h_left q hq).tendsto.comp hz'_tend
    unfold gridRhs
    exact (h1.sub h2).add (h3.sub h4) |> fun h => by
      simpa only [Pi.add_apply, Pi.sub_apply] using h
  exact tendsto_nhds_unique (h_lhs_tend.congr fun n => hz'_eq n) h_rhs_tend

private lemma grid_approx_rhs {K U : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (δ : ℝ) (hδ_pos : 0 < δ) (G : Finset (ℤ × ℤ))
    (hG_disj_of_notMem : ∀ q, q ∉ G → gridSq δ q ∩ K = ∅)
    (hG_sub_U : ∀ q ∈ G, gridSq δ q ⊆ U) :
    ApproxBy K (U \ K) (gridRhs f δ G) := by
  have h_step_le : ∀ k : ℤ, (k : ℝ) * δ ≤ ((k + 1 : ℤ) : ℝ) * δ := fun k => by
    push_cast; nlinarith
  have h_pred_le : ∀ k : ℤ, ((k - 1 : ℤ) : ℝ) * δ ≤ (k : ℝ) * δ := fun k => by
    push_cast; nlinarith
  have h_bot : ∀ q ∈ G.filter (fun q => (q.1, q.2 - 1) ∉ G),
      ApproxBy K (U \ K) (gridHorizEdge f δ q) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    let γ : ℝ → ℂ := fun s => (s : ℂ) + ((q.2 : ℝ) * δ) * I
    have hγ_sub : γ '' Set.Icc ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ) ⊆ U \ K := by
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : γ s ∈ gridSq δ q := ⟨by simpa [γ] using hs, ⟨by simp [γ], by simpa [γ] using h_step_le q.2⟩⟩
      have hw_in_nbr : γ s ∈ gridSq δ (q.1, q.2 - 1) :=
        ⟨by simpa [γ] using hs, ⟨by simpa [γ] using h_pred_le q.2, by push_cast; simp [γ]⟩⟩
      exact ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem =>
        Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩⟩
    refine approxBy_mono hγ_sub (approxBy_intervalIntegral hK (h_step_le q.1)
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun _ hw => (hγ_sub hw).2) ?_)
    exact hf.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1
  have h_top : ∀ q ∈ G.filter (fun q => (q.1, q.2 + 1) ∉ G),
      ApproxBy K (U \ K) (gridHorizEdge f δ (q.1, q.2 + 1)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    let γ : ℝ → ℂ := fun s => (s : ℂ) + (((q.2 + 1 : ℤ) : ℝ) * δ) * I
    have hγ_sub : γ '' Set.Icc ((q.1 : ℝ) * δ) (((q.1 + 1 : ℤ) : ℝ) * δ) ⊆ U \ K := by
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : γ s ∈ gridSq δ q :=
        ⟨by simpa [γ] using hs, ⟨by simpa [γ] using h_step_le q.2, by push_cast; simp [γ]⟩⟩
      have hw_in_nbr : γ s ∈ gridSq δ (q.1, q.2 + 1) :=
        ⟨by simpa [γ] using hs, ⟨by simp [γ], by simpa [γ] using h_step_le (q.2 + 1)⟩⟩
      exact ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem =>
        Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩⟩
    refine approxBy_mono hγ_sub (approxBy_intervalIntegral hK (h_step_le q.1)
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun _ hw => (hγ_sub hw).2) ?_)
    exact hf.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1
  have h_right : ∀ q ∈ G.filter (fun q => (q.1 + 1, q.2) ∉ G),
      ApproxBy K (U \ K) (gridVertEdge f δ (q.1 + 1, q.2)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    let γ : ℝ → ℂ := fun s => (((q.1 + 1 : ℤ) : ℝ) * δ) + (s : ℂ) * I
    have hγ_sub : γ '' Set.Icc ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) ⊆ U \ K := by
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : γ s ∈ gridSq δ q :=
        ⟨⟨by simpa [γ] using h_step_le q.1, by push_cast; simp [γ]⟩, by simpa [γ] using hs⟩
      have hw_in_nbr : γ s ∈ gridSq δ (q.1 + 1, q.2) :=
        ⟨⟨by simp [γ], by simpa [γ] using h_step_le (q.1 + 1)⟩, by simpa [γ] using hs⟩
      exact ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem =>
        Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩⟩
    refine approxBy_smul I (approxBy_mono hγ_sub (approxBy_intervalIntegral hK
      (h_step_le q.2)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hw => (hγ_sub hw).2) ?_))
    exact hf.continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1
  have h_left : ∀ q ∈ G.filter (fun q => (q.1 - 1, q.2) ∉ G),
      ApproxBy K (U \ K) (gridVertEdge f δ q) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    let γ : ℝ → ℂ := fun s => ((q.1 : ℝ) * δ) + (s : ℂ) * I
    have hγ_sub : γ '' Set.Icc ((q.2 : ℝ) * δ) (((q.2 + 1 : ℤ) : ℝ) * δ) ⊆ U \ K := by
      rintro _ ⟨s, hs, rfl⟩
      have hw_in_q : γ s ∈ gridSq δ q :=
        ⟨⟨by simp [γ], by simpa [γ] using h_step_le q.1⟩, by simpa [γ] using hs⟩
      have hw_in_nbr : γ s ∈ gridSq δ (q.1 - 1, q.2) :=
        ⟨⟨by simpa [γ] using h_pred_le q.1, by push_cast; simp [γ]⟩, by simpa [γ] using hs⟩
      exact ⟨hG_sub_U q hq.1 hw_in_q, fun hK_mem =>
        Set.eq_empty_iff_forall_notMem.mp (hG_disj_of_notMem _ hq.2) _ ⟨hw_in_nbr, hK_mem⟩⟩
    refine approxBy_smul I (approxBy_mono hγ_sub (approxBy_intervalIntegral hK
      (h_step_le q.2)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun _ hw => (hγ_sub hw).2) ?_))
    exact hf.continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun s hs => (hγ_sub ⟨s, hs, rfl⟩).1
  have h_sub_approx : ∀ {g₁ g₂ : ℂ → ℂ},
      ApproxBy K (U \ K) g₁ → ApproxBy K (U \ K) g₂ → ApproxBy K (U \ K) (fun z => g₁ z - g₂ z) := by
    intro g₁ g₂ h1 h2
    simpa [sub_eq_add_neg] using approxBy_add h1 (by simpa using approxBy_smul (-1) h2)
  exact approxBy_add
    (h_sub_approx (approxBy_finset_sum _ _ h_bot) (approxBy_finset_sum _ _ h_top))
    (h_sub_approx (approxBy_finset_sum _ _ h_right) (approxBy_finset_sum _ _ h_left))

/-- Every function holomorphic on an open neighborhood `U` of a compact set `K ⊆ ℂ`
is uniformly approximable on `K` by rational functions with poles in `U \ K`. -/
theorem grid_cauchy_approx {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ApproxBy K (U \ K) f := by
  classical
  by_cases hK_empty : K = ∅
  · subst hK_empty
    exact fun _ hε => ⟨fun _ => 0, by simpa using isRationalWithPolesIn_poly _ 0,
      fun _ h => False.elim h⟩
  have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
  have h_lebesgue : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, Metric.ball z r ⊆ U := by
    have h_cover : ∀ z : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ (z ∈ K → Metric.ball z (2 * ρ) ⊆ U) := by
      intro z
      by_cases hz : z ∈ K
      · obtain ⟨ρ, hρ, h_ball⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
        exact ⟨ρ / 2, half_pos hρ, fun _ => by simpa [two_mul] using h_ball⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hz h)⟩
    choose ρ hρ_pos hρ_sub using h_cover
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (fun z _ => Metric.isOpen_ball) (fun z hz =>
        Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (hρ_pos z)⟩)
    let s' : Finset ℂ := hs_fin.toFinset
    have hs_ne : s'.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hK_ne
      have := hs_cov hz₀
      simp only [Set.mem_iUnion, exists_prop] at this
      obtain ⟨w, hw, _⟩ := this
      exact ⟨w, hs_fin.mem_toFinset.mpr hw⟩
    let r : ℝ := s'.inf' hs_ne (fun w => ρ w)
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun w _ => hρ_pos w
    refine ⟨r, hr_pos, fun z hz y hy => ?_⟩
    have hz_cov := hs_cov hz
    simp only [Set.mem_iUnion, exists_prop] at hz_cov
    obtain ⟨w, hw_s, hw_ball⟩ := hz_cov
    have hr_le : r ≤ ρ w := Finset.inf'_le (fun w => ρ w) (hs_fin.mem_toFinset.mpr hw_s)
    apply hρ_sub w (hs_sub hw_s)
    rw [Metric.mem_ball] at hw_ball hy ⊢
    linarith [dist_triangle y z w]
  obtain ⟨r, hr_pos, hr_sub⟩ := h_lebesgue
  let δ : ℝ := r / 4
  have hδ_pos : 0 < δ := by positivity
  let sq : ℤ × ℤ → Set ℂ := gridSq δ
  have hsq_sub_U : ∀ q, (sq q ∩ K).Nonempty → sq q ⊆ U := by
    rintro q ⟨z₀, hz₀_sq, hz₀_K⟩ w hw_sq
    apply hr_sub z₀ hz₀_K
    rw [Metric.mem_ball, Complex.dist_eq]
    have hre : |w.re - z₀.re| ≤ δ := by
      have h1 : (q.1 : ℝ) * δ ≤ w.re ∧ w.re ≤ ((q.1 + 1 : ℤ) : ℝ) * δ := hw_sq.1
      have h2 : (q.1 : ℝ) * δ ≤ z₀.re ∧ z₀.re ≤ ((q.1 + 1 : ℤ) : ℝ) * δ := hz₀_sq.1
      have h_len : ((q.1 + 1 : ℤ) : ℝ) * δ - (q.1 : ℝ) * δ = δ := by push_cast; ring
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have him : |w.im - z₀.im| ≤ δ := by
      have h1 : (q.2 : ℝ) * δ ≤ w.im ∧ w.im ≤ ((q.2 + 1 : ℤ) : ℝ) * δ := hw_sq.2
      have h2 : (q.2 : ℝ) * δ ≤ z₀.im ∧ z₀.im ≤ ((q.2 + 1 : ℤ) : ℝ) * δ := hz₀_sq.2
      have h_len : ((q.2 + 1 : ℤ) : ℝ) * δ - (q.2 : ℝ) * δ = δ := by push_cast; ring
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h_norm_sq : ‖w - z₀‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_abs (w.re - z₀.re), sq_abs (w.im - z₀.im),
        mul_self_le_mul_self (abs_nonneg _) hre, mul_self_le_mul_self (abs_nonneg _) him]
    have h_norm_le : ‖w - z₀‖ ≤ 2 * δ := by
      nlinarith [norm_nonneg (w - z₀)]
    dsimp [δ] at h_norm_le
    linarith
  obtain ⟨R, hR_pos, hR_le⟩ := hK.isBounded.exists_pos_norm_le
  let N₀ : ℤ := ⌈R / δ⌉ + 2
  let I₀ : Finset ℤ := Finset.Icc (-N₀) N₀
  let G : Finset (ℤ × ℤ) := (I₀ ×ˢ I₀).filter (fun q => (sq q ∩ K).Nonempty)
  have hG_mem : ∀ q, (sq q ∩ K).Nonempty → q ∈ G := by
    rintro ⟨i, j⟩ ⟨z₀, hz₀_sq, hz₀_K⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ⟨z₀, hz₀_sq, hz₀_K⟩⟩
    · have h_re_le : |z₀.re| ≤ R := (Complex.abs_re_le_norm z₀).trans (hR_le z₀ hz₀_K)
      have h_i1 : (i : ℝ) * δ ≤ R := hz₀_sq.1.1.trans (le_abs_self z₀.re |>.trans h_re_le)
      have h_i2 : -R ≤ ((i + 1 : ℤ) : ℝ) * δ :=
        (neg_le_of_abs_le h_re_le).trans hz₀_sq.1.2
      have h_ceil : R / δ ≤ (⌈R / δ⌉ : ℝ) := Int.le_ceil _
      have hi_le : (i : ℝ) ≤ (N₀ : ℝ) := by
        have : (i : ℝ) ≤ R / δ := (le_div_iff₀ hδ_pos).mpr h_i1
        push_cast [N₀]; linarith
      have hi_ge : (-N₀ : ℝ) ≤ (i : ℝ) := by
        have : -(R / δ) ≤ (i : ℝ) + 1 := by
          rw [← neg_div, div_le_iff₀ hδ_pos]
          push_cast at h_i2; linarith
        push_cast [N₀]; linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hi_ge, by exact_mod_cast hi_le⟩
    · have h_im_le : |z₀.im| ≤ R := (Complex.abs_im_le_norm z₀).trans (hR_le z₀ hz₀_K)
      have h_j1 : (j : ℝ) * δ ≤ R := hz₀_sq.2.1.trans (le_abs_self z₀.im |>.trans h_im_le)
      have h_j2 : -R ≤ ((j + 1 : ℤ) : ℝ) * δ :=
        (neg_le_of_abs_le h_im_le).trans hz₀_sq.2.2
      have h_ceil : R / δ ≤ (⌈R / δ⌉ : ℝ) := Int.le_ceil _
      have hj_le : (j : ℝ) ≤ (N₀ : ℝ) := by
        have : (j : ℝ) ≤ R / δ := (le_div_iff₀ hδ_pos).mpr h_j1
        push_cast [N₀]; linarith
      have hj_ge : (-N₀ : ℝ) ≤ (j : ℝ) := by
        have : -(R / δ) ≤ (j : ℝ) + 1 := by
          rw [← neg_div, div_le_iff₀ hδ_pos]
          push_cast at h_j2; linarith
        push_cast [N₀]; linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hj_ge, by exact_mod_cast hj_le⟩
  have hG_disj_of_notMem : ∀ q, q ∉ G → sq q ∩ K = ∅ := by
    intro q hq
    by_contra h_ne
    exact hq (hG_mem q (Set.ne_empty_iff_nonempty.mp h_ne))
  have hG_sub_U : ∀ q ∈ G, sq q ⊆ U := fun q hq => hsq_sub_U q (Finset.mem_filter.mp hq).2
  have h_cauchy_eq := grid_cauchy_eq hU hKU hf δ hδ_pos G hG_mem hG_disj_of_notMem hG_sub_U
  have h_approx_rhs := grid_approx_rhs hK hf δ hδ_pos G hG_disj_of_notMem hG_sub_U
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  intro ε hε
  obtain ⟨r_rat, hr_rat, hr_approx⟩ :=
    (approxBy_smul (2 * Real.pi * I)⁻¹ h_approx_rhs) ε hε
  refine ⟨r_rat, hr_rat, fun z hz => ?_⟩
  have h_eq_fz : f z = (2 * Real.pi * I)⁻¹ * gridRhs f δ G z := by
    rw [← h_cauchy_eq z hz, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
  rw [h_eq_fz]
  exact hr_approx z hz

/-- **Runge's approximation theorem**: if `K ⊆ ℂ` is compact, `U` is an open neighborhood of `K`,
`f` is holomorphic on `U`, and `E ⊆ ℂ \ K` meets every bounded connected component of `ℂ \ K`,
then `f` can be uniformly approximated on `K` by rational functions with poles only in `E`. -/
theorem runge_theorem {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {E : Set ℂ} (hE_sub : E ⊆ Kᶜ)
    (hE_meet : ∀ a ∈ Kᶜ, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      (E ∩ connectedComponentIn Kᶜ a).Nonempty) :
    ApproxBy K E f := by
  let _ := hE_sub
  refine approxBy_trans (grid_cauchy_approx hK hU hKU hf) fun a ha m hm => ?_
  have ha_compl : a ∈ Kᶜ := ha.2
  rcases hE_meet a ha_compl with h_unbdd | ⟨b, hbE, hb_cc⟩
  · obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
    have h_not_le : ¬ ∀ x ∈ connectedComponentIn Kᶜ a, ‖x‖ ≤ R := by
      intro h_le
      exact h_unbdd (isBounded_iff_forall_norm_le.mpr ⟨R, h_le⟩)
    push Not at h_not_le
    obtain ⟨b, hb_cc, hb_gt⟩ := h_not_le
    have h_poly : ApproxBy K ∅ (fun z => (z - b) ^ (-(m : ℤ))) :=
      pole_push_to_poly hK (fun z hz => (hR z hz).trans_lt hb_gt) hm
    have h_push : ApproxBy K {b} (fun z => (z - a) ^ (-(m : ℤ))) :=
      pole_push_connectedComponent hK ha_compl hb_cc hm
    refine approxBy_mono (Set.empty_subset E) (approxBy_trans h_push fun p hp m' hm' => ?_)
    rcases hp with rfl
    exact pole_push_to_poly hK (fun z hz => (hR z hz).trans_lt hb_gt) hm'
  · exact approxBy_mono (Set.singleton_subset_iff.mpr hbE)
      (pole_push_connectedComponent hK ha_compl hb_cc hm)

/-- **Runge's polynomial approximation theorem**: if `K ⊆ ℂ` is compact with `ℂ \ K` connected,
and `f` is holomorphic on an open neighborhood `U` of `K`, then `f` can be uniformly approximated
on `K` by polynomials. -/
theorem runge_polynomial {K U : Set ℂ} (hK : IsCompact K) (hK_conn : IsPreconnected Kᶜ)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖f z - p.eval z‖ < ε := by
  have h_approx : ApproxBy K ∅ f := by
    refine runge_theorem hK hU hKU hf (Set.empty_subset _) fun a ha => Or.inl ?_
    have h_cc_eq : connectedComponentIn Kᶜ a = Kᶜ :=
      hK_conn.connectedComponentIn ha
    rw [h_cc_eq]
    intro h_bdd
    obtain ⟨R, hR_pos, hR⟩ := h_bdd.exists_pos_norm_le
    obtain ⟨R', _, hR'⟩ := hK.isBounded.exists_pos_norm_le
    let w : ℂ := ((max R R' + 1 : ℝ) : ℂ)
    have hw_not_K : w ∈ Kᶜ := by
      intro hwK
      have h1 := hR' w hwK
      have h2 : ‖w‖ = max R R' + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [le_max_right R R', hR_pos])]
      linarith [le_max_right R R']
    have h1 := hR w hw_not_K
    have h2 : ‖w‖ = max R R' + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [le_max_right R R', hR_pos])]
    linarith [le_max_left R R']
  intro ε hε
  obtain ⟨r, ⟨p, terms, hterms, hr⟩, h_err⟩ := h_approx ε hε
  have h_nil : terms = [] := by
    cases terms with
    | nil => rfl
    | cons t ts => exact False.elim (hterms t (by simp)).1
  subst h_nil
  refine ⟨p, fun z hz => ?_⟩
  simpa [hr z] using h_err z hz

end RungeTheorem
