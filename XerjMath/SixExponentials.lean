/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Six Exponentials Theorem

This file formalizes the six exponentials theorem: if `x : Fin 2 → ℂ` are linearly independent
over `ℚ` and `y : Fin 3 → ℂ` are linearly independent over `ℚ`, then at least one of the six
numbers `Complex.exp (x i * y j)` (`i : Fin 2`, `j : Fin 3`) is transcendental over `ℚ`.

## Main results

* `SixExponentials.six_exponentials`: the six exponentials theorem for `x : Fin 2 → ℂ` and
  `y : Fin 3 → ℂ`.
* `SixExponentials.six_exponentials'`: explicit 5-variable form for `x₁, x₂, y₁, y₂, y₃ : ℂ`.
-/

namespace SixExponentials

@[expose] public section

open Complex Finset Metric

section AnalyticAux

/-- Complex exponentials with distinct frequencies are linearly independent over `ℂ`. -/
private lemma linearIndependent_cexp (S : Finset ℂ) (c : ℂ → ℂ)
    (h : ∀ z : ℂ, ∑ l ∈ S, c l * Complex.exp (l * z) = 0) :
    ∀ l ∈ S, c l = 0 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S c with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
    · intro l hl; simp at hl
    · have hS' : (S.erase l₀).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hl₀
      have h_zero : ∀ z : ℂ, c l₀ + ∑ l ∈ S.erase l₀, c l * Complex.exp ((l - l₀) * z) = 0 := by
        intro z
        have hz := congrArg (· * Complex.exp (-l₀ * z)) (h z)
        simp only [zero_mul, Finset.sum_mul] at hz
        rw [← Finset.add_sum_erase S _ hl₀] at hz
        have h_term : ∀ l ∈ S, c l * Complex.exp (l * z) * Complex.exp (-l₀ * z) =
            c l * Complex.exp ((l - l₀) * z) := by
          intro l _
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; ring
        rw [Finset.sum_congr rfl (fun l hl => h_term l (Finset.erase_subset l₀ S hl))] at hz
        rw [h_term l₀ hl₀, sub_self, zero_mul, Complex.exp_zero, mul_one] at hz
        exact hz
      have h_deriv : ∀ z : ℂ,
          ∑ l ∈ S.erase l₀, (c l * (l - l₀)) * Complex.exp ((l - l₀) * z) = 0 := by
        intro z
        have hd : HasDerivAt
            (fun w => c l₀ + ∑ l ∈ S.erase l₀, c l * Complex.exp ((l - l₀) * w))
            (0 + ∑ l ∈ S.erase l₀, c l * ((l - l₀) * Complex.exp ((l - l₀) * z))) z := by
          refine (hasDerivAt_const z (c l₀)).add (HasDerivAt.fun_sum fun l _ => ?_)
          have h1 : HasDerivAt (fun w => (l - l₀) * w) (l - l₀) z := by
            simpa using (hasDerivAt_id z).const_mul (l - l₀)
          have h2 : HasDerivAt (fun w => Complex.exp ((l - l₀) * w))
              ((l - l₀) * Complex.exp ((l - l₀) * z)) z := by
            simpa [mul_comm] using h1.cexp
          exact ((hasDerivAt_const z (c l)).mul h2).congr_deriv (by ring)
        have h_const : (fun w => c l₀ + ∑ l ∈ S.erase l₀, c l * Complex.exp ((l - l₀) * w)) =
            fun _ => 0 := funext h_zero
        rw [h_const] at hd
        have hd0 := (hasDerivAt_const z (0 : ℂ)).unique hd
        rw [zero_add] at hd0
        refine (Finset.sum_congr rfl fun l _ => by ring).trans hd0.symm
      have h_ih_eq : ∀ z : ℂ,
          ∑ l ∈ S.erase l₀, (c l * (l - l₀)) * Complex.exp (l * z) = 0 := by
        intro z
        have hz := congrArg (· * Complex.exp (l₀ * z)) (h_deriv z)
        simp only [zero_mul, Finset.sum_mul] at hz
        refine (Finset.sum_congr rfl fun l _ => ?_).symm.trans hz
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; ring
      have hc_erase : ∀ l ∈ S.erase l₀, c l = 0 := by
        intro l hl
        have hcl := ih _ hS' (S.erase l₀) (fun k => c k * (k - l₀)) h_ih_eq rfl l hl
        have hne : l - l₀ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hl)
        exact (mul_eq_zero.mp hcl).resolve_right hne
      intro l hl
      rcases eq_or_ne l l₀ with rfl | hne
      · have h0 := h_zero 0
        rw [Finset.sum_eq_zero (fun k hk => by rw [hc_erase k hk, zero_mul]), add_zero] at h0
        exact h0
      · exact hc_erase l (Finset.mem_erase.mpr ⟨hne, hl⟩)

/-- Dividing an entire function by linear factors at a finite set of zeros yields an entire
function. -/
private lemma exists_entire_mul_prod_eq (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (W : Finset ℂ) (hW : ∀ w ∈ W, F w = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = G z * ∏ w ∈ W, (z - w) := by
  classical
  induction W using Finset.induction with
  | empty =>
    exact ⟨F, hF, fun z => by simp⟩
  | @insert w₀ W' hw₀ ih =>
    obtain ⟨G', hG'_diff, hG'_eq⟩ := ih (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    have hG'w₀ : G' w₀ = 0 := by
      have h0 := hG'_eq w₀
      rw [hW w₀ (Finset.mem_insert_self w₀ W')] at h0
      have hprod : (∏ w ∈ W', (w₀ - w)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => hw₀ (h ▸ hw)
      exact (mul_eq_zero.mp h0.symm).resolve_right hprod
    refine ⟨dslope G' w₀, ?_, fun z => ?_⟩
    · rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem,
        differentiableOn_univ]
      exact hG'_diff
    · rw [Finset.prod_insert hw₀, hG'_eq z]
      have h_sub : (z - w₀) * dslope G' w₀ z = G' z := by
        simpa [hG'w₀, smul_eq_mul] using (sub_smul_dslope G' w₀ z)
      calc G' z * ∏ w ∈ W', (z - w)
          = ((z - w₀) * dslope G' w₀ z) * ∏ w ∈ W', (z - w) := by rw [h_sub]
        _ = dslope G' w₀ z * ((z - w₀) * ∏ w ∈ W', (z - w)) := by ring

/-- Schwarz-type bound: if an entire function `F` vanishes on `W` where every `w ∈ W` has
`‖w - ξ‖ ≤ 2 * r`, then `‖F ξ‖ ≤ (1 / 2) ^ W.card * sup_{z ∈ sphere ξ (6 * r)} ‖F z‖`. -/
private lemma norm_le_of_zeros_on_ball {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (W : Finset ℂ) (hW : ∀ w ∈ W, F w = 0) {ξ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hW_bd : ∀ w ∈ W, ‖w - ξ‖ ≤ 2 * r)
    (hC : ∀ z ∈ sphere ξ (6 * r), ‖F z‖ ≤ C) (hC_nonneg : 0 ≤ C) :
    ‖F ξ‖ ≤ (1 / 2 : ℝ) ^ W.card * C := by
  obtain ⟨G, hG_diff, hG_eq⟩ := exists_entire_mul_prod_eq F hF W hW
  have hR : 0 < 6 * r := by positivity
  have hG_sphere : ∀ z ∈ sphere ξ (6 * r), ‖G z‖ ≤ C / (4 * r) ^ W.card := by
    intro z hz
    have hz_dist : ‖z - ξ‖ = 6 * r := mem_sphere_iff_norm.mp hz
    have hprod_lb : (4 * r) ^ W.card ≤ ‖∏ w ∈ W, (z - w)‖ := by
      rw [norm_prod]
      have h_each : ∀ w ∈ W, 4 * r ≤ ‖z - w‖ := fun w hw => by
        have h1 : ‖z - ξ‖ ≤ ‖z - w‖ + ‖w - ξ‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - ξ)
        linarith [hW_bd w hw]
      clear hW hW_bd hC hG_eq
      induction W using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
        exact mul_le_mul (h_each a (Finset.mem_insert_self a s))
          (ih (fun w hw => h_each w (Finset.mem_insert_of_mem hw)))
          (by positivity) (by positivity)
    have hprod_pos : 0 < (4 * r) ^ W.card := by positivity
    have hnorm_prod_pos : 0 < ‖∏ w ∈ W, (z - w)‖ := lt_of_lt_of_le hprod_pos hprod_lb
    have hFz := hC z hz
    rw [hG_eq z, norm_mul] at hFz
    calc ‖G z‖ = (‖G z‖ * ‖∏ w ∈ W, (z - w)‖) / ‖∏ w ∈ W, (z - w)‖ := by
          field_simp [hnorm_prod_pos.ne']
      _ ≤ C / (4 * r) ^ W.card := by
          exact div_le_div₀ hC_nonneg hFz hprod_pos hprod_lb
  have hG_cl : DiffContOnCl ℂ G (ball ξ (6 * r)) := hG_diff.differentiableOn.diffContOnCl
  have hGξ : ‖G ξ‖ ≤ C / (4 * r) ^ W.card := by
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 hR hG_cl hG_sphere
  have hprod_ξ : ‖∏ w ∈ W, (ξ - w)‖ ≤ (2 * r) ^ W.card := by
    rw [norm_prod]
    have h_each : ∀ w ∈ W, ‖ξ - w‖ ≤ 2 * r := fun w hw => by
      simpa [norm_sub_rev] using hW_bd w hw
    clear hW hW_bd hC hG_eq hG_sphere hGξ
    induction W using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
      exact mul_le_mul (h_each a (Finset.mem_insert_self a s))
        (ih (fun w hw => h_each w (Finset.mem_insert_of_mem hw)))
        (by positivity) (by positivity)
  rw [hG_eq ξ, norm_mul]
  calc ‖G ξ‖ * ‖∏ w ∈ W, (ξ - w)‖
      ≤ (C / (4 * r) ^ W.card) * (2 * r) ^ W.card :=
        mul_le_mul hGξ hprod_ξ (norm_nonneg _) (by positivity)
    _ = (1 / 2 : ℝ) ^ W.card * C := by
        rw [div_mul_eq_mul_div, mul_comm C _, mul_div_right_comm, ← div_pow]
        have h24 : (2 * r) / (4 * r) = 1 / 2 := by field_simp [hr.ne']; norm_num
        rw [h24, mul_comm]

end AnalyticAux

section SiegelAux

/-- Siegel's lemma: an `m × n` integer matrix with `2 * m ≤ n` and entries bounded by `B` has a
nonzero integer kernel vector with entries bounded by `2 * n * B + 1`. -/
private lemma siegel_lemma {m n B : ℕ} (hm : 0 < m) (hn : 2 * m ≤ n)
    (A : Fin m → Fin n → ℤ) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (2 * n * B + 1 : ℤ)) ∧
      ∀ i, ∑ j, A i j * x j = 0 := by
  let H : ℕ := 2 * n * B + 1
  let L : ℤ := -(n * B * H : ℤ)
  let R : ℤ := (n * B * H : ℤ)
  let T : (Fin n → Fin (H + 1)) → (Fin m → { k : ℤ // k ∈ Finset.Icc L R }) :=
    fun x i => ⟨∑ j, A i j * (x j : ℤ), Finset.mem_Icc.mpr (by
      have h_abs : |∑ j, A i j * (x j : ℤ)| ≤ (n * B * H : ℤ) := by
        calc |∑ j, A i j * (x j : ℤ)|
            ≤ ∑ j : Fin n, |A i j * (x j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |A i j| * |(x j : ℤ)| := by simp [abs_mul]
          _ ≤ ∑ _j : Fin n, (B : ℤ) * (H : ℤ) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul (hA i j) ?_ (abs_nonneg _) (by positivity)
              have hj : (x j : ℕ) ≤ H := Nat.lt_succ_iff.mp (x j).isLt
              rw [abs_of_nonneg (Int.natCast_nonneg _)]
              exact Int.ofNat_le.mpr hj
          _ = (n * B * H : ℤ) := by simp [Finset.sum_const, mul_assoc]
      exact abs_le.mp h_abs)⟩
  have hcard_dom : Fintype.card (Fin n → Fin (H + 1)) = (H + 1) ^ n := by
    simp
  have hcard_cod : Fintype.card (Fin m → { k : ℤ // k ∈ Finset.Icc L R }) =
      (2 * n * B * H + 1) ^ m := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    have hRL : R + 1 - L = ((2 * n * B * H + 1 : ℕ) : ℤ) := by
      dsimp [L, R]
      ring
    rw [hRL, Int.toNat_natCast]
  have h_lt : (2 * n * B * H + 1) ^ m < (H + 1) ^ n := by
    have h_base : 2 * n * B * H + 1 < (H + 1) ^ 2 := by
      dsimp [H]; nlinarith
    calc (2 * n * B * H + 1) ^ m
        < ((H + 1) ^ 2) ^ m := Nat.pow_lt_pow_left h_base hm.ne'
      _ = (H + 1) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
  have h_card_lt : Fintype.card (Fin m → { k : ℤ // k ∈ Finset.Icc L R }) <
      Fintype.card (Fin n → Fin (H + 1)) := by
    rw [hcard_dom, hcard_cod]; exact h_lt
  obtain ⟨u, v, huv, hT⟩ := Fintype.exists_ne_map_eq_of_card_lt T h_card_lt
  refine ⟨fun j => (u j : ℤ) - (v j : ℤ), ?_, ?_, ?_⟩
  · intro h_zero
    apply huv
    ext j
    have hj := congrFun h_zero j
    simp only [Pi.zero_apply] at hj
    omega
  · intro j
    have hu : (u j : ℤ) ≤ 2 * (n : ℤ) * (B : ℤ) + 1 := by
      simpa [H] using Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (u j).isLt)
    have hv : (v j : ℤ) ≤ 2 * (n : ℤ) * (B : ℤ) + 1 := by
      simpa [H] using Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (v j).isLt)
    have hu0 : (0 : ℤ) ≤ u j := Int.natCast_nonneg _
    have hv0 : (0 : ℤ) ≤ v j := Int.natCast_nonneg _
    push_cast
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro i
    have hi := congrArg Subtype.val (congrFun hT i)
    dsimp [T] at hi
    calc ∑ j : Fin n, A i j * ((u j : ℤ) - (v j : ℤ))
        = ∑ j : Fin n, (A i j * (u j : ℤ) - A i j * (v j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin n, A i j * (u j : ℤ)) - ∑ j : Fin n, A i j * (v j : ℤ) :=
          Finset.sum_sub_distrib (f := fun j => A i j * (u j : ℤ)) (g := fun j => A i j * (v j : ℤ))
      _ = 0 := sub_eq_zero.mpr hi

end SiegelAux

section AlgebraAux

/-- `x : K` has integer coordinates bounded by `B` with denominator `D` in the `ℚ`-basis `e`. -/
private def HasIntCoords {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    (e : Module.Basis (Fin d) ℚ K) (D B : ℕ) (x : K) : Prop :=
  ∃ c : Fin d → ℤ, (D : ℚ) • x = ∑ r, (c r : ℚ) • e r ∧ ∀ r, |c r| ≤ (B : ℤ)

private lemma hasIntCoords_of_eq {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    (e : Module.Basis (Fin d) ℚ K) (x : K) :
    ∃ D B : ℕ, 0 < D ∧ HasIntCoords e D B x := by
  let D : ℕ := ∏ r : Fin d, (e.repr x r).den
  have hD_pos : 0 < D := Finset.prod_pos fun r _ => (e.repr x r).pos
  let c : Fin d → ℤ := fun r =>
    (e.repr x r).num * ∏ s ∈ Finset.univ.erase r, ((e.repr x s).den : ℤ)
  have h_eq : (D : ℚ) • x = ∑ r, (c r : ℚ) • e r := by
    conv_lhs => rw [← e.sum_repr x]
    have h_ss : ∀ (q : ℚ) (f : Fin d → K), q • ∑ i, f i = ∑ i, q • f i := fun q f => by
      simp_rw [Algebra.smul_def, Finset.mul_sum]
    rw [h_ss]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul]
    congr 1
    have hD_split : (D : ℚ) = ((e.repr x r).den : ℚ) *
        ∏ s ∈ Finset.univ.erase r, ((e.repr x s).den : ℚ) := by
      dsimp [D]
      push_cast
      rw [← Finset.mul_prod_erase Finset.univ (fun s => ((e.repr x s).den : ℚ)) (Finset.mem_univ r)]
    rw [hD_split]
    have hrat : (e.repr x r) * ((e.repr x r).den : ℚ) = ((e.repr x r).num : ℚ) := by
      conv_lhs => lhs; rw [← Rat.num_div_den (e.repr x r)]
      have hden : ((e.repr x r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (e.repr x r).den_nz
      rw [div_mul_cancel₀ _ hden]
    dsimp [c]
    push_cast
    calc ((e.repr x r).den : ℚ) * (∏ s ∈ Finset.univ.erase r, ((e.repr x s).den : ℚ)) * e.repr x r
        = (e.repr x r * ((e.repr x r).den : ℚ)) *
            ∏ s ∈ Finset.univ.erase r, ((e.repr x s).den : ℚ) := by ring
      _ = ((e.repr x r).num : ℚ) * ∏ s ∈ Finset.univ.erase r, ((e.repr x s).den : ℚ) := by
          rw [hrat]
  let B : ℕ := Finset.univ.sup (fun r => (c r).natAbs)
  refine ⟨D, B, hD_pos, c, h_eq, fun r => ?_⟩
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact Finset.le_sup (f := fun r => (c r).natAbs) (Finset.mem_univ r)

private lemma hasIntCoords_pad {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    {e : Module.Basis (Fin d) ℚ K} {D B : ℕ} {x : K}
    (hx : HasIntCoords e D B x) (k : ℕ) :
    HasIntCoords e (D * k) (B * k) x := by
  obtain ⟨c, hc_eq, hc_bd⟩ := hx
  refine ⟨fun r => c r * (k : ℤ), ?_, fun r => ?_⟩
  · have h_ss : ∀ (q : ℚ) (f : Fin d → K), q • ∑ i, f i = ∑ i, q • f i := fun q f => by
      simp_rw [Algebra.smul_def, Finset.mul_sum]
    rw [Nat.cast_mul, mul_comm (D : ℚ) (k : ℚ), mul_smul, hc_eq, h_ss]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, Int.cast_mul, mul_comm (k : ℚ)]
    push_cast; rfl
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
    push_cast
    exact mul_le_mul_of_nonneg_right (hc_bd r) (Int.natCast_nonneg k)

private lemma hasIntCoords_mono_B {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    {e : Module.Basis (Fin d) ℚ K} {D B₁ B₂ : ℕ} {x : K}
    (hx : HasIntCoords e D B₁ x) (hB : B₁ ≤ B₂) :
    HasIntCoords e D B₂ x := by
  obtain ⟨c, hc_eq, hc_bd⟩ := hx
  exact ⟨c, hc_eq, fun r => (hc_bd r).trans (Int.ofNat_le.mpr hB)⟩

private lemma hasIntCoords_mul {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    {e : Module.Basis (Fin d) ℚ K} {D₀ B₀ D₁ B₁ D₂ B₂ : ℕ} {x y : K}
    (h_basis : ∀ r s, HasIntCoords e D₀ B₀ (e r * e s))
    (hx : HasIntCoords e D₁ B₁ x) (hy : HasIntCoords e D₂ B₂ y) :
    HasIntCoords e (D₀ * D₁ * D₂) (d * d * B₁ * B₂ * B₀) (x * y) := by
  obtain ⟨cx, hcx_eq, hcx_bd⟩ := hx
  obtain ⟨cy, hcy_eq, hcy_bd⟩ := hy
  choose cm hcm_eq hcm_bd using h_basis
  let c : Fin d → ℤ := fun t => ∑ r, ∑ s, cx r * cy s * cm r s t
  refine ⟨c, ?_, fun t => ?_⟩
  · have h_ss : ∀ (q : ℚ) (f : Fin d → K), q • ∑ i, f i = ∑ i, q • f i := fun q f => by
      simp_rw [Algebra.smul_def, Finset.mul_sum]
    have h1 : ((D₀ * D₁ * D₂ : ℕ) : ℚ) • (x * y) =
        (D₀ : ℚ) • (((D₁ : ℚ) • x) * ((D₂ : ℚ) • y)) := by
      push_cast
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul]
    rw [h1, hcx_eq, hcy_eq, Finset.sum_mul]
    simp only [Finset.mul_sum, h_ss]
    have h_term : ∀ r s : Fin d,
        (D₀ : ℚ) • (((cx r : ℚ) • e r) * ((cy s : ℚ) • e s)) =
        ∑ t : Fin d, ((cx r * cy s * cm r s t : ℤ) : ℚ) • e t := by
      intro r s
      have h_assoc : (↑(cx r) * ↑D₀ * ↑(cy s) : ℚ) = (↑(cx r) * ↑(cy s)) * ↑D₀ := by ring
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
        mul_comm (D₀ : ℚ), h_assoc, ← smul_smul, hcm_eq r s, h_ss]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul]; push_cast; ring_nf
    simp_rw [h_term]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s t => ((cx _ * cy s * cm _ s t : ℤ) : ℚ) • e t)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    congr 1
    dsimp [c]; push_cast; exact Finset.sum_comm
  · calc |c t|
        ≤ ∑ r : Fin d, |∑ s : Fin d, cx r * cy s * cm r s t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin d, ∑ s : Fin d, |cx r * cy s * cm r s t| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin d, ∑ _s : Fin d, (B₁ : ℤ) * (B₂ : ℤ) * (B₀ : ℤ) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hcx_bd r) (hcy_bd s) (abs_nonneg _) (by positivity))
            (hcm_bd r s t) (abs_nonneg _) (by positivity)
      _ = ((d * d * B₁ * B₂ * B₀ : ℕ) : ℤ) := by
          simp [Finset.sum_const]; ring

private lemma hasIntCoords_pow_le {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    {e : Module.Basis (Fin d) ℚ K} {D₀ B₀ Bz : ℕ} (hD₀ : 0 < D₀)
    (h_one : HasIntCoords e D₀ B₀ 1)
    (h_basis : ∀ r s, HasIntCoords e D₀ B₀ (e r * e s))
    {z : K} (hz : HasIntCoords e D₀ Bz z) {k M : ℕ} (hk : k ≤ M) :
    HasIntCoords e (D₀ ^ (2 * M + 1))
      ((D₀ ^ 2 * (d * d * Bz * B₀ + 1)) ^ M * B₀) (z ^ k) := by
  let C : ℕ := D₀ ^ 2 * (d * d * Bz * B₀ + 1)
  have h_exact : ∀ n : ℕ,
      HasIntCoords e (D₀ ^ (2 * n + 1)) (C ^ n * B₀) (z ^ n) := by
    intro n
    induction n with
    | zero => simpa using h_one
    | succ n ih =>
      have hmul := hasIntCoords_mul h_basis ih hz
      have hD_eq : D₀ * D₀ ^ (2 * n + 1) * D₀ = D₀ ^ (2 * (n + 1) + 1) := by ring
      rw [hD_eq] at hmul
      rw [pow_succ z n]
      refine hasIntCoords_mono_B hmul ?_
      have h1 : 1 ≤ D₀ ^ 2 := Nat.one_le_pow 2 D₀ hD₀
      calc d * d * (C ^ n * B₀) * Bz * B₀
          = (1 * (d * d * Bz * B₀)) * (C ^ n * B₀) := by ring
        _ ≤ (D₀ ^ 2 * (d * d * Bz * B₀ + 1)) * (C ^ n * B₀) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 (Nat.le_succ _))
        _ = C ^ (n + 1) * B₀ := by rw [pow_succ' C n]; dsimp [C]; ring
  have hpad := hasIntCoords_pad (h_exact k) (D₀ ^ (2 * (M - k)))
  have hD_pad : D₀ ^ (2 * k + 1) * D₀ ^ (2 * (M - k)) = D₀ ^ (2 * M + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hD_pad] at hpad
  refine hasIntCoords_mono_B hpad ?_
  have hD_le_C : D₀ ^ 2 ≤ C := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc (C ^ k * B₀) * D₀ ^ (2 * (M - k))
      = C ^ k * (D₀ ^ 2) ^ (M - k) * B₀ := by rw [pow_mul]; ring
    _ ≤ C ^ k * C ^ (M - k) * B₀ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD_le_C _))
    _ = C ^ (k + (M - k)) * B₀ := by rw [← pow_add]
    _ = C ^ M * B₀ := by congr 2; omega

end AlgebraAux

section LiouvilleAux

private lemma abs_det_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) {C : ℕ}
    (hM : ∀ i j, |M i j| ≤ (C : ℤ)) :
    |M.det| ≤ ((d.factorial * C ^ d : ℕ) : ℤ) := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin d, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin d, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ((C ^ d : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin d, |M (σ i) i| ≤ ∏ _i : Fin d, (C : ℤ) := by
              clear hsign
              have h_each : ∀ i : Fin d, |M (σ i) i| ≤ (C : ℤ) := fun i => hM (σ i) i
              induction (Finset.univ : Finset (Fin d)) using Finset.induction with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (h_each a) ih (by positivity) (by positivity)
          _ = ((C ^ d : ℕ) : ℤ) := by simp [Finset.prod_const]
    _ = ((d.factorial * C ^ d : ℕ) : ℤ) := by
        simp [Finset.sum_const, Fintype.card_perm]

private lemma liouville_lower_bound {K : IntermediateField ℚ ℂ} {d : ℕ} (hd : 0 < d)
    (e : Module.Basis (Fin d) ℚ K) {D₀ B₀ D₁ B₁ : ℕ} (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (h_basis : ∀ r s, HasIntCoords e D₀ B₀ (e r * e s))
    {y : K} (hy_ne : y ≠ 0) (hy : HasIntCoords e D₁ B₁ y) :
    let Emax : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun s => ‖(e s : ℂ)‖)
    let Bmat : ℕ := max (d * d * B₁ * B₀) 1
    ‖(e ⟨0, hd⟩ : ℂ)‖ ≤
      ((D₀ * D₁ : ℕ) : ℝ) * ‖(y : ℂ)‖ *
        ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) := by
  intro Emax Bmat
  have he_coords : ∀ r : Fin d, HasIntCoords e 1 1 (e r) := fun r => by
    refine ⟨fun s => if s = r then 1 else 0, ?_, fun s => by dsimp only; split_ifs <;> norm_num⟩
    simp [Finset.sum_ite_eq']
  have hmul : ∀ r : Fin d, HasIntCoords e (D₀ * D₁ * 1) (d * d * B₁ * 1 * B₀) (y * e r) :=
    fun r => hasIntCoords_mul h_basis hy (he_coords r)
  choose T hT_eq hT_bd using hmul
  have hT_eq' : ∀ r : Fin d, ((D₀ * D₁ : ℕ) : ℚ) • (y * e r) = ∑ s, (T r s : ℚ) • e s := by
    intro r; simpa [mul_one] using hT_eq r
  have hT_bd' : ∀ r s : Fin d, |T r s| ≤ (Bmat : ℤ) := fun r s => by
    have h1 : |T r s| ≤ ((d * d * B₁ * B₀ : ℕ) : ℤ) := by simpa [mul_one] using hT_bd r s
    exact h1.trans (Int.ofNat_le.mpr (le_max_left _ _))
  let TM : Matrix (Fin d) (Fin d) ℤ := Matrix.of T
  have hdet_ne : TM.det ≠ 0 := by
    intro hdet0
    have hdetQ : (Matrix.transpose (TM.map (Int.cast : ℤ → ℚ))).det = 0 := by
      rw [Matrix.det_transpose]
      have hmap : (TM.map (Int.cast : ℤ → ℚ)).det = ((TM.det : ℤ) : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det TM).symm
      rw [hmap, hdet0, Int.cast_zero]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    have h_sum_zero : ((D₀ * D₁ : ℕ) : ℚ) • (y * ∑ r, v r • e r) = 0 := by
      have h_ss : ∀ (q : ℚ) (f : Fin d → K), q • ∑ i, f i = ∑ i, q • f i := fun q f => by
        simp_rw [Algebra.smul_def, Finset.mul_sum]
      rw [Finset.mul_sum, h_ss]
      have h_each : ∀ r : Fin d, ((D₀ * D₁ : ℕ) : ℚ) • (y * (v r • e r)) =
          ∑ s, (v r * (T r s : ℚ)) • e s := fun r => by
        rw [Algebra.mul_smul_comm, smul_comm, hT_eq' r, h_ss]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_smul]
      simp_rw [h_each]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.sum_smul]
      have hs := congrFun hv_mul s
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.zero_apply] at hs
      have hs' : ∑ r, v r * (T r s : ℚ) = 0 := by
        simpa [TM, mul_comm] using hs
      rw [hs', zero_smul]
    have hD_ne : ((D₀ * D₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hD₀ hD₁).ne'
    rw [Algebra.smul_def, mul_eq_zero] at h_sum_zero
    rcases h_sum_zero with h | h
    · exact hD_ne ((map_eq_zero (algebraMap ℚ K)).mp h)
    · have h_lin : ∑ r, v r • e r = 0 := (mul_eq_zero.mp h).resolve_left hy_ne
      exact hv_ne (funext (Fintype.linearIndependent_iff.mp e.linearIndependent v h_lin))
  have hdet_ge : (1 : ℝ) ≤ |(TM.det : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |TM.det| := Int.one_le_abs hdet_ne
    exact_mod_cast h1
  let w : Fin d → ℂ := fun r => (e r : ℂ)
  have hTw : Matrix.mulVec (TM.map (Int.cast : ℤ → ℂ)) w =
      (((D₀ * D₁ : ℕ) : ℂ) * (y : ℂ)) • w := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, w]
    have h_eq := congrArg (fun z : K => (z : ℂ)) (hT_eq' r)
    have h_lhs : (((algebraMap ℚ K) ↑(D₀ * D₁) : K) : ℂ) = ((D₀ * D₁ : ℕ) : ℂ) := by
      change K.subtype ((algebraMap ℚ K) ↑(D₀ * D₁)) = _; simp
    have h_rhs : ∀ s, (((algebraMap ℚ K) ↑(T r s) : K) : ℂ) = (T r s : ℂ) := fun s => by
      change K.subtype ((algebraMap ℚ K) ↑(T r s)) = _; simp
    simp only [Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_sum,
      h_lhs, h_rhs] at h_eq
    simpa [TM, mul_assoc] using h_eq.symm
  have hadj : (TM.det : ℂ) • w = (((D₀ * D₁ : ℕ) : ℂ) * (y : ℂ)) •
      Matrix.mulVec (TM.adjugate.map (Int.cast : ℤ → ℂ)) w := by
    have h1 : (TM.adjugate.map (Int.cast : ℤ → ℂ)) * (TM.map (Int.cast : ℤ → ℂ)) =
        (TM.det : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h0 := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.adjugate_mul TM)
      rw [map_mul] at h0
      refine h0.trans ?_
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    calc (TM.det : ℂ) • w
        = Matrix.mulVec ((TM.det : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) w := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Matrix.mulVec ((TM.adjugate.map (Int.cast : ℤ → ℂ)) * (TM.map (Int.cast : ℤ → ℂ))) w := by
          rw [h1]
      _ = Matrix.mulVec (TM.adjugate.map (Int.cast : ℤ → ℂ))
            (Matrix.mulVec (TM.map (Int.cast : ℤ → ℂ)) w) := by
          rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (TM.adjugate.map (Int.cast : ℤ → ℂ))
            ((((D₀ * D₁ : ℕ) : ℂ) * (y : ℂ)) • w) := by
          rw [hTw]
      _ = (((D₀ * D₁ : ℕ) : ℂ) * (y : ℂ)) •
            Matrix.mulVec (TM.adjugate.map (Int.cast : ℤ → ℂ)) w := by
          rw [Matrix.mulVec_smul]
  have hadj_bd : ∀ i j : Fin d, |TM.adjugate i j| ≤ ((d.factorial * Bmat ^ d : ℕ) : ℤ) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine abs_det_le _ fun a b => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs <;> [exact Int.ofNat_le.mpr (le_max_right _ _); positivity]
    · exact hT_bd' a b
  let r₀ : Fin d := ⟨0, hd⟩
  have h_eval := congrArg norm (congrFun hadj r₀)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast,
    Matrix.mulVec, dotProduct, Matrix.map_apply] at h_eval
  have h_sum_bd : ‖∑ s : Fin d, (TM.adjugate r₀ s : ℂ) * w s‖ ≤
      (d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax := by
    calc ‖∑ s : Fin d, (TM.adjugate r₀ s : ℂ) * w s‖
        ≤ ∑ s : Fin d, ‖(TM.adjugate r₀ s : ℂ) * w s‖ := norm_sum_le _ _
      _ ≤ ∑ _s : Fin d, ((d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_mul, Complex.norm_intCast]
          have h1 : |(TM.adjugate r₀ s : ℝ)| ≤ (d.factorial : ℝ) * (Bmat : ℝ) ^ d := by
            exact_mod_cast hadj_bd r₀ s
          have h2 : ‖w s‖ ≤ Emax := Finset.le_sup' (fun k => ‖(e k : ℂ)‖) (Finset.mem_univ s)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax := by
          simp [Finset.sum_const]; ring
  calc ‖(e r₀ : ℂ)‖
      ≤ |(TM.det : ℝ)| * ‖(e r₀ : ℂ)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hdet_ge
    _ = ((D₀ * D₁ : ℕ) : ℝ) * ‖(y : ℂ)‖ * ‖∑ s : Fin d, (TM.adjugate r₀ s : ℂ) * w s‖ := h_eval
    _ ≤ ((D₀ * D₁ : ℕ) : ℝ) * ‖(y : ℂ)‖ *
          ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) := by
        exact mul_le_mul_of_nonneg_left h_sum_bd (by positivity)

end LiouvilleAux

section MainTheorem

private lemma hasIntCoords_sum {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    {e : Module.Basis (Fin d) ℚ K} {D B P : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → ℤ) (hp : ∀ i, |p i| ≤ (P : ℤ))
    (f : ι → K) (hf : ∀ i, HasIntCoords e D B (f i)) :
    HasIntCoords e D (Fintype.card ι * P * B) (∑ i, (p i : ℚ) • f i) := by
  choose c hc_eq hc_bd using hf
  refine ⟨fun r => ∑ i, p i * c i r, ?_, fun r => ?_⟩
  · have h_ss : ∀ (q : ℚ) (g : Fin d → K), q • ∑ j, g j = ∑ j, q • g j := fun q g => by
      simp_rw [Algebra.smul_def, Finset.mul_sum]
    have h_ssI : ∀ (q : ℚ) (g : ι → K), q • ∑ j, g j = ∑ j, q • g j := fun q g => by
      simp_rw [Algebra.smul_def, Finset.mul_sum]
    rw [h_ssI]
    have h_each : ∀ i : ι, (D : ℚ) • ((p i : ℚ) • f i) =
        ∑ r : Fin d, ((p i * c i r : ℤ) : ℚ) • e r := fun i => by
      rw [smul_comm, hc_eq i, h_ss]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul]; push_cast; rfl
    simp_rw [h_each]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_smul]
    congr 1; push_cast; rfl
  · calc |∑ i : ι, p i * c i r|
        ≤ ∑ i : ι, |p i * c i r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (P : ℤ) * (B : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hp i) (hc_bd i r) (abs_nonneg _) (by positivity)
      _ = ((Fintype.card ι * P * B : ℕ) : ℤ) := by
          simp [Finset.sum_const]; ring

private lemma hasIntCoords_prod6 {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}
    {e : Module.Basis (Fin d) ℚ K} {D₀ B₀ : ℕ} (hD₀ : 0 < D₀)
    (h_one : HasIntCoords e D₀ B₀ 1)
    (h_basis : ∀ r s, HasIntCoords e D₀ B₀ (e r * e s))
    (z : Fin 2 → Fin 3 → K) (hz : ∀ i j, HasIntCoords e D₀ B₀ (z i j))
    (k : Fin 2 → ℕ) (m : Fin 3 → ℕ) {L M : ℕ}
    (hk : ∀ i, k i ≤ L) (hm : ∀ j, m j ≤ M) :
    let C₀ : ℕ := D₀ ^ 2 * (d * d * B₀ * B₀ + 1)
    let C₆ : ℕ := (d * d * B₀ + 1) ^ 5 * (C₀ + 1) ^ 6 * (B₀ + 1) ^ 6
    HasIntCoords e (D₀ ^ (12 * (L * M) + 11)) (C₆ ^ (L * M + 1))
      (∏ i : Fin 2, ∏ j : Fin 3, (z i j) ^ (k i * m j)) := by
  intro C₀ C₆
  have hp : ∀ i j, HasIntCoords e (D₀ ^ (2 * (L * M) + 1)) (C₀ ^ (L * M) * B₀)
      ((z i j) ^ (k i * m j)) := fun i j =>
    hasIntCoords_pow_le hD₀ h_one h_basis (hz i j) (Nat.mul_le_mul (hk i) (hm j))
  have h01 := hasIntCoords_mul h_basis (hp 0 0) (hp 0 1)
  have h012 := hasIntCoords_mul h_basis h01 (hp 0 2)
  have h101 := hasIntCoords_mul h_basis (hp 1 0) (hp 1 1)
  have h1012 := hasIntCoords_mul h_basis h101 (hp 1 2)
  have hall := hasIntCoords_mul h_basis h012 h1012
  have h_prod_eq : (∏ i : Fin 2, ∏ j : Fin 3, (z i j) ^ (k i * m j)) =
      ((z 0 0) ^ (k 0 * m 0) * (z 0 1) ^ (k 0 * m 1) * (z 0 2) ^ (k 0 * m 2)) *
      ((z 1 0) ^ (k 1 * m 0) * (z 1 1) ^ (k 1 * m 1) * (z 1 2) ^ (k 1 * m 2)) := by
    simp [Fin.prod_univ_two, Fin.prod_univ_three]
  have hD_eq : D₀ * (D₀ * (D₀ * D₀ ^ (2 * (L * M) + 1) * D₀ ^ (2 * (L * M) + 1)) *
      D₀ ^ (2 * (L * M) + 1)) * (D₀ * (D₀ * D₀ ^ (2 * (L * M) + 1) * D₀ ^ (2 * (L * M) + 1)) *
      D₀ ^ (2 * (L * M) + 1)) = D₀ ^ (12 * (L * M) + 11) := by ring
  rw [h_prod_eq, ← hD_eq]
  refine hasIntCoords_mono_B hall ?_
  let A : ℕ := C₀ ^ (L * M) * B₀
  have hA_le : A ≤ (C₀ + 1) ^ (L * M + 1) * (B₀ + 1) := by
    calc C₀ ^ (L * M) * B₀
        ≤ (C₀ + 1) ^ (L * M) * (B₀ + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.le_succ _)
      _ ≤ (C₀ + 1) ^ (L * M + 1) * (B₀ + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))
  calc d * d * (d * d * (d * d * A * A * B₀) * A * B₀) *
        (d * d * (d * d * A * A * B₀) * A * B₀) * B₀
      = (d * d * B₀) ^ 5 * A ^ 6 := by ring
    _ ≤ (d * d * B₀ + 1) ^ 5 * ((C₀ + 1) ^ (L * M + 1) * (B₀ + 1)) ^ 6 := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
          (Nat.pow_le_pow_left hA_le _)
    _ ≤ C₆ ^ (L * M + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (L * M + 1) 6, pow_mul]
        have h1 : (d * d * B₀ + 1) ^ 5 ≤ ((d * d * B₀ + 1) ^ 5) ^ (L * M + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero _) _
        have h2 : (B₀ + 1) ^ 6 ≤ ((B₀ + 1) ^ 6) ^ (L * M + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero _) _
        calc (d * d * B₀ + 1) ^ 5 * (((C₀ + 1) ^ 6) ^ (L * M + 1) * (B₀ + 1) ^ 6)
            ≤ ((d * d * B₀ + 1) ^ 5) ^ (L * M + 1) *
                (((C₀ + 1) ^ 6) ^ (L * M + 1) * ((B₀ + 1) ^ 6) ^ (L * M + 1)) := by
              exact Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
          _ = C₆ ^ (L * M + 1) := by
              simp only [C₆, mul_pow]
              ring

private lemma aux_poly_upper_bound {L P_bd : ℕ} (p : Fin (L + 1) × Fin (L + 1) → ℤ)
    (hp_bd : ∀ k, |p k| ≤ (P_bd : ℤ)) (x : Fin 2 → ℂ)
    (W : Finset ℂ) (ξ : ℂ) {r : ℝ} (hr : 0 < r)
    (hF_diff : Differentiable ℂ (fun z => ∑ k : Fin (L + 1) × Fin (L + 1),
      (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z)))
    (hW_zeros : ∀ w ∈ W, (∑ k : Fin (L + 1) × Fin (L + 1),
      (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * w)) = 0)
    (hW_bd : ∀ w ∈ W, ‖w - ξ‖ ≤ 2 * r)
    {R_bd : ℝ} (hR_bd : ∀ z ∈ sphere ξ (6 * r), ‖z‖ ≤ R_bd) :
    ‖∑ k : Fin (L + 1) × Fin (L + 1),
      (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * ξ)‖ ≤
    (1 / 2 : ℝ) ^ W.card * (((L + 1) ^ 2 : ℕ) * (P_bd : ℝ) *
      Real.exp (2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) * R_bd)) := by
  let F : ℂ → ℂ := fun z => ∑ k : Fin (L + 1) × Fin (L + 1),
    (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z)
  have hC_bd : ∀ z ∈ sphere ξ (6 * r), ‖F z‖ ≤ ((L + 1) ^ 2 : ℕ) * (P_bd : ℝ) *
      Real.exp (2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) * R_bd) := by
    intro z hz
    have hz_norm : ‖z‖ ≤ R_bd := hR_bd z hz
    dsimp [F]
    calc ‖∑ k : Fin (L + 1) × Fin (L + 1),
            (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z)‖
        ≤ ∑ k : Fin (L + 1) × Fin (L + 1),
            ‖(p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin (L + 1) × Fin (L + 1),
            (P_bd : ℝ) * Real.exp (2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) * R_bd) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_intCast, Complex.norm_exp]
          have hp_le : |(p k : ℝ)| ≤ P_bd := by exact_mod_cast hp_bd k
          have hfreq_norm : ‖(k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1‖ ≤ 2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) := by
            have hk1 : (k.1.val : ℝ) ≤ L := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.1.isLt)
            have hk2 : (k.2.val : ℝ) ≤ L := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2.isLt)
            calc ‖(k.1.val : ℂ) * x 0 + (k.2.val : ℂ) * x 1‖
                ≤ ‖(k.1.val : ℂ) * x 0‖ + ‖(k.2.val : ℂ) * x 1‖ := norm_add_le _ _
              _ = (k.1.val : ℝ) * ‖x 0‖ + (k.2.val : ℝ) * ‖x 1‖ := by
                  simp only [norm_mul, Complex.norm_natCast]
              _ ≤ (L : ℝ) * ‖x 0‖ + (L : ℝ) * ‖x 1‖ := by gcongr
              _ ≤ 2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) := by
                  have : 0 ≤ (L : ℝ) * (‖x 0‖ + ‖x 1‖) := by positivity
                  linarith
          have hre_le : (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z).re ≤
              2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) * R_bd := by
            calc (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z).re
                ≤ ‖((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z‖ := Complex.re_le_norm _
              _ = ‖(k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1‖ * ‖z‖ := norm_mul _ _
              _ ≤ (2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖)) * R_bd :=
                  mul_le_mul hfreq_norm hz_norm (norm_nonneg _) (by positivity)
          exact mul_le_mul hp_le (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity)
      _ = ((L + 1) ^ 2 : ℕ) * (P_bd : ℝ) * Real.exp (2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) * R_bd) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]
          ring
  exact norm_le_of_zeros_on_ball hF_diff W hW_zeros hr hW_bd hC_bd (by positivity)

private lemma aux_poly_not_all_zeros {L P_bd : ℕ} (p : Fin (L + 1) × Fin (L + 1) → ℤ)
    (hp_bd : ∀ k, |p k| ≤ (P_bd : ℤ)) (hP_bd_pos : 0 < P_bd) (x : Fin 2 → ℂ) (y : Fin 3 → ℂ)
    (hpt_inj : Function.Injective (fun m : ℕ × ℕ × ℕ => (m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2))
    (hF_diff : Differentiable ℂ (fun z => ∑ k : Fin (L + 1) × Fin (L + 1),
      (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z)))
    (hF_not_zero : ∃ z₀ : ℂ, (∑ k : Fin (L + 1) × Fin (L + 1),
      (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z₀)) ≠ 0) :
    ∃ M' : ℕ, ∃ m : Fin (M' + 1) × Fin (M' + 1) × Fin (M' + 1),
      (∑ k : Fin (L + 1) × Fin (L + 1),
        (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) *
          ((m.1.val : ℂ) * y 0 + (m.2.1.val : ℂ) * y 1 + (m.2.2.val : ℂ) * y 2))) ≠ 0 := by
  let pt : ℕ × ℕ × ℕ → ℂ := fun m => (m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2
  let F : ℂ → ℂ := fun z => ∑ k : Fin (L + 1) × Fin (L + 1),
    (p k : ℂ) * Complex.exp (((k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1) * z)
  let Xn : ℝ := ‖x 0‖ + ‖x 1‖
  let Yn : ℝ := ‖y 0‖ + ‖y 1‖ + ‖y 2‖
  let n_vars : ℕ := (L + 1) ^ 2
  by_contra h_all
  push Not at h_all
  obtain ⟨z₀, hz₀⟩ := hF_not_zero
  have hz₀_pos : 0 < ‖F z₀‖ := norm_pos_iff.mpr hz₀
  have h_bd_all : ∀ M' : ℕ, 1 ≤ M' → ‖F z₀‖ ≤
      (1 / 2 : ℝ) ^ ((M' + 1) ^ 3) * ((n_vars : ℝ) * (P_bd : ℝ) *
        Real.exp (2 * (L : ℝ) * Xn * (6 * ((M' : ℝ) * Yn + ‖z₀‖ + 1) + ‖z₀‖))) := by
    intro M' _hM'
    let W : Finset ℂ := Finset.univ.image
      (fun m : Fin (M' + 1) × Fin (M' + 1) × Fin (M' + 1) => pt (m.1.val, m.2.1.val, m.2.2.val))
    have hW_card : W.card = (M' + 1) ^ 3 := by
      rw [Finset.card_image_of_injective]
      · simp; ring
      · intro a b hab
        have h1 := hpt_inj hab
        rcases a with ⟨a1, a2, a3⟩
        rcases b with ⟨b1, b2, b3⟩
        simp only [Prod.mk.injEq] at h1
        exact Prod.ext (Fin.ext h1.1) (Prod.ext (Fin.ext h1.2.1) (Fin.ext h1.2.2))
    let r : ℝ := (M' : ℝ) * Yn + ‖z₀‖ + 1
    have hr : 0 < r := by positivity
    have hW_zeros : ∀ w ∈ W, F w = 0 := by
      rintro w hw
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
      exact h_all M' m
    have hW_bd : ∀ w ∈ W, ‖w - z₀‖ ≤ 2 * r := by
      rintro w hw
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
      have h_norm_m : ‖pt (m.1.val, m.2.1.val, m.2.2.val)‖ ≤ (M' : ℝ) * Yn := by
        have hm1 : (m.1.val : ℝ) ≤ M' := Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.1.isLt)
        have hm2 : (m.2.1.val : ℝ) ≤ M' := Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.2.1.isLt)
        have hm3 : (m.2.2.val : ℝ) ≤ M' := Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.2.2.isLt)
        dsimp [pt, Yn]
        calc ‖(m.1.val : ℂ) * y 0 + (m.2.1.val : ℂ) * y 1 + (m.2.2.val : ℂ) * y 2‖
            ≤ ‖(m.1.val : ℂ) * y 0‖ + ‖(m.2.1.val : ℂ) * y 1‖ + ‖(m.2.2.val : ℂ) * y 2‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl ‖(m.2.2.val : ℂ) * y 2‖))
          _ = (m.1.val : ℝ) * ‖y 0‖ + (m.2.1.val : ℝ) * ‖y 1‖ + (m.2.2.val : ℝ) * ‖y 2‖ := by
              simp only [norm_mul, Complex.norm_natCast]
          _ ≤ (M' : ℝ) * ‖y 0‖ + (M' : ℝ) * ‖y 1‖ + (M' : ℝ) * ‖y 2‖ := by gcongr
          _ = (M' : ℝ) * (‖y 0‖ + ‖y 1‖ + ‖y 2‖) := by ring
      calc ‖pt (m.1.val, m.2.1.val, m.2.2.val) - z₀‖
          ≤ ‖pt (m.1.val, m.2.1.val, m.2.2.val)‖ + ‖z₀‖ := norm_sub_le _ _
        _ ≤ (M' : ℝ) * Yn + ‖z₀‖ := by gcongr
        _ ≤ 2 * r := by dsimp [r]; linarith
    have hR_bd : ∀ z ∈ sphere z₀ (6 * r), ‖z‖ ≤ 6 * r + ‖z₀‖ := fun z hz => by
      have h1 : ‖z - z₀‖ = 6 * r := mem_sphere_iff_norm.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ = 6 * r + ‖z₀‖ := by rw [h1]
    rw [← hW_card]
    exact aux_poly_upper_bound p hp_bd x W z₀ hr hF_diff hW_zeros hW_bd hR_bd
  let K_lin : ℝ := 2 * (L : ℝ) * Xn * (6 * Yn)
  let K_con : ℝ := (n_vars : ℝ) * (P_bd : ℝ) *
    Real.exp (2 * (L : ℝ) * Xn * (6 * (‖z₀‖ + 1) + ‖z₀‖))
  obtain ⟨M', hM'1, hM'_ge⟩ : ∃ M' : ℕ, 1 ≤ M' ∧
      (K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2 < (M' : ℝ) := by
    refine ⟨max (Nat.ceil ((K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2) + 1) 1,
      le_max_right _ _, ?_⟩
    have h1 := Nat.le_ceil ((K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2)
    have h2 : (Nat.ceil ((K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2) : ℝ) <
        ((Nat.ceil ((K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    have h3 : ((Nat.ceil ((K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2) + 1 : ℕ) : ℝ) ≤
        ((max (Nat.ceil ((K_lin + Real.log (K_con / ‖F z₀‖ + 1)) / Real.log 2) + 1) 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    linarith
  have h_bd := h_bd_all M' hM'1
  have h_exp_eq : 2 * (L : ℝ) * Xn * (6 * ((M' : ℝ) * Yn + ‖z₀‖ + 1) + ‖z₀‖) =
      K_lin * (M' : ℝ) + 2 * (L : ℝ) * Xn * (6 * (‖z₀‖ + 1) + ‖z₀‖) := by
    dsimp [K_lin]; ring
  rw [h_exp_eq, Real.exp_add] at h_bd
  have h_rhs_eq : (1 / 2 : ℝ) ^ ((M' + 1) ^ 3) * ((n_vars : ℝ) * (P_bd : ℝ) *
      (Real.exp (K_lin * (M' : ℝ)) * Real.exp (2 * (L : ℝ) * Xn * (6 * (‖z₀‖ + 1) + ‖z₀‖)))) =
      (1 / 2 : ℝ) ^ ((M' + 1) ^ 3) * (K_con * Real.exp (K_lin * (M' : ℝ))) := by
    dsimp [K_con]; ring
  rw [h_rhs_eq] at h_bd
  have h_lt_log : Real.log (K_con / ‖F z₀‖ + 1) + K_lin * (M' : ℝ) <
      ((M' + 1) ^ 3 : ℝ) * Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : K_lin + Real.log (K_con / ‖F z₀‖ + 1) < (M' : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp hM'_ge
    have hM'_ge1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'1
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by linarith
    have h_mul : K_lin * (M' : ℝ) + Real.log (K_con / ‖F z₀‖ + 1) * (M' : ℝ) <
        (M' : ℝ) ^ 2 * Real.log 2 := by
      calc K_lin * (M' : ℝ) + Real.log (K_con / ‖F z₀‖ + 1) * (M' : ℝ)
          = (K_lin + Real.log (K_con / ‖F z₀‖ + 1)) * (M' : ℝ) := by ring
        _ < ((M' : ℝ) * Real.log 2) * (M' : ℝ) := mul_lt_mul_of_pos_right h1 hM'_pos
        _ = (M' : ℝ) ^ 2 * Real.log 2 := by ring
    have h_log_pos : 0 < Real.log (K_con / ‖F z₀‖ + 1) := by
      have hK_con_pos : 0 < K_con := by positivity
      have h_div_pos : 0 < K_con / ‖F z₀‖ := div_pos hK_con_pos hz₀_pos
      exact Real.log_pos (by linarith)
    have h_log_le : Real.log (K_con / ‖F z₀‖ + 1) ≤ Real.log (K_con / ‖F z₀‖ + 1) * (M' : ℝ) :=
      le_mul_of_one_le_right h_log_pos.le hM'_ge1
    have h_m2_le : (M' : ℝ) ^ 2 ≤ ((M' + 1) ^ 3 : ℝ) := by
      have h_nat : M' ^ 2 ≤ (M' + 1) ^ 3 := by
        calc M' ^ 2 ≤ (M' + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
          _ ≤ (M' + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      exact_mod_cast h_nat
    have h_pow_le : (M' : ℝ) ^ 2 * Real.log 2 ≤ ((M' + 1) ^ 3 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h_m2_le hlog2.le
    linarith
  have h_contra : K_con * Real.exp (K_lin * (M' : ℝ)) < ‖F z₀‖ * 2 ^ ((M' + 1) ^ 3) := by
    have h1 : Real.exp (Real.log (K_con / ‖F z₀‖ + 1) + K_lin * (M' : ℝ)) <
        Real.exp (((M' + 1) ^ 3 : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h_lt_log
    rw [Real.exp_add, Real.exp_log (by positivity)] at h1
    have h2 : Real.exp (((M' + 1) ^ 3 : ℝ) * Real.log 2) = 2 ^ ((M' + 1) ^ 3) := by
      have h_nat : ((M' + 1 : ℝ) ^ 3) = (((M' + 1) ^ 3 : ℕ) : ℝ) := by norm_cast
      rw [h_nat, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [h2] at h1
    have h3 : K_con / ‖F z₀‖ * Real.exp (K_lin * (M' : ℝ)) <
        (K_con / ‖F z₀‖ + 1) * Real.exp (K_lin * (M' : ℝ)) := by
      gcongr; linarith
    have h4 := h3.trans h1
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hz₀_pos, mul_comm (2 ^ ((M' + 1) ^ 3)) ‖F z₀‖] at h4
  have h_bd2 : ‖F z₀‖ * 2 ^ ((M' + 1) ^ 3) ≤ K_con * Real.exp (K_lin * (M' : ℝ)) := by
    have h_inv : (1 / 2 : ℝ) ^ ((M' + 1) ^ 3) = (2 ^ ((M' + 1) ^ 3))⁻¹ := by
      rw [one_div, inv_pow]
    rw [h_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h_bd
    exact h_bd
  linarith

private lemma six_exponentials_log_contradiction
    {d N M₁ L D₀ B₀ C₆ n_vars P_bd : ℕ}
    (hd : 0 < d) (hN_pos : 0 < N) (hM₁_pos : 0 < M₁) (hM_lt_M₁ : N ^ 2 < M₁)
    (hL_eq : L = 4 * d * N ^ 3) (hL_pos : 0 < L) (hM_pos : 0 < N ^ 2)
    (hD₀_pos : 0 < D₀) (hC₆_pos : 0 < C₆) (hn_vars_pos : 0 < n_vars) (hP_bd_pos : 0 < P_bd)
    {Xn Yn Emax e0_norm Fξ_norm C_up C_lo : ℝ}
    (he₀_pos : 0 < e0_norm) (hEmax_pos : 0 < Emax)
    (hCup_eq : C_up = 7 + 4 * Real.log (4 * d + 1) + 2 * Real.log (C₆ : ℝ) + 14 * Xn * (Yn + 1))
    (hClo_eq : C_lo = Real.log (D₀ : ℝ) * 14 + Real.log (C₆ : ℝ) * (4 * d + 2) +
      (d + 1) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) +
      Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1))
    (hN_gt : 4 * (d : ℝ) * (C_up + C_lo) / Real.log 2 < (N : ℝ))
    (hn_vars_le : n_vars = (L + 1) ^ 2)
    (hP_bd_le : (P_bd : ℝ) ≤ 3 * (n_vars : ℝ) * (C₆ : ℝ) ^ (L * M₁ + 1))
    (hP_bd_nat : P_bd ≤ 3 * n_vars * C₆ ^ (L * M₁ + 1))
    (h_upper : Fξ_norm ≤ (1 / 2 : ℝ) ^ (M₁ ^ 3) *
      ((n_vars : ℝ) * (P_bd : ℝ) * Real.exp (14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1))))
    (h_liouville : e0_norm ≤
      ((D₀ * D₀ ^ (12 * (L * M₁) + 11) : ℕ) : ℝ) * Fξ_norm *
        ((d : ℝ) * (d.factorial : ℝ) *
          ((max (d * d * (n_vars * P_bd * C₆ ^ (L * M₁ + 1)) * B₀) 1 : ℕ) : ℝ) ^ d * Emax)) :
    False := by
  have hLM₁_ge1 : 1 ≤ L * M₁ := Nat.mul_pos hL_pos hM₁_pos
  have hn_vars_bd : (n_vars : ℝ) ≤ ((4 * d + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    rw [hn_vars_le]
    have hL1 : L + 1 ≤ (4 * d + 1) * L := by
      have h_pos : 1 ≤ 4 * d := by omega
      calc L + 1 ≤ L + L := Nat.add_le_add_left hL_pos L
        _ = 2 * L := by ring
        _ ≤ (4 * d + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (L + 1) ^ 2 ≤ ((4 * d + 1) * L) ^ 2 := Nat.pow_le_pow_left hL1 2
    have h2r : ((L + 1) ^ 2 : ℝ) ≤ (((4 * d + 1) * L) ^ 2 : ℝ) := by exact_mod_cast h2
    simpa [mul_pow] using h2r
  have h_2pow_le : (2 : ℝ) ^ (M₁ ^ 3) ≤
      Real.exp ((C_up + C_lo) * (L : ℝ) * (M₁ : ℝ)) := by
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have h_log_n : Real.log (n_vars : ℝ) ≤ 2 * Real.log (4 * d + 1) + 2 * (L : ℝ) * (M₁ : ℝ) := by
      have h1 : (n_vars : ℝ) ≤ ((4 * d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (L : ℝ) * (M₁ : ℝ)) := by
        refine hn_vars_bd.trans ?_
        gcongr
        have hL_exp : (L : ℝ) ≤ Real.exp (L : ℝ) := by linarith [Real.add_one_le_exp (L : ℝ)]
        calc (L : ℝ) ^ 2 ≤ (Real.exp (L : ℝ)) ^ 2 := by gcongr
          _ = Real.exp (2 * (L : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp (2 * (L : ℝ) * (M₁ : ℝ)) := by
              calc Real.exp (2 * (L : ℝ)) = Real.exp (2 * (L : ℝ) * 1) := by ring_nf
                _ ≤ Real.exp (2 * (L : ℝ) * (M₁ : ℝ)) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM1_ge1 (by positivity))
      have hpos : 0 < (n_vars : ℝ) := by positivity
      calc Real.log (n_vars : ℝ)
          ≤ Real.log (((4 * d + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (L : ℝ) * (M₁ : ℝ))) :=
            Real.log_le_log hpos h1
        _ = 2 * Real.log (4 * d + 1) + 2 * (L : ℝ) * (M₁ : ℝ) := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
            norm_cast
    have h_log_C6 : Real.log ((C₆ : ℝ) ^ (L * M₁ + 1)) ≤ 2 * Real.log (C₆ : ℝ) * (L : ℝ) * (M₁ : ℝ) := by
      rw [Real.log_pow]
      have hC6_nonneg : 0 ≤ Real.log (C₆ : ℝ) := Real.log_nonneg (by exact_mod_cast hC₆_pos)
      have h1 : ((L * M₁ + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) * (M₁ : ℝ) := by
        have h_nat : L * M₁ + 1 ≤ 2 * L * M₁ := by
          have : 1 ≤ L * M₁ := hLM₁_ge1
          nlinarith
        exact_mod_cast h_nat
      calc ((L * M₁ + 1 : ℕ) : ℝ) * Real.log (C₆ : ℝ)
          ≤ (2 * (L : ℝ) * (M₁ : ℝ)) * Real.log (C₆ : ℝ) := by gcongr
        _ = 2 * Real.log (C₆ : ℝ) * (L : ℝ) * (M₁ : ℝ) := by ring
    let B₁ := n_vars * P_bd * C₆ ^ (L * M₁ + 1)
    let Bmat := max (d * d * B₁ * B₀) 1
    let D₁ := D₀ ^ (12 * (L * M₁) + 11)
    have h_prod_pos : 0 < ((D₀ * D₁ : ℕ) : ℝ) *
        ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) := by positivity
    have h_comb : (2 : ℝ) ^ (M₁ ^ 3) ≤
        ((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) / e0_norm *
          ((n_vars : ℝ) * (P_bd : ℝ) * Real.exp (14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1))) := by
      have h_lb : e0_norm /
          (((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax)) ≤ Fξ_norm := by
        rw [div_le_iff₀ h_prod_pos]
        calc e0_norm
            ≤ ((D₀ * D₁ : ℕ) : ℝ) * Fξ_norm *
                ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) := h_liouville
          _ = Fξ_norm * (((D₀ * D₁ : ℕ) : ℝ) *
                ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax)) := by ring
      have h_ub : Fξ_norm * (2 : ℝ) ^ (M₁ ^ 3) ≤
          (n_vars : ℝ) * (P_bd : ℝ) * Real.exp (14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1)) := by
        have h_inv : (1 / 2 : ℝ) ^ (M₁ ^ 3) = ((2 : ℝ) ^ (M₁ ^ 3))⁻¹ := by rw [one_div, inv_pow]
        rw [h_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h_upper
        exact h_upper
      calc (2 : ℝ) ^ (M₁ ^ 3)
          = (e0_norm / (((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax)))⁻¹ *
              (e0_norm / (((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax)) *
                (2 : ℝ) ^ (M₁ ^ 3)) := by
              have hne : e0_norm / (((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax)) ≠ 0 :=
                (div_pos he₀_pos h_prod_pos).ne'
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ ≤ ((((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax)) / e0_norm) *
              (Fξ_norm * (2 : ℝ) ^ (M₁ ^ 3)) := by
              rw [inv_div]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_lb (by positivity)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h_ub (by positivity)
    have h_log_comb : Real.log ((2 : ℝ) ^ (M₁ ^ 3)) ≤
        Real.log (((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) / e0_norm *
          ((n_vars : ℝ) * (P_bd : ℝ) * Real.exp (14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1)))) :=
      Real.log_le_log (by positivity) h_comb
    have h_log_up : Real.log ((n_vars : ℝ) * (P_bd : ℝ) *
        Real.exp (14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1))) ≤
        C_up * (L : ℝ) * (M₁ : ℝ) := by
      have h1 : (n_vars : ℝ) * (P_bd : ℝ) ≤
          3 * (n_vars : ℝ) ^ 2 * (C₆ : ℝ) ^ (L * M₁ + 1) := by
        calc (n_vars : ℝ) * (P_bd : ℝ)
            ≤ (n_vars : ℝ) * (3 * (n_vars : ℝ) * (C₆ : ℝ) ^ (L * M₁ + 1)) := by gcongr
          _ = 3 * (n_vars : ℝ) ^ 2 * (C₆ : ℝ) ^ (L * M₁ + 1) := by ring
      have h_log_nP : Real.log ((n_vars : ℝ) * (P_bd : ℝ)) ≤
          Real.log 3 + 2 * Real.log (n_vars : ℝ) + Real.log ((C₆ : ℝ) ^ (L * M₁ + 1)) := by
        calc Real.log ((n_vars : ℝ) * (P_bd : ℝ))
            ≤ Real.log (3 * (n_vars : ℝ) ^ 2 * (C₆ : ℝ) ^ (L * M₁ + 1)) :=
              Real.log_le_log (by positivity) h1
          _ = Real.log 3 + 2 * Real.log (n_vars : ℝ) + Real.log ((C₆ : ℝ) ^ (L * M₁ + 1)) := by
              rw [Real.log_mul (by positivity) (by positivity),
                  Real.log_mul (by positivity) (by positivity), Real.log_pow]
              norm_cast
      have h3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hLM1 : (1 : ℝ) ≤ (L : ℝ) * (M₁ : ℝ) := by exact_mod_cast hLM₁_ge1
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have h_up1 : Real.log 3 + 2 * Real.log (n_vars : ℝ) + Real.log ((C₆ : ℝ) ^ (L * M₁ + 1)) ≤
          (7 + 4 * Real.log (4 * d + 1) + 2 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ) := by
        have h_nonneg : 0 ≤ Real.log (4 * d + 1) := by
          apply Real.log_nonneg; norm_cast; omega
        nlinarith [h_log_n, h_log_C6]
      rw [hCup_eq]
      linarith
    have h_log_lo : Real.log (((D₀ * D₁ : ℕ) : ℝ) *
        ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) / e0_norm) ≤
        C_lo * (L : ℝ) * (M₁ : ℝ) := by
      have hLM1 : (1 : ℝ) ≤ (L : ℝ) * (M₁ : ℝ) := by exact_mod_cast hLM₁_ge1
      have h_log_D : Real.log ((D₀ * D₁ : ℕ) : ℝ) ≤ Real.log (D₀ : ℝ) * 14 * (L : ℝ) * (M₁ : ℝ) := by
        have hD_eq : D₀ * D₁ = D₀ ^ (12 * (L * M₁) + 12) := by dsimp [D₁]; ring
        rw [hD_eq, Nat.cast_pow, Real.log_pow]
        have hD0_nonneg : 0 ≤ Real.log (D₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hD₀_pos)
        have h1 : ((12 * (L * M₁) + 12 : ℕ) : ℝ) ≤ 14 * (L : ℝ) * (M₁ : ℝ) := by
          have hL4 : 4 ≤ L := by
            rw [hL_eq]
            have h_d1 : 1 ≤ d := hd
            have h_n1 : 1 ≤ N := hN_pos
            calc 4 = 4 * 1 * 1 ^ 3 := by ring
              _ ≤ 4 * d * N ^ 3 := by gcongr
          have hM2 : 2 ≤ M₁ := by
            have h1 : 1 ≤ N ^ 2 := hM_pos
            omega
          have : 8 ≤ L * M₁ := by
            calc 8 = 4 * 2 := by norm_num
              _ ≤ L * M₁ := Nat.mul_le_mul hL4 hM2
          have h12 : 12 * (L * M₁) + 12 ≤ 14 * (L * M₁) := by omega
          have h12r : ((12 * (L * M₁) + 12 : ℕ) : ℝ) ≤ ((14 * (L * M₁) : ℕ) : ℝ) :=
            Nat.cast_le.mpr h12
          push_cast at h12r ⊢
          linarith
        calc ((12 * (L * M₁) + 12 : ℕ) : ℝ) * Real.log (D₀ : ℝ)
            ≤ (14 * (L : ℝ) * (M₁ : ℝ)) * Real.log (D₀ : ℝ) := by gcongr
          _ = Real.log (D₀ : ℝ) * 14 * (L : ℝ) * (M₁ : ℝ) := by ring
      have h_log_Bmat : Real.log ((Bmat : ℝ) ^ d) ≤
          (d : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7 +
            4 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ) := by
        rw [Real.log_pow]
        have hB_le : (Bmat : ℝ) ≤
            ((d * d * (B₀ + 1) + 1 : ℕ) : ℝ) * (3 * (n_vars : ℝ) ^ 2 * (C₆ : ℝ) ^ (2 * (L * M₁ + 1))) := by
          have h1 : B₁ ≤ 3 * n_vars ^ 2 * C₆ ^ (2 * (L * M₁ + 1)) := by
            dsimp [B₁]
            calc n_vars * P_bd * C₆ ^ (L * M₁ + 1)
                ≤ n_vars * (3 * n_vars * C₆ ^ (L * M₁ + 1)) * C₆ ^ (L * M₁ + 1) := by gcongr
              _ = 3 * n_vars ^ 2 * C₆ ^ (2 * (L * M₁ + 1)) := by
                  have hp : C₆ ^ (L * M₁ + 1) * C₆ ^ (L * M₁ + 1) = C₆ ^ (2 * (L * M₁ + 1)) := by
                    rw [← pow_add, ← two_mul]
                  calc n_vars * (3 * n_vars * C₆ ^ (L * M₁ + 1)) * C₆ ^ (L * M₁ + 1)
                      = 3 * n_vars ^ 2 * (C₆ ^ (L * M₁ + 1) * C₆ ^ (L * M₁ + 1)) := by ring
                    _ = 3 * n_vars ^ 2 * C₆ ^ (2 * (L * M₁ + 1)) := by rw [hp]
          have h2 : Bmat ≤ (d * d * (B₀ + 1) + 1) * (3 * n_vars ^ 2 * C₆ ^ (2 * (L * M₁ + 1))) := by
            dsimp [Bmat]
            refine max_le ?_ (Nat.mul_pos (Nat.succ_pos _)
              (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hn_vars_pos 2)) (pow_pos hC₆_pos _)))
            calc d * d * B₁ * B₀
                ≤ d * d * (B₀ + 1) * B₁ := by
                  have : B₁ * B₀ ≤ (B₀ + 1) * B₁ := by rw [mul_comm]; exact Nat.mul_le_mul_right B₁ (Nat.le_succ _)
                  calc d * d * B₁ * B₀ = d * d * (B₁ * B₀) := by ring
                    _ ≤ d * d * ((B₀ + 1) * B₁) := Nat.mul_le_mul_left _ this
                    _ = d * d * (B₀ + 1) * B₁ := by ring
              _ ≤ (d * d * (B₀ + 1) + 1) * B₁ := Nat.mul_le_mul_right B₁ (Nat.le_succ _)
              _ ≤ _ := Nat.mul_le_mul_left _ h1
          exact_mod_cast h2
        have hB_log : Real.log (Bmat : ℝ) ≤
            Real.log (d * d * (B₀ + 1) + 1) + Real.log 3 + 2 * Real.log (n_vars : ℝ) +
              2 * Real.log ((C₆ : ℝ) ^ (L * M₁ + 1)) := by
          calc Real.log (Bmat : ℝ)
              ≤ Real.log (((d * d * (B₀ + 1) + 1 : ℕ) : ℝ) *
                  (3 * (n_vars : ℝ) ^ 2 * (C₆ : ℝ) ^ (2 * (L * M₁ + 1)))) :=
                Real.log_le_log (by positivity) hB_le
            _ = Real.log (d * d * (B₀ + 1) + 1) + Real.log 3 + 2 * Real.log (n_vars : ℝ) +
                  2 * Real.log ((C₆ : ℝ) ^ (L * M₁ + 1)) := by
                rw [Real.log_mul (by positivity) (by positivity),
                    Real.log_mul (by positivity) (by positivity),
                    Real.log_mul (by positivity) (by positivity),
                    Real.log_pow, Real.log_pow, Real.log_pow]
                push_cast; ring
        have h3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h_nonneg1 : 0 ≤ Real.log (4 * d + 1) := Real.log_nonneg (by norm_cast; omega)
        have h_nonneg2 : 0 ≤ Real.log (d * d * (B₀ + 1) + 1) := Real.log_nonneg (by norm_cast; omega)
        have h_inner : Real.log (Bmat : ℝ) ≤
            (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7 +
              4 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ) := by
          have h_c1 : Real.log (d * d * (B₀ + 1) + 1) ≤ Real.log (d * d * (B₀ + 1) + 1) * (L : ℝ) * (M₁ : ℝ) := by
            calc Real.log (d * d * (B₀ + 1) + 1)
                = Real.log (d * d * (B₀ + 1) + 1) * 1 := (mul_one _).symm
              _ ≤ Real.log (d * d * (B₀ + 1) + 1) * ((L : ℝ) * (M₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_left hLM1 h_nonneg2
              _ = Real.log (d * d * (B₀ + 1) + 1) * (L : ℝ) * (M₁ : ℝ) := by ring
          have h_c2 : Real.log 3 ≤ 3 * (L : ℝ) * (M₁ : ℝ) := by
            calc Real.log 3 ≤ 3 := h3
              _ = 3 * 1 := (mul_one _).symm
              _ ≤ 3 * ((L : ℝ) * (M₁ : ℝ)) := mul_le_mul_of_nonneg_left hLM1 (by norm_num)
              _ = 3 * (L : ℝ) * (M₁ : ℝ) := by ring
          have h_c3 : 4 * Real.log (4 * d + 1) ≤ 4 * Real.log (4 * d + 1) * (L : ℝ) * (M₁ : ℝ) := by
            calc 4 * Real.log (4 * d + 1)
                = 4 * Real.log (4 * d + 1) * 1 := (mul_one _).symm
              _ ≤ 4 * Real.log (4 * d + 1) * ((L : ℝ) * (M₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_left hLM1 (by positivity)
              _ = 4 * Real.log (4 * d + 1) * (L : ℝ) * (M₁ : ℝ) := by ring
          linarith [hB_log, h_log_n, h_log_C6]
        calc (d : ℝ) * Real.log (Bmat : ℝ)
            ≤ (d : ℝ) * ((4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7 +
                4 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ)) := by gcongr
          _ = (d : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7 +
                4 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ) := by ring
      have h_log_const : Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm) ≤
          Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) * (L : ℝ) * (M₁ : ℝ) := by
        have h_pos_c : 0 < (d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm := by positivity
        have h_le1 : Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm) ≤
            Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) :=
          Real.log_le_log h_pos_c (by linarith)
        have h_nonneg_c : 0 ≤ Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) :=
          Real.log_nonneg (by linarith)
        calc Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm)
            ≤ Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) := h_le1
          _ = Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) * 1 := (mul_one _).symm
          _ ≤ Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) * ((L : ℝ) * (M₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left hLM1 h_nonneg_c
          _ = Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) * (L : ℝ) * (M₁ : ℝ) := by ring
      have h_split : Real.log (((D₀ * D₁ : ℕ) : ℝ) *
          ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) / e0_norm) =
          Real.log ((D₀ * D₁ : ℕ) : ℝ) + Real.log ((Bmat : ℝ) ^ d) +
          Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm) := by
        have h_eq : ((D₀ * D₁ : ℕ) : ℝ) * ((d : ℝ) * (d.factorial : ℝ) * (Bmat : ℝ) ^ d * Emax) /
            e0_norm =
            ((D₀ * D₁ : ℕ) : ℝ) * (Bmat : ℝ) ^ d *
              ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm) := by ring
        rw [h_eq, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity)]
      rw [h_split]
      have h_nonneg_1 : 0 ≤ Real.log (4 * d + 1) := Real.log_nonneg (by norm_cast; omega)
      have h_nonneg_2 : 0 ≤ Real.log (d * d * (B₀ + 1) + 1) := Real.log_nonneg (by norm_cast; omega)
      have h_nonneg_3 : 0 ≤ Real.log (C₆ : ℝ) := Real.log_nonneg (by exact_mod_cast hC₆_pos)
      rw [hClo_eq]
      have h_d1 : (d : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7 +
          4 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) * (L : ℝ) * (M₁ : ℝ) +
          Real.log (C₆ : ℝ) * (4 * d) * (L : ℝ) * (M₁ : ℝ) := by
        have h_d_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by norm_cast; omega
        have h_sum_nonneg : 0 ≤ 4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7 := by positivity
        have h_t1 : (d : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) ≤
            ((d + 1 : ℕ) : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) :=
          mul_le_mul_of_nonneg_right h_d_le h_sum_nonneg
        have h_t2 : (d : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) * (L : ℝ) * (M₁ : ℝ) ≤
            ((d + 1 : ℕ) : ℝ) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) * (L : ℝ) * (M₁ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_t1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        linarith
      push_cast at h_d1 ⊢
      have h_c6_extra : 0 ≤ Real.log (C₆ : ℝ) * 2 * (L : ℝ) * (M₁ : ℝ) := by positivity
      have h_d1_dist :
          (d : ℝ) * (4 * Real.log (4 * (d : ℝ) + 1) + Real.log ((d * d * (B₀ + 1) + 1 : ℕ) : ℝ) + 7 +
            4 * Real.log (C₆ : ℝ)) * (L : ℝ) * (M₁ : ℝ) =
          (d : ℝ) * (4 * Real.log (4 * (d : ℝ) + 1) + Real.log ((d * d * (B₀ + 1) + 1 : ℕ) : ℝ) + 7) * (L : ℝ) * (M₁ : ℝ) +
          Real.log (C₆ : ℝ) * (4 * (d : ℝ)) * (L : ℝ) * (M₁ : ℝ) := by ring
      push_cast at h_d1 h_d1_dist
      rw [h_d1_dist] at h_log_Bmat h_d1
      have h_Bmat_le : Real.log ((Bmat : ℝ) ^ d) ≤
          ((d : ℝ) + 1) * (4 * Real.log (4 * (d : ℝ) + 1) + Real.log ((d : ℝ) * (d : ℝ) * ((B₀ : ℝ) + 1) + 1) + 7) *
            (L : ℝ) * (M₁ : ℝ) + Real.log (C₆ : ℝ) * (4 * (d : ℝ)) * (L : ℝ) * (M₁ : ℝ) :=
        h_log_Bmat.trans h_d1
      rw [Nat.cast_mul] at h_log_D
      calc Real.log ((D₀ : ℝ) * (D₁ : ℝ)) + Real.log ((Bmat : ℝ) ^ d) +
              Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm)
          ≤ Real.log (D₀ : ℝ) * 14 * (L : ℝ) * (M₁ : ℝ) +
            (((d : ℝ) + 1) * (4 * Real.log (4 * (d : ℝ) + 1) + Real.log ((d : ℝ) * (d : ℝ) * ((B₀ : ℝ) + 1) + 1) + 7) *
              (L : ℝ) * (M₁ : ℝ) + Real.log (C₆ : ℝ) * (4 * (d : ℝ)) * (L : ℝ) * (M₁ : ℝ)) +
            Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) * (L : ℝ) * (M₁ : ℝ) :=
            add_le_add (add_le_add h_log_D h_Bmat_le) h_log_const
        _ ≤ Real.log (D₀ : ℝ) * 14 * (L : ℝ) * (M₁ : ℝ) +
            (((d : ℝ) + 1) * (4 * Real.log (4 * (d : ℝ) + 1) + Real.log ((d : ℝ) * (d : ℝ) * ((B₀ : ℝ) + 1) + 1) + 7) *
              (L : ℝ) * (M₁ : ℝ) + Real.log (C₆ : ℝ) * (4 * (d : ℝ)) * (L : ℝ) * (M₁ : ℝ)) +
            Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1) * (L : ℝ) * (M₁ : ℝ) +
            Real.log (C₆ : ℝ) * 2 * (L : ℝ) * (M₁ : ℝ) :=
            le_add_of_nonneg_right h_c6_extra
        _ = (Real.log (D₀ : ℝ) * 14 + Real.log (C₆ : ℝ) * (4 * (d : ℝ) + 2) +
              ((d : ℝ) + 1) * (4 * Real.log (4 * (d : ℝ) + 1) + Real.log ((d : ℝ) * (d : ℝ) * ((B₀ : ℝ) + 1) + 1) + 7) +
              Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / e0_norm + 1)) * (L : ℝ) * (M₁ : ℝ) := by
            ring
    have h_log_total : Real.log ((2 : ℝ) ^ (M₁ ^ 3)) ≤ (C_up + C_lo) * (L : ℝ) * (M₁ : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity)] at h_log_comb
      linarith
    calc (2 : ℝ) ^ (M₁ ^ 3) = Real.exp (Real.log ((2 : ℝ) ^ (M₁ ^ 3))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((C_up + C_lo) * (L : ℝ) * (M₁ : ℝ)) := Real.exp_le_exp.mpr h_log_total
  have h_log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_pow_log : ((M₁ ^ 3 : ℕ) : ℝ) * Real.log 2 ≤ (C_up + C_lo) * (L : ℝ) * (M₁ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h_2pow_le
    rwa [Real.log_pow, Real.log_exp] at h1
  have hM1_r_pos : 0 < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
  have hN_r_pos : 0 < (N : ℝ) := by exact_mod_cast hN_pos
  have hM_le_M1 : (N : ℝ) ^ 2 ≤ (M₁ : ℝ) := by
    have : N ^ 2 ≤ M₁ := hM_lt_M₁.le
    exact_mod_cast this
  have h_div_M1 : (M₁ : ℝ) ^ 2 * Real.log 2 ≤ (C_up + C_lo) * (L : ℝ) := by
    have h1 : (M₁ : ℝ) ^ 2 * Real.log 2 * (M₁ : ℝ) ≤ (C_up + C_lo) * (L : ℝ) * (M₁ : ℝ) := by
      calc (M₁ : ℝ) ^ 2 * Real.log 2 * (M₁ : ℝ)
          = ((M₁ ^ 3 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
        _ ≤ (C_up + C_lo) * (L : ℝ) * (M₁ : ℝ) := h_pow_log
    exact le_of_mul_le_mul_right h1 hM1_r_pos
  have h_div_N3 : (N : ℝ) * Real.log 2 ≤ 4 * (d : ℝ) * (C_up + C_lo) := by
    have hL_eq_r : (L : ℝ) = 4 * (d : ℝ) * (N : ℝ) ^ 3 := by rw [hL_eq]; push_cast; ring
    have h1 : (N : ℝ) ^ 4 * Real.log 2 ≤ (M₁ : ℝ) ^ 2 * Real.log 2 := by
      have : (N : ℝ) ^ 4 ≤ (M₁ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this h_log2.le
    have h2 : (N : ℝ) * Real.log 2 * (N : ℝ) ^ 3 ≤ 4 * (d : ℝ) * (C_up + C_lo) * (N : ℝ) ^ 3 := by
      calc (N : ℝ) * Real.log 2 * (N : ℝ) ^ 3
          = (N : ℝ) ^ 4 * Real.log 2 := by ring
        _ ≤ (C_up + C_lo) * (L : ℝ) := h1.trans h_div_M1
        _ = 4 * (d : ℝ) * (C_up + C_lo) * (N : ℝ) ^ 3 := by rw [hL_eq_r]; ring
    exact le_of_mul_le_mul_right h2 (pow_pos hN_r_pos 3)
  have h_contra : 4 * (d : ℝ) * (C_up + C_lo) < (N : ℝ) * Real.log 2 :=
    (div_lt_iff₀ h_log2).mp hN_gt
  linarith

private lemma six_exponentials_contradiction (x : Fin 2 → ℂ) (y : Fin 3 → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {K : IntermediateField ℚ ℂ} {d : ℕ} (hd : 0 < d) (e : Module.Basis (Fin d) ℚ K)
    (αK : Fin 2 → Fin 3 → K) (hαK : ∀ i j, (αK i j : ℂ) = Complex.exp (x i * y j))
    {D₀ B₀ : ℕ} (hD₀_pos : 0 < D₀)
    (h_one : HasIntCoords e D₀ B₀ 1)
    (h_α : ∀ i j, HasIntCoords e D₀ B₀ (αK i j))
    (h_basis : ∀ r s, HasIntCoords e D₀ B₀ (e r * e s)) : False := by
  let α : Fin 2 → Fin 3 → ℂ := fun i j => Complex.exp (x i * y j)
  let C₀ : ℕ := D₀ ^ 2 * (d * d * B₀ * B₀ + 1)
  let C₆ : ℕ := (d * d * B₀ + 1) ^ 5 * (C₀ + 1) ^ 6 * (B₀ + 1) ^ 6
  have hC₆_pos : 0 < C₆ := by positivity
  let Xn : ℝ := ‖x 0‖ + ‖x 1‖
  let Yn : ℝ := ‖y 0‖ + ‖y 1‖ + ‖y 2‖
  let Emax : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun s => ‖(e s : ℂ)‖)
  have he₀_ne : (e ⟨0, hd⟩ : ℂ) ≠ 0 := by
    intro h0
    have hK0 : e ⟨0, hd⟩ = 0 := Subtype.ext h0
    exact e.ne_zero ⟨0, hd⟩ hK0
  have he₀_pos : 0 < ‖(e ⟨0, hd⟩ : ℂ)‖ := norm_pos_iff.mpr he₀_ne
  have hEmax_pos : 0 < Emax :=
    lt_of_lt_of_le he₀_pos (Finset.le_sup' (fun s => ‖(e s : ℂ)‖) (Finset.mem_univ ⟨0, hd⟩))
  let C_up : ℝ := 7 + 4 * Real.log (4 * d + 1) + 2 * Real.log (C₆ : ℝ) +
    14 * Xn * (Yn + 1)
  let C_lo : ℝ := Real.log (D₀ : ℝ) * 14 + Real.log (C₆ : ℝ) * (4 * d + 2) +
    (d + 1) * (4 * Real.log (4 * d + 1) + Real.log (d * d * (B₀ + 1) + 1) + 7) +
    Real.log ((d : ℝ) * (d.factorial : ℝ) * Emax / ‖(e ⟨0, hd⟩ : ℂ)‖ + 1)
  obtain ⟨N, hN_pos, hN_gt⟩ : ∃ N : ℕ, 0 < N ∧ 4 * (d : ℝ) * (C_up + C_lo) / Real.log 2 < (N : ℝ) := by
    refine ⟨max (Nat.ceil (4 * (d : ℝ) * (C_up + C_lo) / Real.log 2) + 1) 1,
      Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_⟩
    have h1 := Nat.le_ceil (4 * (d : ℝ) * (C_up + C_lo) / Real.log 2)
    have h2 : (Nat.ceil (4 * (d : ℝ) * (C_up + C_lo) / Real.log 2) : ℝ) <
        ((Nat.ceil (4 * (d : ℝ) * (C_up + C_lo) / Real.log 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    have h3 : ((Nat.ceil (4 * (d : ℝ) * (C_up + C_lo) / Real.log 2) + 1 : ℕ) : ℝ) ≤
        ((max (Nat.ceil (4 * (d : ℝ) * (C_up + C_lo) / Real.log 2) + 1) 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    linarith
  let M : ℕ := N ^ 2
  let L : ℕ := 4 * d * N ^ 3
  have hM_pos : 0 < M := pow_pos hN_pos 2
  have hL_pos : 0 < L := by positivity
  -- Siegel matrix for `(m, r) ∈ Fin (M+1)^3 × Fin d` and `k ∈ Fin (L+1)^2`
  let IdxK := Fin (L + 1) × Fin (L + 1)
  let IdxM := (Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) × Fin d
  let n_vars : ℕ := Fintype.card IdxK
  let m_eqs : ℕ := Fintype.card IdxM
  have hn_vars : n_vars = (L + 1) ^ 2 := by simp [n_vars, IdxK, sq]
  have hm_eqs : m_eqs = (M + 1) ^ 3 * d := by simp [m_eqs, IdxM, pow_three, mul_assoc]
  have hm_pos : 0 < m_eqs := by rw [hm_eqs]; positivity
  have h2m_le_n : 2 * m_eqs ≤ n_vars := by
    rw [hm_eqs, hn_vars]
    have hM1 : M + 1 ≤ 2 * N ^ 2 := by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN_pos
      dsimp [M]; omega
    calc 2 * ((M + 1) ^ 3 * d)
        ≤ 2 * ((2 * N ^ 2) ^ 3 * d) := by
          gcongr
      _ = 16 * d * 1 * N ^ 6 := by ring
      _ ≤ 16 * d * d * N ^ 6 := by
          have : 1 ≤ d := hd
          gcongr
      _ = (4 * d * N ^ 3) ^ 2 := by ring
      _ ≤ (L + 1) ^ 2 := by
          dsimp [L]; gcongr; omega
  let prod6K : IdxK → Fin (M + 1) × Fin (M + 1) × Fin (M + 1) → K := fun k m =>
    ∏ i : Fin 2, ∏ j : Fin 3, (αK i j) ^ ((![k.1.val, k.2.val] i) * (![m.1.val, m.2.1.val, m.2.2.val] j))
  have h_prod6_coords : ∀ k m, HasIntCoords e (D₀ ^ (12 * (L * M) + 11)) (C₆ ^ (L * M + 1)) (prod6K k m) := by
    intro k m
    refine hasIntCoords_prod6 hD₀_pos h_one h_basis αK h_α _ _ (fun i => ?_) (fun j => ?_)
    · fin_cases i
      · exact Nat.lt_succ_iff.mp k.1.isLt
      · exact Nat.lt_succ_iff.mp k.2.isLt
    · fin_cases j
      · exact Nat.lt_succ_iff.mp m.1.isLt
      · exact Nat.lt_succ_iff.mp m.2.1.isLt
      · exact Nat.lt_succ_iff.mp m.2.2.isLt
  choose coef_mat hcoef_eq hcoef_bd using fun p : IdxK × (Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) =>
    h_prod6_coords p.1 p.2
  let eq_K := Fintype.equivFin IdxK
  let eq_M := Fintype.equivFin IdxM
  let A_mat : Fin m_eqs → Fin n_vars → ℤ := fun i j =>
    let mr := eq_M.symm i
    let k := eq_K.symm j
    coef_mat (k, mr.1) mr.2
  have hA_bd : ∀ i j, |A_mat i j| ≤ (C₆ ^ (L * M + 1) : ℤ) := fun i j =>
    hcoef_bd _ _
  obtain ⟨p_vec, hp_ne, hp_bd, hp_eq⟩ := siegel_lemma hm_pos h2m_le_n A_mat hA_bd
  let p : IdxK → ℤ := fun k => p_vec (eq_K k)
  have hp_nonzero : p ≠ 0 := by
    intro h0; apply hp_ne; ext j
    have := congrFun h0 (eq_K.symm j)
    simpa [p] using this
  let P_bd : ℕ := 2 * n_vars * C₆ ^ (L * M + 1) + 1
  have hp_bd' : ∀ k : IdxK, |p k| ≤ (P_bd : ℤ) := fun k => hp_bd (eq_K k)
  let freq : IdxK → ℂ := fun k => (k.1 : ℂ) * x 0 + (k.2 : ℂ) * x 1
  have hfreq_inj : Function.Injective freq := by
    intro k₁ k₂ heq
    have h_lin : ((k₁.1 : ℚ) - (k₂.1 : ℚ)) • x 0 + ((k₁.2 : ℚ) - (k₂.2 : ℚ)) • x 1 = 0 := by
      have h1 : (((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℤ) : ℂ) * x 0 +
          (((k₁.2 : ℤ) - (k₂.2 : ℤ) : ℤ) : ℂ) * x 1 = 0 := by
        dsimp [freq] at heq; push_cast; linear_combination heq
      simpa [Rat.smul_def] using h1
    have h_vec : ![((k₁.1 : ℚ) - (k₂.1 : ℚ)), ((k₁.2 : ℚ) - (k₂.2 : ℚ))] 0 • x 0 +
        ![((k₁.1 : ℚ) - (k₂.1 : ℚ)), ((k₁.2 : ℚ) - (k₂.2 : ℚ))] 1 • x 1 = 0 := h_lin
    have h_sum : ∑ i : Fin 2, ![((k₁.1 : ℚ) - (k₂.1 : ℚ)), ((k₁.2 : ℚ) - (k₂.2 : ℚ))] i • x i = 0 := by
      simpa [Fin.sum_univ_two] using h_vec
    have h_zero := Fintype.linearIndependent_iff.mp hx _ h_sum
    have h0 := h_zero 0
    have h1 := h_zero 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero,
      Nat.cast_inj] at h0 h1
    ext <;> simp [h0, h1]
  let F : ℂ → ℂ := fun z => ∑ k : IdxK, (p k : ℂ) * Complex.exp (freq k * z)
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun k _ => ?_
    exact (differentiable_const _).mul ((differentiable_const (freq k)).mul differentiable_id).cexp
  have hF_not_zero : ∃ z₀ : ℂ, F z₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    let S_freq : Finset ℂ := Finset.univ.image freq
    let c_freq : ℂ → ℂ := fun l =>
      ∑ k ∈ Finset.univ.filter (fun k => freq k = l), (p k : ℂ)
    have h_sum_eq : ∀ z, ∑ l ∈ S_freq, c_freq l * Complex.exp (l * z) = F z := by
      intro z
      dsimp [c_freq, S_freq, F]
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image freq) (g := freq)
        (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k))
        (fun k => (p k : ℂ) * Complex.exp (freq k * z))]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    have h_zero_c := linearIndependent_cexp S_freq c_freq (fun z => (h_sum_eq z).trans (h_all z))
    apply hp_nonzero
    ext k
    have hk_mem : freq k ∈ S_freq := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hck := h_zero_c (freq k) hk_mem
    have h_filt : Finset.univ.filter (fun k' => freq k' = freq k) = {k} := by
      ext k'; simp [hfreq_inj.eq_iff]
    dsimp [c_freq] at hck
    rw [h_filt, Finset.sum_singleton, Int.cast_eq_zero] at hck
    exact hck
  -- Vanishing on `0 ≤ m_j ≤ M`
  let pt : ℕ × ℕ × ℕ → ℂ := fun m => (m.1 : ℂ) * y 0 + (m.2.1 : ℂ) * y 1 + (m.2.2 : ℂ) * y 2
  have hpt_inj : Function.Injective pt := by
    intro m₁ m₂ heq
    have h_lin : ((m₁.1 : ℚ) - (m₂.1 : ℚ)) • y 0 + ((m₁.2.1 : ℚ) - (m₂.2.1 : ℚ)) • y 1 +
        ((m₁.2.2 : ℚ) - (m₂.2.2 : ℚ)) • y 2 = 0 := by
      have h1 : (((m₁.1 : ℤ) - (m₂.1 : ℤ) : ℤ) : ℂ) * y 0 +
          (((m₁.2.1 : ℤ) - (m₂.2.1 : ℤ) : ℤ) : ℂ) * y 1 +
          (((m₁.2.2 : ℤ) - (m₂.2.2 : ℤ) : ℤ) : ℂ) * y 2 = 0 := by
        dsimp [pt] at heq; push_cast; linear_combination heq
      simpa [Rat.smul_def] using h1
    let v : Fin 3 → ℚ := ![(m₁.1 : ℚ) - m₂.1, (m₁.2.1 : ℚ) - m₂.2.1, (m₁.2.2 : ℚ) - m₂.2.2]
    have h_sum : ∑ j : Fin 3, v j • y j = 0 := by
      simpa [Fin.sum_univ_three, v, add_assoc] using h_lin
    have h_zero := Fintype.linearIndependent_iff.mp hy _ h_sum
    have h0 := h_zero 0
    have h1 := h_zero 1
    have h2 := h_zero 2
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, sub_eq_zero, Nat.cast_inj] at h0 h1 h2
    ext <;> [exact h0; exact h1; exact h2]
  have hF_pt_K : ∀ m : ℕ × ℕ × ℕ,
      F (pt m) = ((∑ k : IdxK, (p k : ℚ) •
        (∏ i : Fin 2, ∏ j : Fin 3, (αK i j) ^ ((![k.1.val, k.2.val] i) * (![m.1, m.2.1, m.2.2] j))) : K) : ℂ) := by
    intro m
    dsimp [F]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_lhs_smul : (((p k : ℚ) • ∏ i : Fin 2, ∏ j : Fin 3,
        (αK i j) ^ ((![k.1.val, k.2.val] i) * (![m.1, m.2.1, m.2.2] j)) : K) : ℂ) =
        (p k : ℂ) * ∏ i : Fin 2, ∏ j : Fin 3,
          (α i j) ^ ((![k.1.val, k.2.val] i) * (![m.1, m.2.1, m.2.2] j)) := by
      rw [Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_prod]
      have h_q : ((algebraMap ℚ K (p k : ℚ) : K) : ℂ) = (p k : ℂ) := by
        change K.subtype ((algebraMap ℚ K) (p k : ℚ)) = _; simp
      rw [h_q]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [IntermediateField.coe_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [IntermediateField.coe_pow, hαK]
    rw [h_lhs_smul]
    congr 1
    have h_exp : Complex.exp (freq k * pt m) =
        ∏ i : Fin 2, ∏ j : Fin 3,
          (α i j) ^ ((![k.1.val, k.2.val] i) * (![m.1, m.2.1, m.2.2] j)) := by
      simp only [Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        α, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      dsimp [freq, pt]
      push_cast; ring
    exact h_exp
  have hF_vanish_M : ∀ m : Fin (M + 1) × Fin (M + 1) × Fin (M + 1),
      F (pt (m.1.val, m.2.1.val, m.2.2.val)) = 0 := by
    intro m
    rw [hF_pt_K]
    have hK_zero : (∑ k : IdxK, (p k : ℚ) • prod6K k m : K) = 0 := by
      have h_mul_D : ((D₀ ^ (12 * (L * M) + 11) : ℕ) : ℚ) •
          (∑ k : IdxK, (p k : ℚ) • prod6K k m : K) = 0 := by
        have h_ss : ∀ (q : ℚ) (g : Fin d → K), q • ∑ j, g j = ∑ j, q • g j := fun q g => by
          simp_rw [Algebra.smul_def, Finset.mul_sum]
        have h_ssK : ∀ (q : ℚ) (g : IdxK → K), q • ∑ j, g j = ∑ j, q • g j := fun q g => by
          simp_rw [Algebra.smul_def, Finset.mul_sum]
        rw [h_ssK]
        have h_each : ∀ k : IdxK, ((D₀ ^ (12 * (L * M) + 11) : ℕ) : ℚ) • ((p k : ℚ) • prod6K k m) =
            ∑ r : Fin d, ((p k * coef_mat (k, m) r : ℤ) : ℚ) • e r := fun k => by
          rw [smul_comm, hcoef_eq (k, m), h_ss]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [smul_smul]; push_cast; rfl
        simp_rw [h_each]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [← Finset.sum_smul]
        have hr := hp_eq (eq_M (m, r))
        have hr' : ∑ k : IdxK, coef_mat (k, m) r * p k = 0 := by
          let g : Fin n_vars → ℤ := fun j => coef_mat (eq_K.symm j, m) r * p_vec j
          calc ∑ k : IdxK, coef_mat (k, m) r * p k
              = ∑ k : IdxK, g (eq_K k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp [g, p]; rw [eq_K.symm_apply_apply]
            _ = ∑ j : Fin n_vars, g j := Equiv.sum_comp eq_K g
            _ = 0 := by
                have hr0 : ∑ j : Fin n_vars, A_mat (eq_M (m, r)) j * p_vec j = 0 := hr
                simpa [A_mat, g, eq_M.symm_apply_apply] using hr0
        have hr'' : ∑ k : IdxK, ((p k * coef_mat (k, m) r : ℤ) : ℚ) = 0 := by
          have : ∑ k : IdxK, p k * coef_mat (k, m) r = 0 := by
            simpa [mul_comm] using hr'
          exact_mod_cast this
        rw [hr'', zero_smul]
      have hD_ne : ((D₀ ^ (12 * (L * M) + 11) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_pos hD₀_pos _).ne'
      rw [Algebra.smul_def, mul_eq_zero] at h_mul_D
      exact h_mul_D.resolve_left (fun h => hD_ne ((map_eq_zero (algebraMap ℚ K)).mp h))
    simpa [prod6K] using congrArg (fun z : K => (z : ℂ)) hK_zero
  -- F cannot vanish on all `ℕ × ℕ × ℕ`
  have hF_not_all : ∃ M' : ℕ, ∃ m : Fin (M' + 1) × Fin (M' + 1) × Fin (M' + 1),
      F (pt (m.1.val, m.2.1.val, m.2.2.val)) ≠ 0 :=
    aux_poly_not_all_zeros p hp_bd' (by dsimp [P_bd]; positivity) x y hpt_inj hF_diff hF_not_zero
  -- Pick minimal M₁ where F does not vanish
  classical
  obtain ⟨M₁, hM₁_spec, hM₁_min⟩ : ∃ M₁ : ℕ,
      (∃ m : Fin (M₁ + 1) × Fin (M₁ + 1) × Fin (M₁ + 1),
        F (pt (m.1.val, m.2.1.val, m.2.2.val)) ≠ 0) ∧
      (∀ k < M₁, ¬ ∃ m : Fin (k + 1) × Fin (k + 1) × Fin (k + 1),
        F (pt (m.1.val, m.2.1.val, m.2.2.val)) ≠ 0) :=
    ⟨Nat.find hF_not_all, Nat.find_spec hF_not_all, fun _ hk => Nat.find_min hF_not_all hk⟩
  have hM_lt_M₁ : M < M₁ := by
    by_contra h_le
    push Not at h_le
    obtain ⟨m, hm⟩ := hM₁_spec
    have hm' : F (pt (m.1.val, m.2.1.val, m.2.2.val)) = 0 := by
      let mM : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) :=
        (⟨m.1.val, Nat.lt_of_lt_of_le m.1.isLt (Nat.succ_le_succ h_le)⟩,
         ⟨m.2.1.val, Nat.lt_of_lt_of_le m.2.1.isLt (Nat.succ_le_succ h_le)⟩,
         ⟨m.2.2.val, Nat.lt_of_lt_of_le m.2.2.isLt (Nat.succ_le_succ h_le)⟩)
      exact hF_vanish_M mM
    exact hm hm'
  have hM₁_pos : 0 < M₁ := Nat.lt_of_le_of_lt (Nat.zero_le M) hM_lt_M₁
  obtain ⟨m₁, hm₁_ne⟩ := hM₁_spec
  let ξ : ℂ := pt (m₁.1.val, m₁.2.1.val, m₁.2.2.val)
  -- Vanishing on `W = {pt m | m ∈ Fin M₁ × Fin M₁ × Fin M₁}`
  let W : Finset ℂ := Finset.univ.image
    (fun m : Fin M₁ × Fin M₁ × Fin M₁ => pt (m.1.val, m.2.1.val, m.2.2.val))
  have hW_card : W.card = M₁ ^ 3 := by
    rw [Finset.card_image_of_injective]
    · simp; ring
    · intro a b hab
      have h1 := hpt_inj hab
      rcases a with ⟨a1, a2, a3⟩
      rcases b with ⟨b1, b2, b3⟩
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext (Fin.ext h1.1) (Prod.ext (Fin.ext h1.2.1) (Fin.ext h1.2.2))
  have hW_zeros : ∀ w ∈ W, F w = 0 := by
    rintro w hw
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
    have hm_lt : M₁ - 1 < M₁ := Nat.sub_lt hM₁_pos Nat.one_pos
    have h_van := hM₁_min (M₁ - 1) hm_lt
    push Not at h_van
    have h_eq_succ : (M₁ - 1) + 1 = M₁ := Nat.sub_add_cancel hM₁_pos
    let m' : Fin ((M₁ - 1) + 1) × Fin ((M₁ - 1) + 1) × Fin ((M₁ - 1) + 1) :=
      (⟨m.1.val, Nat.lt_of_lt_of_eq m.1.isLt h_eq_succ.symm⟩,
       ⟨m.2.1.val, Nat.lt_of_lt_of_eq m.2.1.isLt h_eq_succ.symm⟩,
       ⟨m.2.2.val, Nat.lt_of_lt_of_eq m.2.2.isLt h_eq_succ.symm⟩)
    exact h_van m'
  -- Upper bound on `‖F ξ‖`
  let r : ℝ := (M₁ : ℝ) * Yn + 1
  have hr : 0 < r := by positivity
  have h_pt_norm : ∀ a b c : ℕ, a ≤ M₁ → b ≤ M₁ → c ≤ M₁ → ‖pt (a, b, c)‖ ≤ (M₁ : ℝ) * Yn := by
    intro a b c ha hb hc
    have ha' : (a : ℝ) ≤ M₁ := Nat.cast_le.mpr ha
    have hb' : (b : ℝ) ≤ M₁ := Nat.cast_le.mpr hb
    have hc' : (c : ℝ) ≤ M₁ := Nat.cast_le.mpr hc
    dsimp [pt, Yn]
    calc ‖(a : ℂ) * y 0 + (b : ℂ) * y 1 + (c : ℂ) * y 2‖
        ≤ ‖(a : ℂ) * y 0‖ + ‖(b : ℂ) * y 1‖ + ‖(c : ℂ) * y 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl ‖(c : ℂ) * y 2‖))
      _ = (a : ℝ) * ‖y 0‖ + (b : ℝ) * ‖y 1‖ + (c : ℝ) * ‖y 2‖ := by
          simp only [norm_mul, Complex.norm_natCast]
      _ ≤ (M₁ : ℝ) * ‖y 0‖ + (M₁ : ℝ) * ‖y 1‖ + (M₁ : ℝ) * ‖y 2‖ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha' (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
      _ = (M₁ : ℝ) * (‖y 0‖ + ‖y 1‖ + ‖y 2‖) := by ring
  have hξ_norm : ‖ξ‖ ≤ (M₁ : ℝ) * Yn :=
    h_pt_norm m₁.1.val m₁.2.1.val m₁.2.2.val
      (Nat.lt_succ_iff.mp m₁.1.isLt) (Nat.lt_succ_iff.mp m₁.2.1.isLt) (Nat.lt_succ_iff.mp m₁.2.2.isLt)
  have hW_bd : ∀ w ∈ W, ‖w - ξ‖ ≤ 2 * r := by
    rintro w hw
    rcases Finset.mem_image.mp hw with ⟨m, _, hmw⟩
    rw [← hmw]
    have hw_norm := h_pt_norm m.1.val m.2.1.val m.2.2.val
      m.1.isLt.le m.2.1.isLt.le m.2.2.isLt.le
    have h1 := norm_sub_le (pt (m.1.val, m.2.1.val, m.2.2.val)) ξ
    have h2 : (M₁ : ℝ) * Yn + (M₁ : ℝ) * Yn ≤ 2 * ((M₁ : ℝ) * Yn + 1) := by linarith
    exact h1.trans ((add_le_add hw_norm hξ_norm).trans h2)
  have h_upper : ‖F ξ‖ ≤ (1 / 2 : ℝ) ^ (M₁ ^ 3) *
      ((n_vars : ℝ) * (P_bd : ℝ) * Real.exp (14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1))) := by
    have hR_bd : ∀ z ∈ sphere ξ (6 * r), ‖z‖ ≤ 7 * (M₁ : ℝ) * (Yn + 1) := fun z hz => by
      have h1 : ‖z - ξ‖ = 6 * r := mem_sphere_iff_norm.mp hz
      have hM1_r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
      calc ‖z‖ = ‖(z - ξ) + ξ‖ := by ring_nf
        _ ≤ ‖z - ξ‖ + ‖ξ‖ := norm_add_le _ _
        _ ≤ 6 * r + (M₁ : ℝ) * Yn := add_le_add h1.le hξ_norm
        _ = 7 * (M₁ : ℝ) * Yn + 6 := by dsimp [r]; ring
        _ ≤ 7 * (M₁ : ℝ) * Yn + 7 * (M₁ : ℝ) := by linarith
        _ = 7 * (M₁ : ℝ) * (Yn + 1) := by ring
    rw [← hW_card]
    have hub := aux_poly_upper_bound p hp_bd' x W ξ hr hF_diff hW_zeros hW_bd hR_bd
    have hexp_eq : 2 * (L : ℝ) * (‖x 0‖ + ‖x 1‖) * (7 * (M₁ : ℝ) * (Yn + 1)) =
        14 * (L : ℝ) * (M₁ : ℝ) * Xn * (Yn + 1) := by dsimp [Xn]; ring
    rw [hexp_eq, ← hn_vars] at hub
    exact hub
  -- Lower bound on `‖F ξ‖`
  let y_K : K := ∑ k : IdxK, (p k : ℚ) •
    (∏ i : Fin 2, ∏ j : Fin 3, (αK i j) ^ ((![k.1.val, k.2.val] i) * (![m₁.1.val, m₁.2.1.val, m₁.2.2.val] j)))
  have hy_K_eq : (y_K : ℂ) = F ξ := (hF_pt_K (m₁.1.val, m₁.2.1.val, m₁.2.2.val)).symm
  have hy_K_ne : y_K ≠ 0 := by
    intro h0
    apply hm₁_ne
    rw [← hy_K_eq, h0]; rfl
  have hy_K_coords : HasIntCoords e (D₀ ^ (12 * (L * M₁) + 11))
      (n_vars * P_bd * C₆ ^ (L * M₁ + 1)) y_K := by
    refine hasIntCoords_sum p hp_bd' _ fun k => ?_
    refine hasIntCoords_prod6 hD₀_pos h_one h_basis αK h_α _ _ (fun i => ?_) (fun j => ?_)
    · fin_cases i
      · exact Nat.lt_succ_iff.mp k.1.isLt
      · exact Nat.lt_succ_iff.mp k.2.isLt
    · fin_cases j
      · exact Nat.lt_succ_iff.mp m₁.1.isLt
      · exact Nat.lt_succ_iff.mp m₁.2.1.isLt
      · exact Nat.lt_succ_iff.mp m₁.2.2.isLt
  have h_liouville := liouville_lower_bound hd e hD₀_pos (pow_pos hD₀_pos _) h_basis hy_K_ne hy_K_coords
  rw [hy_K_eq] at h_liouville
  have hP_bd_nat : P_bd ≤ 3 * n_vars * C₆ ^ (L * M₁ + 1) := by
    have h1 : 1 ≤ n_vars * C₆ ^ (L * M₁ + 1) :=
      Nat.mul_pos (by rw [hn_vars]; positivity) (pow_pos hC₆_pos _)
    have hLM_le : L * M + 1 ≤ L * M₁ + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left L hM_lt_M₁.le) 1
    have hCpow : C₆ ^ (L * M + 1) ≤ C₆ ^ (L * M₁ + 1) := Nat.pow_le_pow_right hC₆_pos hLM_le
    dsimp [P_bd]
    calc 2 * n_vars * C₆ ^ (L * M + 1) + 1
        ≤ 2 * (n_vars * C₆ ^ (L * M₁ + 1)) + n_vars * C₆ ^ (L * M₁ + 1) :=
          Nat.add_le_add (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n_vars hCpow)) h1
      _ = 3 * n_vars * C₆ ^ (L * M₁ + 1) := by
          rw [← Nat.succ_mul 2, ← Nat.mul_assoc 3]
  have hP_bd_le : (P_bd : ℝ) ≤ 3 * (n_vars : ℝ) * (C₆ : ℝ) ^ (L * M₁ + 1) := by
    exact_mod_cast hP_bd_nat
  exact six_exponentials_log_contradiction hd hN_pos hM₁_pos hM_lt_M₁ rfl hL_pos hM_pos
    hD₀_pos hC₆_pos (by rw [hn_vars]; positivity) (by dsimp [P_bd]; positivity)
    he₀_pos hEmax_pos rfl rfl hN_gt hn_vars
    hP_bd_le hP_bd_nat h_upper h_liouville

/-- **Six Exponentials Theorem**: if `x : Fin 2 → ℂ` are linearly independent over `ℚ` and
`y : Fin 3 → ℂ` are linearly independent over `ℚ`, then at least one of the six numbers
`Complex.exp (x i * y j)` (`i : Fin 2`, `j : Fin 3`) is transcendental over `ℚ`. -/
theorem six_exponentials (x : Fin 2 → ℂ) (y : Fin 3 → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ i : Fin 2, ∃ j : Fin 3, Transcendental ℚ (Complex.exp (x i * y j)) := by
  by_contra h_neg
  push Not at h_neg
  have h_isAlg : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j)) := h_neg
  let α : Fin 2 → Fin 3 → ℂ := fun i j => Complex.exp (x i * y j)
  let S : Set ℂ := Set.range (fun p : Fin 2 × Fin 3 => α p.1 p.2)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hS_int : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z ⟨⟨i, j⟩, rfl⟩
    exact (h_isAlg i j).isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS_int
  let d : ℕ := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  let e : Module.Basis (Fin d) ℚ K := Module.finBasis ℚ K
  let αK : Fin 2 → Fin 3 → K := fun i j =>
    ⟨α i j, IntermediateField.subset_adjoin ℚ S ⟨(i, j), rfl⟩⟩
  obtain ⟨D_one, B_one, hD_one_pos, h_one_raw⟩ := hasIntCoords_of_eq e (1 : K)
  choose D_α B_α hD_α_pos h_α_raw using fun p : Fin 2 × Fin 3 => hasIntCoords_of_eq e (αK p.1 p.2)
  choose D_mul B_mul hD_mul_pos h_mul_raw using fun q : Fin d × Fin d =>
    hasIntCoords_of_eq e (e q.1 * e q.2)
  let D₀ : ℕ := D_one * (∏ p : Fin 2 × Fin 3, D_α p) * (∏ q : Fin d × Fin d, D_mul q)
  have hD₀_pos : 0 < D₀ := by
    refine Nat.mul_pos (Nat.mul_pos hD_one_pos ?_) ?_
    · exact Finset.prod_pos fun p _ => hD_α_pos p
    · exact Finset.prod_pos fun q _ => hD_mul_pos q
  let K_one : ℕ := (∏ p : Fin 2 × Fin 3, D_α p) * (∏ q : Fin d × Fin d, D_mul q)
  let K_α : Fin 2 × Fin 3 → ℕ := fun p =>
    D_one * (∏ p' ∈ Finset.univ.erase p, D_α p') * (∏ q : Fin d × Fin d, D_mul q)
  let K_mul : Fin d × Fin d → ℕ := fun q =>
    D_one * (∏ p : Fin 2 × Fin 3, D_α p) * (∏ q' ∈ Finset.univ.erase q, D_mul q')
  let B₀ : ℕ := max (B_one * K_one)
    (max (Finset.univ.sup fun p => B_α p * K_α p)
         (Finset.univ.sup fun q => B_mul q * K_mul q))
  have h_one : HasIntCoords e D₀ B₀ (1 : K) := by
    have h1 := hasIntCoords_pad h_one_raw K_one
    have hD1 : D_one * K_one = D₀ := by dsimp [D₀, K_one]; ring
    rw [hD1] at h1
    exact hasIntCoords_mono_B h1 (le_max_left _ _)
  have h_α : ∀ i j, HasIntCoords e D₀ B₀ (αK i j) := fun i j => by
    have h1 := hasIntCoords_pad (h_α_raw (i, j)) (K_α (i, j))
    have hD1 : D_α (i, j) * K_α (i, j) = D₀ := by
      dsimp [D₀, K_α]
      rw [← Finset.mul_prod_erase Finset.univ D_α (Finset.mem_univ (i, j))]
      ring
    rw [hD1] at h1
    refine hasIntCoords_mono_B h1 ?_
    exact (Finset.le_sup (f := fun p => B_α p * K_α p) (Finset.mem_univ (i, j))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have h_basis : ∀ r s, HasIntCoords e D₀ B₀ (e r * e s) := fun r s => by
    have h1 := hasIntCoords_pad (h_mul_raw (r, s)) (K_mul (r, s))
    have hD1 : D_mul (r, s) * K_mul (r, s) = D₀ := by
      dsimp [D₀, K_mul]
      rw [← Finset.mul_prod_erase Finset.univ D_mul (Finset.mem_univ (r, s))]
      ring
    rw [hD1] at h1
    refine hasIntCoords_mono_B h1 ?_
    exact (Finset.le_sup (f := fun q => B_mul q * K_mul q) (Finset.mem_univ (r, s))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  exact six_exponentials_contradiction x y hx hy hd e αK (fun _ _ => rfl) hD₀_pos h_one h_α h_basis

/-- **Six Exponentials Theorem** (5-variable form): if `x₁, x₂ ∈ ℂ` are linearly independent over
`ℚ` and `y₁, y₂, y₃ ∈ ℂ` are linearly independent over `ℚ`, then at least one of
`exp(x₁ y₁), exp(x₁ y₂), exp(x₁ y₃), exp(x₂ y₁), exp(x₂ y₂), exp(x₂ y₃)` is transcendental over
`ℚ`. -/
theorem six_exponentials' (x₁ x₂ y₁ y₂ y₃ : ℂ)
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hy : LinearIndependent ℚ ![y₁, y₂, y₃]) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨
    Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
    Transcendental ℚ (Complex.exp (x₁ * y₃)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y₃)) := by
  obtain ⟨i, j, h⟩ := six_exponentials ![x₁, x₂] ![y₁, y₂, y₃] hx hy
  fin_cases i <;> fin_cases j <;> simp_all

end MainTheorem

end

end SixExponentials
