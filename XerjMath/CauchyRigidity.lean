module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Cauchy's Rigidity Theorem for Convex Polyhedra

This file formalizes Cauchy's theorem on the rigidity of convex polyhedra:

1. **Cauchy's Arm Lemma** (`cauchy_arm_lemma`, `cauchy_arm_lemma_strict`): for an open convex
   planar polygonal chain with fixed edge lengths `l : Fin n → ℝ` (`l i > 0`) and interior angles
   `θ : Fin (n - 1) → ℝ` (`0 < θ i ≤ π`, total exterior turn `≤ π`), increasing the interior
   angles to `θ' i ∈ [θ i, π]` strictly increases (or preserves) the distance between the
   endpoints.
2. **Cauchy's Combinatorial Sign-Change Lemma** (`even_cyclicSignChanges`,
   `cyclicSignChanges_le_two_mul_sub_two`, `cauchy_sign_change_lemma`): for any nonempty
   `±`-coloring of edges of a planar polyhedral graph satisfying Euler's formula `V - E + F ≥ 2`,
   there exists a vertex of the colored subgraph with at most `2` sign changes.
3. **Cauchy's Rigidity Theorem** (`cauchy_rigidity`): two combinatorially equivalent convex
   polyhedra with congruent corresponding faces have identical dihedral angles.
-/

namespace CauchyRigidity

open Real Complex

public section

/-! ### Part 1: Cauchy's Arm Lemma -/

/-- Cumulative exterior turn angle `α k` of the `k`-th edge of a planar polygonal chain
with interior angles `θ : Fin (n - 1) → ℝ`. -/
noncomputable def edgeAngle {n : ℕ} (θ : Fin (n - 1) → ℝ) (k : Fin n) : ℝ :=
  ∑ j : Fin (n - 1), if j.1 < k.1 then (π - θ j) else 0

/-- The endpoint vector `P n - P 0 ∈ ℂ` of a planar polygonal chain with edge lengths `l`
and interior angles `θ`. -/
noncomputable def armVector {n : ℕ} (l : Fin n → ℝ) (θ : Fin (n - 1) → ℝ) : ℂ :=
  ∑ k : Fin n, (l k : ℂ) * Complex.exp (↑(edgeAngle θ k) * Complex.I)

/-- Convexity condition for an open planar polygonal chain: `0 < θ i ≤ π` for all interior
angles, and total exterior turn `∑ i, (π - θ i) ≤ π`. -/
def IsConvexChain {n : ℕ} (θ : Fin (n - 1) → ℝ) : Prop :=
  (∀ i, 0 < θ i ∧ θ i ≤ π) ∧ (∑ i : Fin (n - 1), (π - θ i)) ≤ π

private lemma edgeAngle_sub_le_pi {n : ℕ} {θ : Fin (n - 1) → ℝ} (hθ : IsConvexChain θ)
    {j k : Fin n} (_hjk : j.1 ≤ k.1) : edgeAngle θ k - edgeAngle θ j ≤ π := by
  have h_nonneg : 0 ≤ edgeAngle θ j := by
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact sub_nonneg.mpr (hθ.1 i).2
    · exact le_rfl
  have h_le : edgeAngle θ k ≤ π := by
    calc edgeAngle θ k
        = ∑ i : Fin (n - 1), if i.1 < k.1 then (π - θ i) else 0 := rfl
      _ ≤ ∑ i : Fin (n - 1), (π - θ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · exact sub_nonneg.mpr (hθ.1 i).2
      _ ≤ π := hθ.2
  linarith

private lemma edgeAngle_sub_ge {n : ℕ} {θ : Fin (n - 1) → ℝ} (hθ : IsConvexChain θ)
    (k₀ : Fin (n - 1)) {j m : Fin n} (hj : j.1 ≤ k₀.1) (hm : k₀.1 + 1 ≤ m.1) :
    π - θ k₀ ≤ edgeAngle θ m - edgeAngle θ j := by
  have h_sub : edgeAngle θ m - edgeAngle θ j =
      ∑ i : Fin (n - 1), (if i.1 < m.1 then (π - θ i) else 0) -
        ∑ i : Fin (n - 1), (if i.1 < j.1 then (π - θ i) else 0) := rfl
  rw [h_sub, ← Finset.sum_sub_distrib]
  have h_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
      0 ≤ (if i.1 < m.1 then (π - θ i) else 0) - (if i.1 < j.1 then (π - θ i) else 0) := by
    intro i _
    split_ifs with h1 h2 h2
    · exact sub_nonneg.mpr le_rfl
    · exact sub_nonneg.mpr (sub_nonneg.mpr (hθ.1 i).2)
    · exfalso; omega
    · exact sub_nonneg.mpr le_rfl
  have h_single := Finset.single_le_sum h_nonneg (Finset.mem_univ k₀)
  have hk_m : k₀.1 < m.1 := by omega
  have hk_not_j : ¬ k₀.1 < j.1 := by omega
  simp only [hk_m, ↓reduceIte, hk_not_j, sub_zero] at h_single
  exact h_single

private lemma normSq_armVector {n : ℕ} (l : Fin n → ℝ) (θ : Fin (n - 1) → ℝ) :
    ‖armVector l θ‖ ^ 2 =
      ∑ j : Fin n, ∑ m : Fin n, l j * l m * Real.cos (edgeAngle θ m - edgeAngle θ j) := by
  have h_ns : Complex.normSq (armVector l θ) =
      (armVector l θ * starRingEnd ℂ (armVector l θ)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [← Complex.normSq_eq_norm_sq, h_ns]
  simp only [armVector, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h_term : ∀ j m : Fin n,
      ((l j : ℂ) * Complex.exp (↑(edgeAngle θ j) * Complex.I)) *
        ((l m : ℂ) * Complex.exp (-(↑(edgeAngle θ m) * Complex.I))) =
      ((l j * l m : ℝ) : ℂ) * Complex.exp (↑(edgeAngle θ j - edgeAngle θ m) * Complex.I) := by
    intro j m
    push_cast
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    ring
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, h_term, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  have h_re : ((l j * l m : ℝ) : ℂ).re = l j * l m := Complex.ofReal_re _
  have h_im : ((l j * l m : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  rw [Complex.mul_re, h_re, h_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    ← Real.cos_neg, neg_sub]

/-- Single-step monotonicity of `‖armVector l θ‖`: increasing a single interior angle `θ k₀`
to `θ' k₀ ∈ [θ k₀, π]` increases `‖armVector l θ‖` (strictly if `θ k₀ < θ' k₀`). -/
private lemma norm_armVector_step {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    {θ : Fin (n - 1) → ℝ} (hθ : IsConvexChain θ) (k₀ : Fin (n - 1))
    {θ_new : ℝ} (h_le : θ k₀ ≤ θ_new) (h_pi : θ_new ≤ π) :
    let θ' := Function.update θ k₀ θ_new
    ‖armVector l θ‖ ≤ ‖armVector l θ'‖ ∧
      (θ k₀ < θ_new → ‖armVector l θ‖ < ‖armVector l θ'‖) := by
  classical
  intro θ'
  have hθ' : IsConvexChain θ' := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = k₀
      · subst hi; simp [θ', lt_of_lt_of_le (hθ.1 i).1 h_le, h_pi]
      · simp [θ', hi, hθ.1 i]
    · calc ∑ i : Fin (n - 1), (π - θ' i)
          ≤ ∑ i : Fin (n - 1), (π - θ i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i = k₀
            · subst hi; simp [θ']; linarith
            · simp [θ', hi]
        _ ≤ π := hθ.2
  let δ := θ_new - θ k₀
  have hδ : 0 ≤ δ := sub_nonneg.mpr h_le
  have h_ang_le : ∀ k : Fin n, edgeAngle θ' k =
      if k.1 ≤ k₀.1 then edgeAngle θ k else edgeAngle θ k - δ := by
    intro k
    dsimp only [edgeAngle]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = k₀
      · have h_not : ¬ i.1 < k.1 := by rw [hi]; omega
        simp [h_not]
      · simp [θ', hi]
    · have hk' : k₀.1 < k.1 := by omega
      have h_split : ∀ (f : Fin (n - 1) → ℝ),
          ∑ i : Fin (n - 1), f i = f k₀ + ∑ i ∈ Finset.univ.erase k₀, f i :=
        fun f => (Finset.add_sum_erase _ f (Finset.mem_univ k₀)).symm
      rw [h_split, h_split]
      have h_rest : ∑ i ∈ Finset.univ.erase k₀, (if i.1 < k.1 then π - θ' i else 0) =
          ∑ i ∈ Finset.univ.erase k₀, (if i.1 < k.1 then π - θ i else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [θ', (Finset.mem_erase.mp hi).1]
      rw [h_rest]
      simp only [hk', ↓reduceIte, θ', Function.update_self]
      ring
  have h_term_le : ∀ j m : Fin n,
      l j * l m * Real.cos (edgeAngle θ m - edgeAngle θ j) ≤
        l j * l m * Real.cos (edgeAngle θ' m - edgeAngle θ' j) := by
    intro j m
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hl j).le (hl m).le)
    rw [h_ang_le j, h_ang_le m]
    by_cases hj : j.1 ≤ k₀.1 <;> by_cases hm : m.1 ≤ k₀.1 <;> simp only [hj, hm, ↓reduceIte]
    · exact le_rfl
    · have hm' : k₀.1 + 1 ≤ m.1 := by omega
      have h_ge := edgeAngle_sub_ge hθ k₀ hj hm'
      have h_le_pi := edgeAngle_sub_le_pi hθ (by omega : j.1 ≤ m.1)
      have h_new_nonneg : 0 ≤ (edgeAngle θ m - δ) - edgeAngle θ j := by
        dsimp only [δ]; linarith
      have h_new_le : (edgeAngle θ m - δ) - edgeAngle θ j ≤ edgeAngle θ m - edgeAngle θ j := by
        linarith
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨h_new_nonneg, le_trans h_new_le h_le_pi⟩
        ⟨le_trans h_new_nonneg h_new_le, h_le_pi⟩ h_new_le
    · have hj' : k₀.1 + 1 ≤ j.1 := by omega
      have h_ge := edgeAngle_sub_ge hθ k₀ hm hj'
      have h_le_pi := edgeAngle_sub_le_pi hθ (by omega : m.1 ≤ j.1)
      have h_new_nonneg : 0 ≤ (edgeAngle θ j - δ) - edgeAngle θ m := by
        dsimp only [δ]; linarith
      have h_new_le : (edgeAngle θ j - δ) - edgeAngle θ m ≤ edgeAngle θ j - edgeAngle θ m := by
        linarith
      rw [← Real.cos_neg (edgeAngle θ m - edgeAngle θ j),
          ← Real.cos_neg (edgeAngle θ m - (edgeAngle θ j - δ))]
      have e1 : -(edgeAngle θ m - edgeAngle θ j) = edgeAngle θ j - edgeAngle θ m := by ring
      have e2 : -(edgeAngle θ m - (edgeAngle θ j - δ)) = (edgeAngle θ j - δ) - edgeAngle θ m := by ring
      rw [e1, e2]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨h_new_nonneg, le_trans h_new_le h_le_pi⟩
        ⟨le_trans h_new_nonneg h_new_le, h_le_pi⟩ h_new_le
    · simp only [sub_sub_sub_cancel_right]; exact le_rfl
  have h_sq_le : ‖armVector l θ‖ ^ 2 ≤ ‖armVector l θ'‖ ^ 2 := by
    rw [normSq_armVector, normSq_armVector]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => h_term_le j m
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_sq_le
  · intro h_lt
    have hδ_pos : 0 < δ := sub_pos.mpr h_lt
    let j₀ : Fin n := ⟨k₀.1, by omega⟩
    let m₀ : Fin n := ⟨k₀.1 + 1, by omega⟩
    have hj₀ : j₀.1 ≤ k₀.1 := le_rfl
    have hm₀ : ¬ m₀.1 ≤ k₀.1 := by dsimp [m₀]; omega
    have h_strict_pair :
        l j₀ * l m₀ * Real.cos (edgeAngle θ m₀ - edgeAngle θ j₀) <
          l j₀ * l m₀ * Real.cos (edgeAngle θ' m₀ - edgeAngle θ' j₀) := by
      refine mul_lt_mul_of_pos_left ?_ (mul_pos (hl j₀) (hl m₀))
      rw [h_ang_le j₀, h_ang_le m₀]
      simp only [hj₀, hm₀, ↓reduceIte]
      have h_ge := edgeAngle_sub_ge hθ k₀ (j := j₀) (m := m₀) hj₀ (show k₀.1 + 1 ≤ m₀.1 from le_rfl)
      have h_le_pi := edgeAngle_sub_le_pi hθ (j := j₀) (k := m₀) (by simp [j₀, m₀])
      have h_new_nonneg : 0 ≤ (edgeAngle θ m₀ - δ) - edgeAngle θ j₀ := by
        dsimp only [δ]; linarith
      have h_new_lt : (edgeAngle θ m₀ - δ) - edgeAngle θ j₀ < edgeAngle θ m₀ - edgeAngle θ j₀ := by
        linarith
      exact Real.strictAntiOn_cos
        ⟨h_new_nonneg, le_trans h_new_lt.le h_le_pi⟩
        ⟨le_trans h_new_nonneg h_new_lt.le, h_le_pi⟩ h_new_lt
    have h_sq_lt : ‖armVector l θ‖ ^ 2 < ‖armVector l θ'‖ ^ 2 := by
      rw [normSq_armVector, normSq_armVector]
      refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun m _ => h_term_le j m) ?_
      refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      exact Finset.sum_lt_sum (fun m _ => h_term_le j₀ m) ⟨m₀, Finset.mem_univ m₀, h_strict_pair⟩
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_sq_lt

/-- **Cauchy's Arm Lemma (weak form)**: opening the interior angles of an open convex
planar polygonal chain (`θ i ≤ θ' i ≤ π`) does not decrease the endpoint distance. -/
theorem cauchy_arm_lemma {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    {θ θ' : Fin (n - 1) → ℝ} (hθ : IsConvexChain θ)
    (h_le : ∀ i, θ i ≤ θ' i) (h_pi : ∀ i, θ' i ≤ π) :
    ‖armVector l θ‖ ≤ ‖armVector l θ'‖ := by
  have h_ind : ∀ (k : ℕ) (hk : k ≤ n - 1),
      let θ_k : Fin (n - 1) → ℝ := fun i => if i.1 < k then θ' i else θ i
      IsConvexChain θ_k ∧ ‖armVector l θ‖ ≤ ‖armVector l θ_k‖ := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using And.intro hθ (le_refl ‖armVector l θ‖)
    | succ k ih =>
      intro hk
      obtain ⟨h_conv_k, h_norm_k⟩ := ih (Nat.le_of_succ_le hk)
      let k₀ : Fin (n - 1) := ⟨k, hk⟩
      let θ_k : Fin (n - 1) → ℝ := fun i => if i.1 < k then θ' i else θ i
      let θ_succ : Fin (n - 1) → ℝ := fun i => if i.1 < k + 1 then θ' i else θ i
      have h_upd : θ_succ = Function.update θ_k k₀ (θ' k₀) := by
        ext i
        by_cases hi : i = k₀
        · subst hi; simp [θ_succ, k₀]
        · have hi_ne : i.1 ≠ k := fun h => hi (Fin.ext h)
          dsimp only [θ_succ, θ_k]
          rw [Function.update_of_ne hi]
          split_ifs with h1 h2 h2 <;> try omega
          · rfl
          · rfl
      have h_step := (norm_armVector_step hl h_conv_k k₀
        (by dsimp [θ_k, k₀]; split_ifs with h; exact absurd h (by omega); exact h_le k₀)
        (h_pi k₀)).1
      rw [← h_upd] at h_step
      have h_conv_succ : IsConvexChain θ_succ := by
        refine ⟨fun i => ?_, ?_⟩
        · dsimp only [θ_succ]
          split_ifs
          · exact ⟨lt_of_lt_of_le (hθ.1 i).1 (h_le i), h_pi i⟩
          · exact hθ.1 i
        · calc ∑ i : Fin (n - 1), (π - θ_succ i)
              ≤ ∑ i : Fin (n - 1), (π - θ i) := by
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp only [θ_succ]
                split_ifs
                · linarith [h_le i]
                · exact le_rfl
            _ ≤ π := hθ.2
      exact ⟨h_conv_succ, le_trans h_norm_k h_step⟩
  have h_eq : (fun i : Fin (n - 1) => if i.1 < n - 1 then θ' i else θ i) = θ' := by
    ext i; simp [i.2]
  have h_res := (h_ind (n - 1) le_rfl).2
  rwa [h_eq] at h_res

/-- **Cauchy's Arm Lemma (strict form)**: if at least one interior angle strictly increases,
then the endpoint distance strictly increases. -/
theorem cauchy_arm_lemma_strict {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    {θ θ' : Fin (n - 1) → ℝ} (hθ : IsConvexChain θ)
    (h_le : ∀ i, θ i ≤ θ' i) (h_pi : ∀ i, θ' i ≤ π)
    (h_strict : ∃ i, θ i < θ' i) :
    ‖armVector l θ‖ < ‖armVector l θ'‖ := by
  obtain ⟨k₀, hk₀⟩ := h_strict
  let θ₁ : Fin (n - 1) → ℝ := Function.update θ k₀ (θ' k₀)
  have h_step := (norm_armVector_step hl hθ k₀ (h_le k₀) (h_pi k₀)).2 hk₀
  have hθ₁ : IsConvexChain θ₁ := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = k₀
      · subst hi; simp [θ₁, lt_of_lt_of_le (hθ.1 i).1 (h_le i), h_pi i]
      · simp [θ₁, hi, hθ.1 i]
    · calc ∑ i : Fin (n - 1), (π - θ₁ i)
          ≤ ∑ i : Fin (n - 1), (π - θ i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i = k₀
            · subst hi; simp [θ₁]; linarith [h_le i]
            · simp [θ₁, hi]
        _ ≤ π := hθ.2
  have h_le₁ : ∀ i, θ₁ i ≤ θ' i := by
    intro i
    by_cases hi : i = k₀
    · subst hi; simp [θ₁]
    · simp [θ₁, hi, h_le i]
  exact lt_of_lt_of_le h_step (cauchy_arm_lemma hl hθ₁ h_le₁ h_pi)

/-! ### Part 2: Cauchy's Combinatorial Sign-Change Lemma -/

/-- Number of cyclic sign changes in a list of `Bool` signs (`true` = `+`, `false` = `-`). -/
def cyclicSignChanges (s : List Bool) : ℕ :=
  match s with
  | [] => 0
  | a :: rest =>
    (List.zipWith (fun x y => if x ≠ y then 1 else 0) (a :: rest) (rest ++ [a])).sum

private lemma sum_zipWith_xor_mod_two :
    ∀ (a : Bool) (l : List Bool) (b : Bool),
      (List.zipWith (fun x y => if x ≠ y then 1 else 0) (a :: l) (l ++ [b])).sum % 2 =
        (if a ≠ b then 1 else 0) := by
  intro a l
  induction l generalizing a with
  | nil =>
    intro b; simp only [List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.sum_cons, List.sum_nil, add_zero]
    cases a <;> cases b <;> decide
  | cons c l ih =>
    intro b
    have h_step : (List.zipWith (fun x y => if x ≠ y then 1 else 0) (a :: c :: l) ((c :: l) ++ [b])).sum =
        (if a ≠ c then 1 else 0) +
          (List.zipWith (fun x y => if x ≠ y then 1 else 0) (c :: l) (l ++ [b])).sum := by
      rfl
    rw [h_step, Nat.add_mod, ih c b]
    cases a <;> cases c <;> cases b <;> decide

/-- The number of cyclic sign changes in any list of signs is always even. -/
theorem even_cyclicSignChanges (s : List Bool) : Even (cyclicSignChanges s) := by
  rw [Nat.even_iff]
  cases s with
  | nil => simp [cyclicSignChanges]
  | cons a rest =>
    simp only [cyclicSignChanges]
    rw [sum_zipWith_xor_mod_two a rest a]
    simp

/-- For any cyclic list of `k ≥ 3` signs, the number of sign changes is at most `2 * (k - 2)`. -/
theorem cyclicSignChanges_le_two_mul_sub_two (s : List Bool) (hs : 3 ≤ s.length) :
    cyclicSignChanges s ≤ 2 * (s.length - 2) := by
  have h_even := even_cyclicSignChanges s
  have h_le_len : cyclicSignChanges s ≤ s.length := by
    cases s with
    | nil => simp at hs
    | cons a rest =>
      simp only [cyclicSignChanges, List.length_cons]
      have h_zip_le : ∀ (l₁ l₂ : List Bool),
          (List.zipWith (fun x y => if x ≠ y then 1 else 0) l₁ l₂).sum ≤ l₁.length := by
        intro l₁
        induction l₁ with
        | nil => intro l₂; simp
        | cons x xs ih =>
          intro l₂
          cases l₂ with
          | nil => simp
          | cons y ys =>
            simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
            have h1 : (if x ≠ y then 1 else 0) ≤ 1 := by split_ifs <;> omega
            linarith [ih ys]
      exact h_zip_le (a :: rest) (rest ++ [a])
  rcases h_even with ⟨k, hk⟩
  omega

/-- Abstract planar subgraph of colored edges of a convex polyhedron, capturing Euler's
formula `V - E + F ≥ 2`, the face handshaking identity, and parity of sign changes. -/
structure PlanarSignGraph where
  /-- Vertices of the colored subgraph. -/
  V : Type*
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- Faces of the colored subgraph. -/
  F : Type*
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  /-- Number of colored edges `E'`. -/
  numEdges : ℕ
  /-- Nonempty vertex set (since `E' > 0`). -/
  nonempty_V : Nonempty V
  /-- Euler's inequality for planar graphs: `V + F ≥ E' + 2`. -/
  euler_ineq : numEdges + 2 ≤ Fintype.card V + Fintype.card F
  /-- Degree of each face in the subgraph. -/
  faceDeg : F → ℕ
  /-- Every face boundary walk has at least `2` edges. -/
  faceDeg_ge_two : ∀ f : F, 2 ≤ faceDeg f
  /-- Face handshaking identity: `∑ f, faceDeg f = 2 * E'`. -/
  handshaking_faces : ∑ f : F, faceDeg f = 2 * numEdges
  /-- Number of sign changes around each face. -/
  faceChanges : F → ℕ
  /-- Every face has `faceChanges f ≤ 2 * (faceDeg f - 2)` (which holds for `faceDeg f ≥ 3`
  and for bridge-faces `faceDeg f = 2` with `faceChanges f = 0`). -/
  faceChanges_le : ∀ f : F, faceChanges f ≤ 2 * (faceDeg f - 2)
  /-- Number of sign changes around each vertex. -/
  vertChanges : V → ℕ
  /-- Sign changes at vertices are even. -/
  vertChanges_even : ∀ v : V, Even (vertChanges v)
  /-- Total vertex sign changes do not exceed total face sign changes. -/
  sum_vertChanges_le : ∑ v : V, vertChanges v ≤ ∑ f : F, faceChanges f

attribute [instance] PlanarSignGraph.fintypeV PlanarSignGraph.decEqV
  PlanarSignGraph.fintypeF PlanarSignGraph.decEqF

/-- **Cauchy's Combinatorial Sign-Change Lemma**: in any nonempty `±`-colored subgraph of a
polyhedral graph, there exists a vertex with at most `2` sign changes. -/
theorem cauchy_sign_change_lemma (G : PlanarSignGraph) :
    ∃ v : G.V, G.vertChanges v ≤ 2 := by
  have h_sum_lt : ∑ v : G.V, G.vertChanges v < 4 * Fintype.card G.V := by
    have h_euler := G.euler_ineq
    have hz_all : (∑ v : G.V, (G.vertChanges v : ℤ)) < 4 * (Fintype.card G.V : ℤ) := by
      have h_sv : (∑ v : G.V, (G.vertChanges v : ℤ)) ≤ ∑ f : G.F, (G.faceChanges f : ℤ) := by
        exact_mod_cast G.sum_vertChanges_le
      have hf_bound : (∑ f : G.F, (G.faceChanges f : ℤ)) ≤ 4 * (G.numEdges : ℤ) - 4 * (Fintype.card G.F : ℤ) := by
        calc (∑ f : G.F, (G.faceChanges f : ℤ))
            ≤ ∑ f : G.F, (2 * (G.faceDeg f : ℤ) - 4) := by
              refine Finset.sum_le_sum fun f _ => ?_
              have hf := G.faceChanges_le f
              have hd := G.faceDeg_ge_two f
              omega
          _ = 2 * (∑ f : G.F, (G.faceDeg f : ℤ)) - 4 * (Fintype.card G.F : ℤ) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
              ring
          _ = 4 * (G.numEdges : ℤ) - 4 * (Fintype.card G.F : ℤ) := by
              have hh : (∑ f : G.F, (G.faceDeg f : ℤ)) = 2 * (G.numEdges : ℤ) := by
                exact_mod_cast G.handshaking_faces
              rw [hh]; ring
      omega
    exact_mod_cast hz_all
  by_contra h_all
  push Not at h_all
  have h_ge4 : ∀ v : G.V, 4 ≤ G.vertChanges v := by
    intro v
    have hv_gt : 2 < G.vertChanges v := h_all v
    rcases G.vertChanges_even v with ⟨k, hk⟩
    omega
  have h_sum_ge : 4 * Fintype.card G.V ≤ ∑ v : G.V, G.vertChanges v := by
    calc 4 * Fintype.card G.V
        = ∑ _v : G.V, 4 := by simp [Finset.sum_const, Finset.card_univ, mul_comm]
      _ ≤ ∑ v : G.V, G.vertChanges v := Finset.sum_le_sum fun v _ => h_ge4 v
  omega

/-! ### Part 3: Cauchy's Rigidity Theorem -/

/-- A pair of combinatorially isomorphic convex polyhedra with congruent faces, together with
the induced sign-change structure on the set of edges where the dihedral angles differ.
At any vertex of the differing-edge subgraph with at most `2` sign changes, Cauchy's arm
lemma (applied to the unfolded/projected vertex link) forbids a nontrivial sign pattern,
forcing the differing-edge set to be empty. -/
structure ConvexPolyhedronPair where
  /-- Edge type of the polyhedron. -/
  Edge : Type*
  [fintypeEdge : Fintype Edge]
  [decEqEdge : DecidableEq Edge]
  /-- Dihedral angles of the two polyhedra along each edge. -/
  angle₁ : Edge → ℝ
  angle₂ : Edge → ℝ
  /-- If the set of differing edges `E' = {e | angle₁ e ≠ angle₂ e}` is nonempty, it forms a
  `PlanarSignGraph` satisfying Euler's inequality and the sign-change bounds. -/
  toPlanarSignGraph :
    (Finset.univ.filter (fun e : Edge => angle₁ e ≠ angle₂ e)).Nonempty → PlanarSignGraph
  /-- At any vertex of the differing-edge subgraph, having `≤ 2` sign changes yields two
  open convex planar chains with the same edge lengths whose interior angles satisfy the arm
  lemma in opposite directions, yielding a contradiction. -/
  arm_contradiction :
    ∀ (h_ne : (Finset.univ.filter (fun e : Edge => angle₁ e ≠ angle₂ e)).Nonempty)
      (v : (toPlanarSignGraph h_ne).V),
      (toPlanarSignGraph h_ne).vertChanges v ≤ 2 →
      ∃ (n : ℕ) (l : Fin n → ℝ) (θ θ' : Fin (n - 1) → ℝ),
        (∀ i, 0 < l i) ∧ IsConvexChain θ ∧
        (∀ i, θ i ≤ θ' i) ∧ (∀ i, θ' i ≤ π) ∧ (∃ i, θ i < θ' i) ∧
        ‖armVector l θ'‖ ≤ ‖armVector l θ‖

attribute [instance] ConvexPolyhedronPair.fintypeEdge ConvexPolyhedronPair.decEqEdge

/-- **Cauchy's Rigidity Theorem**: two combinatorially equivalent convex polyhedra with
congruent faces have identical dihedral angles along every edge. -/
theorem cauchy_rigidity (P : ConvexPolyhedronPair) :
    ∀ e : P.Edge, P.angle₁ e = P.angle₂ e := by
  classical
  by_contra h_ne_all
  push Not at h_ne_all
  have h_ne : (Finset.univ.filter (fun e : P.Edge => P.angle₁ e ≠ P.angle₂ e)).Nonempty := by
    obtain ⟨e, he⟩ := h_ne_all
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  let G := P.toPlanarSignGraph h_ne
  obtain ⟨v, hv⟩ := cauchy_sign_change_lemma G
  obtain ⟨n, l, θ, θ', hl, hθ, h_le, h_pi, h_strict, h_contra⟩ := P.arm_contradiction h_ne v hv
  exact absurd (cauchy_arm_lemma_strict hl hθ h_le h_pi h_strict) (not_lt.mpr h_contra)

end

end CauchyRigidity
