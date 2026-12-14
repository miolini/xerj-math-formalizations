module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Basic

import Mathlib.Tactic

/-!
# Weinberg-Witten Theorem

This module formalizes the Weinberg-Witten theorem in massless helicity representation theory:
1. **Frequency-separation lemma** (`vanish_of_exp_eigen_ne`):
   If a vector `v` transforms as `e^{i ω θ} • v` under `SO(2)` rotations `R(θ)` while lying in
   a finite sum of eigenspaces with frequencies `m ∈ S`, and `ω ∉ S`, then `v = 0`.
2. **Vector current vanishing (`|h| > 1/2`)** (`weinberg_witten_vector`,
   `weinberg_witten_charge_zero`):
   For a massless particle of helicity `h` with `|h| > 1 / 2`, any Lorentz-covariant 4-vector
   matrix element `⟨p', h | J^μ | p, h⟩` (where `p = (E, 0, 0, E)` and `p' = (E, 0, 0, -E)`)
   vanishes for all `μ : Fin 4`, and by continuity as `p' → p`, the forward charge expectation
   `⟨p, h | J^0 | p, h⟩ = 0`.
3. **Symmetric rank-2 tensor vanishing (`|h| > 1`)** (`weinberg_witten_tensor`,
   `weinberg_witten_energy_zero`):
   For a massless particle of helicity `h` with `|h| > 1`, any Lorentz-covariant rank-2 tensor
   matrix element `⟨p', h | T^{μν} | p, h⟩` vanishes for all `μ, ν : Fin 4`, and by continuity
   as `p' → p`, the forward energy-momentum expectation `⟨p, h | T^{00} | p, h⟩ = 0`.
-/

public section

namespace WeinbergWitten

open Complex Filter Topology

/-- Complex rotation action of `SO(2)` around the 3-axis on a 4-vector `v : Fin 4 → ℂ`:
`v 0` and `v 3` are invariant (weight `0`), while `v 1 ± i v 2` have weights `±1`. -/
noncomputable def rotVec (θ : ℝ) (v : Fin 4 → ℂ) : Fin 4 → ℂ
  | 0 => v 0
  | 1 => (Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2
  | 2 => (Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2
  | 3 => v 3

/-- Complex rotation action of `SO(2)` around the 3-axis on a rank-2 tensor `T : Fin 4 → Fin 4 → ℂ`. -/
noncomputable def rotTensor (θ : ℝ) (T : Fin 4 → Fin 4 → ℂ) (μ ν : Fin 4) : ℂ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    rotVec θ (Pi.single α 1) μ * rotVec θ (Pi.single β 1) ν * T α β

/-- If `exp (I * a * θ) = exp (I * b * θ)` for all `θ : ℝ`, then `a = b`. -/
private lemma eq_of_cexp_eq {a b : ℝ}
    (h : ∀ θ : ℝ, Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ))) : a = b := by
  by_contra hne
  let θ : ℝ := Real.pi / (a - b)
  have h1 := h θ
  have hdiff : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ) * (θ : ℂ)) = 1 := by
    have hmul : Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) *
        (Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ)))⁻¹ = 1 := by
      rw [h1, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    rw [← Complex.exp_neg, ← Complex.exp_add] at hmul
    convert hmul using 2
    push_cast
    ring
  have hpi : (a - b : ℝ) * θ = Real.pi := by
    dsimp [θ]
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub]
  have harg : Complex.I * ((a - b : ℝ) : ℂ) * (θ : ℂ) = Real.pi * Complex.I := by
    calc Complex.I * ((a - b : ℝ) : ℂ) * (θ : ℂ)
        = (((a - b : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (Real.pi : ℂ) * Complex.I := by rw [hpi]
  rw [harg, Complex.exp_pi_mul_I] at hdiff
  norm_num at hdiff

/-- Difference operator `D w t f θ = f (θ + t) - exp (I * w * t) * f θ`, which annihilates
the frequency `w` mode `θ ↦ c * exp (I * w * θ)`. -/
private noncomputable def diffOp (w t : ℝ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  f (θ + t) - Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) * f θ

private lemma diffOp_add (w t : ℝ) (f g : ℝ → ℂ) (θ : ℝ) :
    diffOp w t (fun s => f s + g s) θ = diffOp w t f θ + diffOp w t g θ := by
  unfold diffOp
  ring

private lemma diffOp_sum {ι : Type*} (s : Finset ι) (w t : ℝ) (F : ι → ℝ → ℂ) (θ : ℝ) :
    diffOp w t (fun r => ∑ i ∈ s, F i r) θ = ∑ i ∈ s, diffOp w t (F i) θ := by
  unfold diffOp
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

private lemma diffOp_exp (w t b : ℝ) (c : ℂ) (θ : ℝ) :
    diffOp w t (fun s => c * Complex.exp (Complex.I * (b : ℂ) * (s : ℂ))) θ =
      (c * (Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) -
        Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)))) *
        Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ)) := by
  unfold diffOp
  dsimp only
  have hadd : Complex.I * (b : ℂ) * ((θ + t : ℝ) : ℂ) =
      Complex.I * (b : ℂ) * (θ : ℂ) + Complex.I * (b : ℂ) * (t : ℂ) := by
    push_cast
    ring
  rw [hadd, Complex.exp_add]
  ring

/-- **Frequency-Separation Lemma**: If `θ ↦ z * exp (I * a * θ)` equals a finite sum of
exponential modes `exp (I * b * θ)` with `b ∈ L` and `a ∉ L`, then `z = 0`. -/
theorem vanish_of_exp_sum : ∀ (L : List ℝ) {z : ℂ} {a : ℝ} (c : Fin L.length → ℂ),
    a ∉ L →
    (∀ θ : ℝ, z * Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) =
      ∑ i : Fin L.length, c i * Complex.exp (Complex.I * (L.get i : ℂ) * (θ : ℂ))) →
    z = 0
  | [], z, a, c, _, h => by
    have h0 := h 0
    simp at h0
    exact h0
  | w :: L', z, a, c, haL, h => by
    have haw : a ≠ w := fun h' => haL (by simp [h'])
    have haL' : a ∉ L' := fun h' => haL (by simp [h'])
    have ht_ex : ∃ t : ℝ, Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) ≠
        Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) := by
      by_contra hall
      push Not at hall
      exact haw (eq_of_cexp_eq hall)
    rcases ht_ex with ⟨t, ht⟩
    let c' : Fin L'.length → ℂ := fun i =>
      c i.succ * (Complex.exp (Complex.I * (L'.get i : ℂ) * (t : ℂ)) -
        Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)))
    have h' : ∀ θ : ℝ,
        (z * (Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)))) *
          Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) =
        ∑ i : Fin L'.length, c' i * Complex.exp (Complex.I * (L'.get i : ℂ) * (θ : ℂ)) := by
      intro θ
      have hD : diffOp w t (fun s => z * Complex.exp (Complex.I * (a : ℂ) * (s : ℂ))) θ =
          diffOp w t (fun s => ∑ i : Fin (w :: L').length,
            c i * Complex.exp (Complex.I * ((w :: L').get i : ℂ) * (s : ℂ))) θ := by
        unfold diffOp
        dsimp only
        rw [h (θ + t), h θ]
      rw [diffOp_exp, diffOp_sum] at hD
      dsimp only [List.length_cons] at hD
      rw [Fin.sum_univ_succ] at hD
      have hkill : diffOp w t (fun s => c 0 * Complex.exp (Complex.I * ((w :: L').get 0 : ℂ) * (s : ℂ))) θ = 0 := by
        rw [diffOp_exp]
        simp
      rw [hkill, zero_add] at hD
      rw [hD]
      simp only [diffOp_exp]
      rfl
    have hz_mul := vanish_of_exp_sum L' c' haL' h'
    exact (mul_eq_zero.mp hz_mul).resolve_right (sub_ne_zero.mpr ht)

private lemma rotVec_as_exp (v : Fin 4 → ℂ) (μ : Fin 4) :
    ∃ c : Fin 3 → ℂ, ∀ θ : ℝ,
      rotVec θ v μ = ∑ i : Fin 3,
        c i * Complex.exp (Complex.I * (([0, 1, -1] : List ℝ).get i : ℂ) * (θ : ℂ)) := by
  have hcos : ∀ θ : ℝ, (Real.cos θ : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) +
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) := by
    intro θ
    rw [Complex.ofReal_cos, Complex.cos]
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    have he2 : Complex.exp (-(θ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    rw [he1, he2]
    ring
  have hsin : ∀ θ : ℝ, (Real.sin θ : ℂ) =
      (-(Complex.I / 2)) * Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) +
      (Complex.I / 2) * Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    have he2 : Complex.exp (-(θ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    rw [he1, he2]
    ring
  fin_cases μ
  · refine ⟨![v 0, 0, 0], fun θ => ?_⟩
    simp [rotVec, Fin.sum_univ_three]
  · refine ⟨![0, (1 / 2 : ℂ) * (v 1 + Complex.I * v 2),
        (1 / 2 : ℂ) * (v 1 - Complex.I * v 2)], fun θ => ?_⟩
    simp only [rotVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [hcos θ, hsin θ]
    norm_num
    ring
  · refine ⟨![0, (1 / 2 : ℂ) * (v 2 - Complex.I * v 1),
        (1 / 2 : ℂ) * (v 2 + Complex.I * v 1)], fun θ => ?_⟩
    simp only [rotVec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [hcos θ, hsin θ]
    norm_num
    ring
  · refine ⟨![v 3, 0, 0], fun θ => ?_⟩
    simp [rotVec, Fin.sum_univ_three]

private lemma rotTensor_as_exp (T : Fin 4 → Fin 4 → ℂ) (μ ν : Fin 4) :
    ∃ c : Fin 5 → ℂ, ∀ θ : ℝ,
      rotTensor θ T μ ν = ∑ i : Fin 5,
        c i * Complex.exp (Complex.I * (([0, 1, -1, 2, -2] : List ℝ).get i : ℂ) * (θ : ℂ)) := by
  have hterm : ∀ α β : Fin 4, ∃ c : Fin 5 → ℂ, ∀ θ : ℝ,
      rotVec θ (Pi.single α 1) μ * rotVec θ (Pi.single β 1) ν * T α β =
        ∑ i : Fin 5, c i *
          Complex.exp (Complex.I * (([0, 1, -1, 2, -2] : List ℝ).get i : ℂ) * (θ : ℂ)) := by
    intro α β
    rcases rotVec_as_exp (Pi.single α 1) μ with ⟨c₁, hc₁⟩
    rcases rotVec_as_exp (Pi.single β 1) ν with ⟨c₂, hc₂⟩
    refine ⟨![(c₁ 0 * c₂ 0 + c₁ 1 * c₂ 2 + c₁ 2 * c₂ 1) * T α β,
        (c₁ 0 * c₂ 1 + c₁ 1 * c₂ 0) * T α β,
        (c₁ 0 * c₂ 2 + c₁ 2 * c₂ 0) * T α β,
        (c₁ 1 * c₂ 1) * T α β,
        (c₁ 2 * c₂ 2) * T α β], fun θ => ?_⟩
    rw [hc₁ θ, hc₂ θ]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hget3 : ([0, 1, -1] : List ℝ).get 0 = 0 ∧ ([0, 1, -1] : List ℝ).get 1 = 1 ∧
        ([0, 1, -1] : List ℝ).get 2 = -1 := ⟨rfl, rfl, rfl⟩
    have hget5 : ([0, 1, -1, 2, -2] : List ℝ).get 0 = 0 ∧
        ([0, 1, -1, 2, -2] : List ℝ).get 1 = 1 ∧
        ([0, 1, -1, 2, -2] : List ℝ).get 2 = -1 ∧
        ([0, 1, -1, 2, -2] : List ℝ).get 3 = 2 ∧
        ([0, 1, -1, 2, -2] : List ℝ).get 4 = -2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hget3.1, hget3.2.1, hget3.2.2, hget5.1, hget5.2.1, hget5.2.2.1, hget5.2.2.2.1,
      hget5.2.2.2.2]
    have hexp_mul : ∀ a b : ℝ,
        Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((a + b : ℝ) : ℂ) * (θ : ℂ)) := by
      intro a b
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (θ : ℂ)) = 1 := by simp
    rw [h0]
    have h1n1 : Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) = 1 := by
      rw [hexp_mul 1 (-1)]
      norm_num
    have hn11 : Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) = 1 := by
      rw [hexp_mul (-1) 1]
      norm_num
    have h11 : Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (2 : ℝ) * (θ : ℂ)) := by
      rw [hexp_mul 1 1]
      norm_num
    have hn1n1 : Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (-2 : ℝ) * (θ : ℂ)) := by
      rw [hexp_mul (-1) (-1)]
      norm_num
    calc ((c₁ 0 * 1 + c₁ 1 * Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) +
            c₁ 2 * Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ))) *
          (c₂ 0 * 1 + c₂ 1 * Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) +
            c₂ 2 * Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)))) * T α β
        = (c₁ 0 * c₂ 0 +
            c₁ 1 * c₂ 2 * (Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ))) +
            c₁ 2 * c₂ 1 * (Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ))) +
            (c₁ 0 * c₂ 1 + c₁ 1 * c₂ 0) * Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) +
            (c₁ 0 * c₂ 2 + c₁ 2 * c₂ 0) * Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) +
            (c₁ 1 * c₂ 1) * (Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (1 : ℝ) * (θ : ℂ))) +
            (c₁ 2 * c₂ 2) * (Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (-1 : ℝ) * (θ : ℂ)))) * T α β := by ring
      _ = _ := by
          rw [h1n1, hn11, h11, hn1n1]
          ring
  choose C hC using hterm
  refine ⟨fun i => ∑ α : Fin 4, ∑ β : Fin 4, C α β i, fun θ => ?_⟩
  unfold rotTensor
  simp_rw [hC _ _ θ]
  calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ i : Fin 5,
          C α β i * Complex.exp (Complex.I * (([0, 1, -1, 2, -2] : List ℝ).get i : ℂ) * (θ : ℂ))
      = ∑ α : Fin 4, ∑ i : Fin 5, ∑ β : Fin 4,
          C α β i * Complex.exp (Complex.I * (([0, 1, -1, 2, -2] : List ℝ).get i : ℂ) * (θ : ℂ)) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ i : Fin 5, ∑ α : Fin 4, ∑ β : Fin 4,
          C α β i * Complex.exp (Complex.I * (([0, 1, -1, 2, -2] : List ℝ).get i : ℂ) * (θ : ℂ)) :=
        Finset.sum_comm
    _ = ∑ i : Fin 5, (∑ α : Fin 4, ∑ β : Fin 4, C α β i) *
          Complex.exp (Complex.I * (([0, 1, -1, 2, -2] : List ℝ).get i : ℂ) * (θ : ℂ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.sum_mul]

/-- **Weinberg-Witten Theorem (Vector Current, `|h| > 1/2`)**:
If `|h| > 1 / 2` and a 4-vector matrix element `J : Fin 4 → ℂ` (representing `⟨p', h | J^μ | p, h⟩`
in the center-of-momentum frame `p = (E, 0, 0, E)`, `p' = (E, 0, 0, -E)`) satisfies the
`SO(2)` rotation covariance `exp (I * (2 * h) * θ) * J μ = rotVec θ J μ` for all `θ : ℝ`, then
`J μ = 0` for every `μ : Fin 4`. -/
theorem weinberg_witten_vector {h : ℝ} (hh : 1 / 2 < |h|) (J : Fin 4 → ℂ)
    (hcov : ∀ (θ : ℝ) (μ : Fin 4),
      J μ * Complex.exp (Complex.I * ((2 * h : ℝ) : ℂ) * (θ : ℂ)) = rotVec θ J μ) :
    ∀ μ : Fin 4, J μ = 0 := by
  intro μ
  rcases rotVec_as_exp J μ with ⟨c, hc⟩
  have ha : 2 * h ∉ ([0, 1, -1] : List ℝ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases abs_cases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rintro (h0 | h0 | h0) <;> linarith
  exact vanish_of_exp_sum [0, 1, -1] c ha fun θ => (hcov θ μ).trans (hc θ)

/-- **Weinberg-Witten Charge Vanishing (`|h| > 1/2`)**:
If `J_lim : ℂ` (representing `⟨p, h | J^0 | p, h⟩`) is the limit of a family of matrix elements
`J_family x 0` satisfying the Weinberg-Witten rotation covariance for `|h| > 1 / 2`, then
`J_lim = 0` (no massless particle with `|h| > 1/2` can carry a Lorentz-covariant conserved
charge). -/
theorem weinberg_witten_charge_zero {X : Type*} {F : Filter X} [NeBot F]
    {h : ℝ} (hh : 1 / 2 < |h|) (J_family : X → Fin 4 → ℂ) (J_lim : ℂ)
    (h_tend : Tendsto (fun x => J_family x 0) F (𝓝 J_lim))
    (hcov : ∀ (x : X) (θ : ℝ) (μ : Fin 4),
      J_family x μ * Complex.exp (Complex.I * ((2 * h : ℝ) : ℂ) * (θ : ℂ)) =
        rotVec θ (J_family x) μ) :
    J_lim = 0 := by
  have hzero : (fun x => J_family x 0) = fun _ => 0 := by
    ext x
    exact weinberg_witten_vector hh (J_family x) (hcov x) 0
  rw [hzero] at h_tend
  exact (tendsto_nhds_unique h_tend tendsto_const_nhds)

/-- **Weinberg-Witten Theorem (Rank-2 Tensor, `|h| > 1`)**:
If `|h| > 1` and a rank-2 tensor matrix element `T : Fin 4 → Fin 4 → ℂ` (representing
`⟨p', h | T^{μν} | p, h⟩` in the center-of-momentum frame) satisfies the `SO(2)` rotation
covariance `T μ ν * exp (I * (2 * h) * θ) = rotTensor θ T μ ν` for all `θ : ℝ`, then
`T μ ν = 0` for all `μ, ν : Fin 4`. -/
theorem weinberg_witten_tensor {h : ℝ} (hh : 1 < |h|) (T : Fin 4 → Fin 4 → ℂ)
    (hcov : ∀ (θ : ℝ) (μ ν : Fin 4),
      T μ ν * Complex.exp (Complex.I * ((2 * h : ℝ) : ℂ) * (θ : ℂ)) = rotTensor θ T μ ν) :
    ∀ μ ν : Fin 4, T μ ν = 0 := by
  intro μ ν
  rcases rotTensor_as_exp T μ ν with ⟨c, hc⟩
  have ha : 2 * h ∉ ([0, 1, -1, 2, -2] : List ℝ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases abs_cases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rintro (h0 | h0 | h0 | h0 | h0) <;> linarith
  exact vanish_of_exp_sum [0, 1, -1, 2, -2] c ha fun θ => (hcov θ μ ν).trans (hc θ)

/-- **Weinberg-Witten Energy-Momentum Vanishing (`|h| > 1`)**:
If `T00_lim : ℂ` (representing `⟨p, h | T^{00} | p, h⟩`) is the limit of a family of rank-2
tensor matrix elements `T_family x 0 0` satisfying the Weinberg-Witten rotation covariance for
`|h| > 1`, then `T00_lim = 0` (no massless particle with `|h| > 1` can have a
Lorentz-covariant conserved energy-momentum tensor with nonzero energy `P^0`). -/
theorem weinberg_witten_energy_zero {X : Type*} {F : Filter X} [NeBot F]
    {h : ℝ} (hh : 1 < |h|) (T_family : X → Fin 4 → Fin 4 → ℂ) (T00_lim : ℂ)
    (h_tend : Tendsto (fun x => T_family x 0 0) F (𝓝 T00_lim))
    (hcov : ∀ (x : X) (θ : ℝ) (μ ν : Fin 4),
      T_family x μ ν * Complex.exp (Complex.I * ((2 * h : ℝ) : ℂ) * (θ : ℂ)) =
        rotTensor θ (T_family x) μ ν) :
    T00_lim = 0 := by
  have hzero : (fun x => T_family x 0 0) = fun _ => 0 := by
    ext x
    exact weinberg_witten_tensor hh (T_family x) (hcov x) 0 0
  rw [hzero] at h_tend
  exact (tendsto_nhds_unique h_tend tendsto_const_nhds)

end WeinbergWitten

end
