/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Center
import Mathlib.Tactic.Abel

/-!
# Brauer-Cartan-Hua Theorem

This file formalizes the Brauer-Cartan-Hua theorem (also known as the Cartan-Brauer-Hua
theorem) for division rings, together with Hua's identity.

## Main Results

* `BrauerCartanHua.brauer_cartan_hua`: if `K` is a division subring of a division ring `D`
  that is invariant under conjugation by all nonzero elements of `D`, then either `K = ⊤`
  or `K ≤ Subring.center D`.
* `BrauerCartanHua.hua_identity`: Hua's identity `a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a`
  in a division ring.
-/

@[expose] public section

namespace BrauerCartanHua

/-- **Hua's identity**: in any division ring `D`, if `a ≠ 0`, `b ≠ 0`, and `a * b ≠ 1`, then
`a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a`. -/
public theorem hua_identity {D : Type*} [DivisionRing D] {a b : D}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a := by
  have hba : b⁻¹ - a ≠ 0 := by
    intro h
    apply hab
    have h1 : b⁻¹ = a := sub_eq_zero.mp h
    rw [← h1, inv_mul_cancel₀ hb]
  have hprod : (a⁻¹ + (b⁻¹ - a)⁻¹) * (a - a * b * a) = 1 := by
    have hfactor : a - a * b * a = (b⁻¹ - a) * b * a := by
      rw [sub_mul, sub_mul, inv_mul_cancel₀ hb, one_mul]
    rw [add_mul, mul_sub, inv_mul_cancel₀ ha,
      show a⁻¹ * (a * b * a) = (a⁻¹ * a) * (b * a) by simp only [mul_assoc],
      inv_mul_cancel₀ ha, one_mul, hfactor,
      show (b⁻¹ - a)⁻¹ * ((b⁻¹ - a) * b * a) = ((b⁻¹ - a)⁻¹ * (b⁻¹ - a)) * (b * a) by
        simp only [mul_assoc],
      inv_mul_cancel₀ hba, one_mul]
    abel
  have h_inv : (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a - a * b * a :=
    inv_eq_of_mul_eq_one_right hprod
  rw [h_inv]
  abel

/-- **Brauer-Cartan-Hua theorem** (Q5047046): if `K` is a division subring of a division
ring `D` (closed under `⁻¹`) that is normal (`∀ x ≠ 0, ∀ k ∈ K, x * k * x⁻¹ ∈ K`), then
either `K = ⊤` or `K ≤ Subring.center D`. -/
public theorem brauer_cartan_hua {D : Type*} [DivisionRing D] (K : Subring D)
    (hK_inv : ∀ k ∈ K, k⁻¹ ∈ K)
    (hK_norm : ∀ x : D, x ≠ 0 → ∀ k ∈ K, x * k * x⁻¹ ∈ K) :
    K = ⊤ ∨ K ≤ Subring.center D := by
  by_cases htop : K = ⊤
  · exact Or.inl htop
  · right
    have hex : ∃ x : D, x ∉ K := by
      by_contra h
      push Not at h
      exact htop (eq_top_iff.mpr fun x _ => h x)
    have h_comm_out : ∀ x : D, x ∉ K → ∀ k ∈ K, k * x = x * k := by
      intro x hx k hk
      by_contra hne
      have hx0 : x ≠ 0 := fun h => hx (h ▸ K.zero_mem)
      have hx1 : 1 + x ≠ 0 := fun h => by
        apply hx
        have h' : x = -1 := eq_neg_of_add_eq_zero_right h
        rw [h']
        exact K.neg_mem K.one_mem
      let k₁ := x * k * x⁻¹
      let k₂ := (1 + x) * k * (1 + x)⁻¹
      have hk₁ : k₁ ∈ K := hK_norm x hx0 k hk
      have hk₂ : k₂ ∈ K := hK_norm (1 + x) hx1 k hk
      have hxk₁ : x * k = k₁ * x := by
        simp only [k₁, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      have hxk₂ : (1 + x) * k = k₂ * (1 + x) := by
        simp only [k₂, mul_assoc, inv_mul_cancel₀ hx1, mul_one]
      have h_eq : (k₂ - k₁) * x = k - k₂ := by
        have h1 : k + x * k = k₂ + k₂ * x := by
          simpa only [add_mul, one_mul, mul_add, mul_one] using hxk₂
        rw [hxk₁] at h1
        calc (k₂ - k₁) * x = k₂ * x - k₁ * x := sub_mul k₂ k₁ x
          _ = k - k₂ := by
            exact sub_eq_iff_eq_add.mpr (by
              have h2 : k + k₁ * x = k₂ + k₂ * x := h1
              calc k₂ * x = (k₂ + k₂ * x) - k₂ := by abel
                _ = (k + k₁ * x) - k₂ := by rw [← h2]
                _ = (k - k₂) + k₁ * x := by abel)
      have hdiff_ne : k₂ - k₁ ≠ 0 := by
        intro h0
        have hk₂₁ : k₂ = k₁ := sub_eq_zero.mp h0
        rw [h0, zero_mul] at h_eq
        have hk₂k : k = k₂ := sub_eq_zero.mp h_eq.symm
        have hk₁k : k₁ = k := hk₂₁.symm.trans hk₂k.symm
        rw [hk₁k] at hxk₁
        exact hne hxk₁.symm
      have hx_in : x ∈ K := by
        have h_inv_mem : (k₂ - k₁)⁻¹ ∈ K := hK_inv (k₂ - k₁) (K.sub_mem hk₂ hk₁)
        have h_rhs_mem : k - k₂ ∈ K := K.sub_mem hk hk₂
        have hx_eq : x = (k₂ - k₁)⁻¹ * (k - k₂) := by
          rw [← h_eq, ← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
        rw [hx_eq]
        exact K.mul_mem h_inv_mem h_rhs_mem
      exact hx hx_in
    intro k hk
    rw [Subring.mem_center_iff]
    intro d
    by_cases hd : d ∈ K
    · obtain ⟨x, hx⟩ := hex
      have hxd : x + d ∉ K := by
        intro hmem
        apply hx
        have : x = (x + d) - d := by abel
        rw [this]
        exact K.sub_mem hmem hd
      have h1 := h_comm_out x hx k hk
      have h2 := h_comm_out (x + d) hxd k hk
      calc d * k = (x + d) * k - x * k := by rw [add_mul]; abel
        _ = k * (x + d) - k * x := by rw [h2, h1]
        _ = k * d := by rw [mul_add]; abel
    · exact (h_comm_out d hd k hk).symm

end BrauerCartanHua
