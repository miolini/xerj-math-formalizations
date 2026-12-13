/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Thevenin's Theorem

This file formalizes **Thevenin's theorem** (`Q241868`) for linear affine electrical networks
over an arbitrary field `K` (covering both DC resistive networks over `ℝ` and AC impedance
networks over `ℂ`), including:

1. **Abstract linear affine 1-port networks** (`LinearNetwork`): any network governed by
   an invertible linear operator `G : State ≃ₗ[K] State`, internal source `b_src`, port
   current coupling `p`, and port voltage functional `q` has terminal `(V, I)` behavior
   identical to a single ideal voltage source `V_th` in series with an impedance `R_th`
   (`V = V_th - R_th * I`, `thevenin_linearNetwork`).
2. **Multi-node MNA / Schur complement reduction** (`MNANetwork`): eliminating internal
   nodes `v_int` via the invertible internal submatrix `G₂₂` yields the Schur complement
   `schur`, reducing any multi-node linear circuit to an equivalent `TheveninSource`
   (`thevenin_mna`).
3. **Uniqueness, open-circuit/short-circuit characterization, and Maximum Power Transfer**:
   `thevenin_unique`, `thevenin_open_circuit`, `thevenin_short_circuit`, and
   `max_power_transfer` for resistive loads over `ℝ`.
-/

public section

namespace Thevenin

open Matrix

/-- An ideal Thevenin equivalent 1-port source with open-circuit voltage `V_th` and
series impedance/resistance `R_th`. -/
structure TheveninSource (K : Type*) where
  V_th : K
  R_th : K

/-- The terminal `(V, I)` relation of a `TheveninSource` (passive load convention:
`I` is the current flowing out of the positive terminal into an external load):
`V = V_th - R_th * I`. -/
def TheveninSource.Admits {K : Type*} [Ring K] (S : TheveninSource K) (V I : K) : Prop :=
  V = S.V_th - S.R_th * I

/-- **Uniqueness of Thevenin equivalent**: two `TheveninSource`s with the same terminal
`(V, I)` behavior have identical `(V_th, R_th)`. -/
theorem thevenin_unique {K : Type*} [Ring K] (S₁ S₂ : TheveninSource K)
    (h : ∀ V I : K, S₁.Admits V I ↔ S₂.Admits V I) : S₁ = S₂ := by
  have h0 : S₁.V_th = S₂.V_th := by
    have h1 := (h S₁.V_th 0).mp (by simp [TheveninSource.Admits])
    simpa [TheveninSource.Admits] using h1
  have h1 : S₁.R_th = S₂.R_th := by
    have h2 := (h (S₁.V_th - S₁.R_th) 1).mp (by simp [TheveninSource.Admits])
    simp only [TheveninSource.Admits, mul_one] at h2
    rw [h0] at h2
    exact sub_right_inj.mp h2
  cases S₁; cases S₂; simp only [TheveninSource.mk.injEq]; exact ⟨h0, h1⟩

/-- Open-circuit voltage characterization: at `I = 0`, `V = S.V_th`. -/
theorem thevenin_open_circuit {K : Type*} [Ring K] (S : TheveninSource K) {V : K}
    (h : S.Admits V 0) : V = S.V_th := by
  simpa [TheveninSource.Admits] using h

/-- Short-circuit current characterization: when `V = 0` and `R_th ≠ 0`, `I = V_th / R_th`. -/
theorem thevenin_short_circuit {K : Type*} [Field K] (S : TheveninSource K)
    (hR : S.R_th ≠ 0) {I : K} (h : S.Admits 0 I) : I = S.V_th / S.R_th := by
  simp only [TheveninSource.Admits] at h
  have h1 : S.R_th * I = S.V_th := by
    calc S.R_th * I = S.V_th - (S.V_th - S.R_th * I) := by ring
      _ = S.V_th - 0 := by rw [← h]
      _ = S.V_th := sub_zero _
  calc I = (S.R_th * I) / S.R_th := (mul_div_cancel_left₀ I hR).symm
    _ = S.V_th / S.R_th := by rw [h1]

/-! ### 1. Abstract Linear Affine 1-Port Network -/

/-- A linear affine 1-port network over a field `K` with state space `State`:
- `G : State ≃ₗ[K] State`: invertible system operator,
- `b_src : State`: internal independent source vector,
- `p : State`: port current injection vector (drawing current `I` from the port
  subtracts `I • p` from the RHS of `G x = b_src - I • p`),
- `q : Module.Dual K State`: port voltage functional `V = q x`. -/
structure LinearNetwork (K : Type*) (State : Type*) [Field K]
    [AddCommGroup State] [Module K State] where
  G : State ≃ₗ[K] State
  b_src : State
  p : State
  q : Module.Dual K State

/-- A `LinearNetwork` admits terminal pair `(V, I)` if there exists a network state `x`
solving `G x = b_src - I • p` with port voltage `V = q x`. -/
def LinearNetwork.Admits {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (N : LinearNetwork K State) (V I : K) : Prop :=
  ∃ x : State, N.G x = N.b_src - I • N.p ∧ V = N.q x

/-- The Thevenin equivalent source of a `LinearNetwork`:
`V_th = q (G⁻¹ b_src)` and `R_th = q (G⁻¹ p)`. -/
def LinearNetwork.toThevenin {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (N : LinearNetwork K State) : TheveninSource K where
  V_th := N.q (N.G.symm N.b_src)
  R_th := N.q (N.G.symm N.p)

/-- **Thevenin's Theorem (Linear Operator Form)**: every linear affine 1-port network `N`
has the exact same terminal `(V, I)` behavior as `N.toThevenin`. -/
theorem thevenin_linearNetwork {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (N : LinearNetwork K State) (V I : K) :
    N.Admits V I ↔ N.toThevenin.Admits V I := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_eq : x = N.G.symm N.b_src - I • N.G.symm N.p := by
      calc x = N.G.symm (N.G x) := (N.G.symm_apply_apply x).symm
        _ = N.G.symm (N.b_src - I • N.p) := by rw [hx]
        _ = N.G.symm N.b_src - I • N.G.symm N.p := by simp
    simp only [TheveninSource.Admits, LinearNetwork.toThevenin, hx_eq, map_sub, map_smul,
      smul_eq_mul, mul_comm I]
  · intro hV
    refine ⟨N.G.symm N.b_src - I • N.G.symm N.p, ?_, ?_⟩
    · simp
    · simp only [TheveninSource.Admits, LinearNetwork.toThevenin] at hV
      simpa [map_sub, map_smul, smul_eq_mul, mul_comm] using hV

/-- For a passive resistive network where `G` is positive definite with respect to an inner
product (`⟪p, G⁻¹ p⟫ > 0` when `p ≠ 0`), the Thevenin resistance `R_th` is strictly positive. -/
theorem thevenin_resistance_pos_of_posDef {State : Type*} [NormedAddCommGroup State]
    [InnerProductSpace ℝ State] (N : LinearNetwork ℝ State)
    (hq : N.q = innerSL ℝ N.p)
    (hpd : ∀ y : State, y ≠ 0 → 0 < @inner ℝ State _ y (N.G y))
    (hp : N.p ≠ 0) : 0 < N.toThevenin.R_th := by
  have hgp_ne : N.G.symm N.p ≠ 0 := by
    intro h
    apply hp
    calc N.p = N.G (N.G.symm N.p) := (N.G.apply_symm_apply N.p).symm
      _ = N.G 0 := by rw [h]
      _ = 0 := map_zero _
  have hpos := hpd (N.G.symm N.p) hgp_ne
  rw [N.G.apply_symm_apply] at hpos
  simpa [LinearNetwork.toThevenin, hq, real_inner_comm] using hpos

/-! ### 2. Multi-Node Modified Nodal Analysis (MNA) and Schur Complement -/

/-- A multi-node linear network in Modified Nodal Analysis (MNA) form with 1 port node
(voltage `V`, outgoing current `I`) and `m` internal nodes (`v_int : Fin m → K`):
- `g₁₁ * V + (g₁₂ ⬝ᵥ v_int) = i₁ - I`
- `V • g₂₁ + G₂₂ *ᵥ v_int = i_int`
with invertible internal matrix `G₂₂`. -/
structure MNANetwork (K : Type*) (m : ℕ) where
  g₁₁ : K
  g₁₂ : Fin m → K
  g₂₁ : Fin m → K
  G₂₂ : Matrix (Fin m) (Fin m) K
  i₁ : K
  i_int : Fin m → K

/-- The Schur complement of `G₂₂` in the MNA block system:
`S = g₁₁ - g₁₂ ⬝ᵥ (G₂₂⁻¹ *ᵥ g₂₁)`. -/
noncomputable def MNANetwork.schur {K : Type*} [Field K] {m : ℕ}
    (M : MNANetwork K m) : K :=
  M.g₁₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.g₂₁)

/-- A pair `(V, I)` is admitted by the MNA network `M` if there exist internal node
potentials `v_int : Fin m → K` satisfying the KCL/MNA equations. -/
def MNANetwork.Admits {K : Type*} [Field K] {m : ℕ}
    (M : MNANetwork K m) (V I : K) : Prop :=
  ∃ v_int : Fin m → K,
    M.g₁₁ * V + dotProduct M.g₁₂ v_int = M.i₁ - I ∧
    V • M.g₂₁ + M.G₂₂ *ᵥ v_int = M.i_int

/-- The Thevenin equivalent source of an `MNANetwork` with invertible Schur complement:
`R_th = S⁻¹` and `V_th = S⁻¹ * (i₁ - g₁₂ ⬝ᵥ (G₂₂⁻¹ *ᵥ i_int))`. -/
noncomputable def MNANetwork.toThevenin {K : Type*} [Field K] {m : ℕ}
    (M : MNANetwork K m) : TheveninSource K where
  V_th := M.schur⁻¹ * (M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int))
  R_th := M.schur⁻¹

/-- **Thevenin's Theorem (Multi-Node MNA / Schur Complement Form)**:
if `G₂₂` is invertible (`IsUnit M.G₂₂.det`) and its Schur complement `M.schur` is nonzero,
then `M` has the exact same `(V, I)` terminal relation as `M.toThevenin`. -/
theorem thevenin_mna {K : Type*} [Field K] {m : ℕ} (M : MNANetwork K m)
    (hG₂₂ : IsUnit M.G₂₂.det) (hS : M.schur ≠ 0) (V I : K) :
    M.Admits V I ↔ M.toThevenin.Admits V I := by
  have hmul : M.G₂₂⁻¹ * M.G₂₂ = 1 := Matrix.nonsing_inv_mul M.G₂₂ hG₂₂
  have hmul' : M.G₂₂ * M.G₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv M.G₂₂ hG₂₂
  constructor
  · rintro ⟨v_int, h1, h2⟩
    have hv_int : v_int = M.G₂₂⁻¹ *ᵥ (M.i_int - V • M.g₂₁) := by
      have h2' : M.G₂₂ *ᵥ v_int = M.i_int - V • M.g₂₁ := eq_sub_of_add_eq' h2
      calc v_int = (1 : Matrix (Fin m) (Fin m) K) *ᵥ v_int := by simp
        _ = (M.G₂₂⁻¹ * M.G₂₂) *ᵥ v_int := by rw [hmul]
        _ = M.G₂₂⁻¹ *ᵥ (M.G₂₂ *ᵥ v_int) := by rw [Matrix.mulVec_mulVec]
        _ = M.G₂₂⁻¹ *ᵥ (M.i_int - V • M.g₂₁) := by rw [h2']
    rw [hv_int, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h1
    have hSV : M.schur * V = M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) - I := by
      calc M.schur * V = (M.g₁₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.g₂₁)) * V := rfl
        _ = M.g₁₁ * V + (dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) -
              V * dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.g₂₁)) -
              dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) := by ring
        _ = M.i₁ - I - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) := by rw [h1]
        _ = M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) - I := by ring
    simp only [TheveninSource.Admits, MNANetwork.toThevenin]
    calc V = M.schur⁻¹ * (M.schur * V) := by
          rw [← mul_assoc, inv_mul_cancel₀ hS, one_mul]
      _ = M.schur⁻¹ * (M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) - I) := by rw [hSV]
      _ = M.schur⁻¹ * (M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int)) - M.schur⁻¹ * I := by ring
  · intro hV
    simp only [TheveninSource.Admits, MNANetwork.toThevenin] at hV
    have hSV : M.schur * V = M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) - I := by
      calc M.schur * V = M.schur * (M.schur⁻¹ * (M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int)) -
            M.schur⁻¹ * I) := by rw [hV]
        _ = (M.schur * M.schur⁻¹) * (M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) - I) := by ring
        _ = M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) - I := by
          rw [mul_inv_cancel₀ hS, one_mul]
    refine ⟨M.G₂₂⁻¹ *ᵥ (M.i_int - V • M.g₂₁), ?_, ?_⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      calc M.g₁₁ * V + (dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) -
              V * dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.g₂₁))
          = M.schur * V + dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) := by
            simp only [MNANetwork.schur]; ring
        _ = M.i₁ - I := by rw [hSV]; ring
    · calc V • M.g₂₁ + M.G₂₂ *ᵥ (M.G₂₂⁻¹ *ᵥ (M.i_int - V • M.g₂₁))
          = V • M.g₂₁ + (M.G₂₂ * M.G₂₂⁻¹) *ᵥ (M.i_int - V • M.g₂₁) := by
            rw [Matrix.mulVec_mulVec]
        _ = V • M.g₂₁ + (M.i_int - V • M.g₂₁) := by rw [hmul', Matrix.one_mulVec]
        _ = M.i_int := add_sub_cancel _ _

/-! ### 3. Load Connection and Maximum Power Transfer -/

/-- **Maximum Power Transfer Theorem**: connecting a resistive load `R_L > 0` (`V = R_L * I`)
to a Thevenin source with `R_th > 0` delivers power `P = I^2 * R_L = V_th^2 * R_L / (R_th + R_L)^2`,
which is bounded above by `V_th^2 / (4 * R_th)`, with equality if and only if `R_L = R_th`. -/
theorem max_power_transfer (S : TheveninSource ℝ) (hRth : 0 < S.R_th)
    (R_L : ℝ) (hRL : 0 < R_L) {V I : ℝ}
    (hS : S.Admits V I) (hL : V = R_L * I) :
    V * I ≤ S.V_th ^ 2 / (4 * S.R_th) ∧
      (S.V_th ≠ 0 → (V * I = S.V_th ^ 2 / (4 * S.R_th) ↔ R_L = S.R_th)) := by
  simp only [TheveninSource.Admits] at hS
  have hsum : 0 < S.R_th + R_L := add_pos hRth hRL
  have hsum_ne : S.R_th + R_L ≠ 0 := hsum.ne'
  have hI : I = S.V_th / (S.R_th + R_L) := by
    have h1 : (S.R_th + R_L) * I = S.V_th := by linarith
    calc I = ((S.R_th + R_L) * I) / (S.R_th + R_L) := (mul_div_cancel_left₀ I hsum_ne).symm
      _ = S.V_th / (S.R_th + R_L) := by rw [h1]
  have hP : V * I = S.V_th ^ 2 * R_L / (S.R_th + R_L) ^ 2 := by
    rw [hL, hI]; field_simp
  have hdiff : S.V_th ^ 2 / (4 * S.R_th) - V * I =
      S.V_th ^ 2 * (R_L - S.R_th) ^ 2 / (4 * S.R_th * (S.R_th + R_L) ^ 2) := by
    rw [hP]
    field_simp
    ring
  have hden : 0 < 4 * S.R_th * (S.R_th + R_L) ^ 2 := by positivity
  constructor
  · have hnonneg : 0 ≤ S.V_th ^ 2 / (4 * S.R_th) - V * I := by
      rw [hdiff]
      positivity
    linarith
  · intro hVne
    rw [eq_comm, ← sub_eq_zero, hdiff, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hnum | hden0
      · rw [mul_eq_zero] at hnum
        rcases hnum with hV0 | hRL0
        · exact absurd (sq_eq_zero_iff.mp hV0) hVne
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hRL0)
      · linarith
    · intro hRL_eq
      left
      simp [hRL_eq]

end Thevenin

end
