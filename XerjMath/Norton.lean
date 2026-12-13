/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Norton's Theorem

This file formalizes **Norton's theorem** (`Q651593`) for linear affine electrical networks
over an arbitrary field `K`, dual to Thevenin's theorem:

1. **Ideal Norton source and uniqueness** (`NortonSource`, `norton_unique`,
   `norton_short_circuit`, `norton_open_circuit`): `I = I_no - G_no * V`.
2. **Thevenin-Norton source transformation bijection** (`TheveninModel`, `theveninToNorton`,
   `nortonToThevenin`, `thevenin_iff_norton`, `norton_iff_thevenin`,
   `nortonToThevenin_left_inv`, `theveninToNorton_right_inv`).
3. **Linear affine 1-port networks**:
   - Voltage-driven linear network (`VoltageDrivenNetwork`, `norton_voltageDriven`, no
     nondegeneracy assumption needed on the port conductance),
   - Current-driven linear network (`LinearNetwork`, `norton_linearNetwork`).
4. **Multi-node MNA / Schur complement reduction** (`MNANetwork`, `norton_mna`): eliminating
   internal nodes via `G₂₂⁻¹` yields the Norton conductance `G_no = M.schur` and short-circuit
   current `I_no = i₁ - g₁₂ ⬝ᵥ (G₂₂⁻¹ *ᵥ i_int)` directly without requiring `M.schur ≠ 0`.
-/

public section

namespace Norton

open Matrix

/-- An ideal Norton equivalent 1-port source with short-circuit current `I_no` and
parallel conductance/admittance `G_no`. -/
structure NortonSource (K : Type*) where
  I_no : K
  G_no : K

/-- The terminal `(V, I)` relation of a `NortonSource` (passive load convention:
`I` is the current flowing out of the positive terminal): `I = I_no - G_no * V`. -/
def NortonSource.Admits {K : Type*} [Ring K] (N : NortonSource K) (V I : K) : Prop :=
  I = N.I_no - N.G_no * V

/-- **Uniqueness of Norton equivalent**: two `NortonSource`s with the same terminal
`(V, I)` behavior have identical `(I_no, G_no)`. -/
theorem norton_unique {K : Type*} [Ring K] (N₁ N₂ : NortonSource K)
    (h : ∀ V I : K, N₁.Admits V I ↔ N₂.Admits V I) : N₁ = N₂ := by
  have h0 : N₁.I_no = N₂.I_no := by
    have h1 := (h 0 N₁.I_no).mp (by simp [NortonSource.Admits])
    simpa [NortonSource.Admits] using h1
  have h1 : N₁.G_no = N₂.G_no := by
    have h2 := (h 1 (N₁.I_no - N₁.G_no)).mp (by simp [NortonSource.Admits])
    simp only [NortonSource.Admits, mul_one] at h2
    rw [h0] at h2
    exact sub_right_inj.mp h2
  cases N₁; cases N₂; simp only [NortonSource.mk.injEq]; exact ⟨h0, h1⟩

/-- Short-circuit current characterization: at `V = 0`, `I = N.I_no`. -/
theorem norton_short_circuit {K : Type*} [Ring K] (N : NortonSource K) {I : K}
    (h : N.Admits 0 I) : I = N.I_no := by
  simpa [NortonSource.Admits] using h

/-- Open-circuit voltage characterization: when `I = 0` and `G_no ≠ 0`, `V = I_no / G_no`. -/
theorem norton_open_circuit {K : Type*} [Field K] (N : NortonSource K)
    (hG : N.G_no ≠ 0) {V : K} (h : N.Admits V 0) : V = N.I_no / N.G_no := by
  simp only [NortonSource.Admits] at h
  have h1 : N.G_no * V = N.I_no := by
    calc N.G_no * V = N.I_no - (N.I_no - N.G_no * V) := by ring
      _ = N.I_no - 0 := by rw [← h]
      _ = N.I_no := sub_zero _
  calc V = (N.G_no * V) / N.G_no := (mul_div_cancel_left₀ V hG).symm
    _ = N.I_no / N.G_no := by rw [h1]

/-! ### 1. Thevenin-Norton Source Transformation Bijection -/

/-- A Thevenin 1-port source `(V_th, R_th)` with `V = V_th - R_th * I`. -/
structure TheveninModel (K : Type*) where
  V_th : K
  R_th : K

/-- The terminal `(V, I)` relation of a `TheveninModel`: `V = V_th - R_th * I`. -/
def TheveninModel.Admits {K : Type*} [Ring K] (S : TheveninModel K) (V I : K) : Prop :=
  V = S.V_th - S.R_th * I

/-- Source transformation from Thevenin `(V_th, R_th)` to Norton `(V_th / R_th, R_th⁻¹)`. -/
def theveninToNorton {K : Type*} [Field K] (S : TheveninModel K) : NortonSource K where
  I_no := S.V_th / S.R_th
  G_no := S.R_th⁻¹

/-- Source transformation from Norton `(I_no, G_no)` to Thevenin `(I_no / G_no, G_no⁻¹)`. -/
def nortonToThevenin {K : Type*} [Field K] (N : NortonSource K) : TheveninModel K where
  V_th := N.I_no / N.G_no
  R_th := N.G_no⁻¹

/-- **Thevenin-to-Norton equivalence**: for `R_th ≠ 0`, a Thevenin source and its
transformed Norton source admit the exact same `(V, I)` pairs. -/
theorem thevenin_iff_norton {K : Type*} [Field K] (S : TheveninModel K)
    (hR : S.R_th ≠ 0) (V I : K) :
    S.Admits V I ↔ (theveninToNorton S).Admits V I := by
  simp only [TheveninModel.Admits, NortonSource.Admits, theveninToNorton]
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · calc V = S.R_th * (S.V_th / S.R_th - I) := by
          rw [h]; field_simp; ring
      _ = S.V_th - S.R_th * I := by field_simp

/-- **Norton-to-Thevenin equivalence**: for `G_no ≠ 0`, a Norton source and its
transformed Thevenin source admit the exact same `(V, I)` pairs. -/
theorem norton_iff_thevenin {K : Type*} [Field K] (N : NortonSource K)
    (hG : N.G_no ≠ 0) (V I : K) :
    N.Admits V I ↔ (nortonToThevenin N).Admits V I := by
  simp only [NortonSource.Admits, TheveninModel.Admits, nortonToThevenin]
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · calc I = N.G_no * (N.I_no / N.G_no - V) := by
          rw [h]; field_simp; ring
      _ = N.I_no - N.G_no * V := by field_simp

/-- `nortonToThevenin` is a left inverse of `theveninToNorton` when `R_th ≠ 0`. -/
theorem nortonToThevenin_left_inv {K : Type*} [Field K] (S : TheveninModel K)
    (hR : S.R_th ≠ 0) : nortonToThevenin (theveninToNorton S) = S := by
  cases S
  simp only [nortonToThevenin, theveninToNorton, TheveninModel.mk.injEq]
  exact ⟨by field_simp, inv_inv _⟩

/-- `theveninToNorton` is a right inverse of `nortonToThevenin` when `G_no ≠ 0`. -/
theorem theveninToNorton_right_inv {K : Type*} [Field K] (N : NortonSource K)
    (hG : N.G_no ≠ 0) : theveninToNorton (nortonToThevenin N) = N := by
  cases N
  simp only [theveninToNorton, nortonToThevenin, NortonSource.mk.injEq]
  exact ⟨by field_simp, inv_inv _⟩

/-! ### 2. Abstract Linear Affine 1-Port Networks -/

/-- A voltage-driven linear affine 1-port network: applying port voltage `V` solves
`M y = c_src - V • u` and yields outgoing port current `I = w y`. -/
structure VoltageDrivenNetwork (K State : Type*) [Field K]
    [AddCommGroup State] [Module K State] where
  M : State ≃ₗ[K] State
  c_src : State
  u : State
  w : Module.Dual K State

/-- Admitted `(V, I)` pairs of a `VoltageDrivenNetwork`. -/
def VoltageDrivenNetwork.Admits {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (D : VoltageDrivenNetwork K State) (V I : K) : Prop :=
  ∃ y : State, D.M y = D.c_src - V • D.u ∧ I = D.w y

/-- The Norton equivalent source of a `VoltageDrivenNetwork`:
`I_no = w (M⁻¹ c_src)` and `G_no = w (M⁻¹ u)`. -/
def VoltageDrivenNetwork.toNorton {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (D : VoltageDrivenNetwork K State) : NortonSource K where
  I_no := D.w (D.M.symm D.c_src)
  G_no := D.w (D.M.symm D.u)

/-- **Norton's Theorem (Voltage-Driven Linear Operator Form)**: every `VoltageDrivenNetwork`
has the exact same terminal `(V, I)` behavior as `D.toNorton`. -/
theorem norton_voltageDriven {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (D : VoltageDrivenNetwork K State) (V I : K) :
    D.Admits V I ↔ D.toNorton.Admits V I := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy_eq : y = D.M.symm D.c_src - V • D.M.symm D.u := by
      calc y = D.M.symm (D.M y) := (D.M.symm_apply_apply y).symm
        _ = D.M.symm (D.c_src - V • D.u) := by rw [hy]
        _ = D.M.symm D.c_src - V • D.M.symm D.u := by simp
    simp only [NortonSource.Admits, VoltageDrivenNetwork.toNorton, hy_eq, map_sub, map_smul,
      smul_eq_mul, mul_comm V]
  · intro hI
    refine ⟨D.M.symm D.c_src - V • D.M.symm D.u, ?_, ?_⟩
    · simp
    · simp only [NortonSource.Admits, VoltageDrivenNetwork.toNorton] at hI
      simpa [map_sub, map_smul, smul_eq_mul, mul_comm] using hI

/-- A current-driven linear affine 1-port network `G x = b_src - I • p`, `V = q x`. -/
structure LinearNetwork (K State : Type*) [Field K]
    [AddCommGroup State] [Module K State] where
  G : State ≃ₗ[K] State
  b_src : State
  p : State
  q : Module.Dual K State

/-- Admitted `(V, I)` pairs of a `LinearNetwork`. -/
def LinearNetwork.Admits {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (N : LinearNetwork K State) (V I : K) : Prop :=
  ∃ x : State, N.G x = N.b_src - I • N.p ∧ V = N.q x

/-- The Norton equivalent source of a `LinearNetwork`:
`G_no = (q (G⁻¹ p))⁻¹` and `I_no = q (G⁻¹ b_src) / q (G⁻¹ p)`. -/
def LinearNetwork.toNorton {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (N : LinearNetwork K State) : NortonSource K where
  I_no := N.q (N.G.symm N.b_src) / N.q (N.G.symm N.p)
  G_no := (N.q (N.G.symm N.p))⁻¹

/-- **Norton's Theorem (Current-Driven Linear Operator Form)**: whenever the port resistance
`q (G⁻¹ p)` is nonzero, `N` has the exact same `(V, I)` behavior as `N.toNorton`. -/
theorem norton_linearNetwork {K State : Type*} [Field K] [AddCommGroup State] [Module K State]
    (N : LinearNetwork K State) (hR : N.q (N.G.symm N.p) ≠ 0) (V I : K) :
    N.Admits V I ↔ N.toNorton.Admits V I := by
  let S : TheveninModel K := ⟨N.q (N.G.symm N.b_src), N.q (N.G.symm N.p)⟩
  have hlin : N.Admits V I ↔ S.Admits V I := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_eq : x = N.G.symm N.b_src - I • N.G.symm N.p := by
        calc x = N.G.symm (N.G x) := (N.G.symm_apply_apply x).symm
          _ = N.G.symm (N.b_src - I • N.p) := by rw [hx]
          _ = N.G.symm N.b_src - I • N.G.symm N.p := by simp
      simp only [TheveninModel.Admits, S, hx_eq, map_sub, map_smul, smul_eq_mul, mul_comm I]
    · intro hV
      refine ⟨N.G.symm N.b_src - I • N.G.symm N.p, ?_, ?_⟩
      · simp
      · simp only [TheveninModel.Admits, S] at hV
        simpa [map_sub, map_smul, smul_eq_mul, mul_comm] using hV
  exact hlin.trans (thevenin_iff_norton S hR V I)

/-! ### 3. Multi-Node MNA / Schur Complement Form -/

/-- A multi-node linear network in Modified Nodal Analysis (MNA) form with 1 port node
(voltage `V`, outgoing current `I`) and `m` internal nodes (`v_int : Fin m → K`). -/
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

/-- The Norton equivalent source of an `MNANetwork`:
`I_no = i₁ - g₁₂ ⬝ᵥ (G₂₂⁻¹ *ᵥ i_int)` and `G_no = M.schur`. -/
noncomputable def MNANetwork.toNorton {K : Type*} [Field K] {m : ℕ}
    (M : MNANetwork K m) : NortonSource K where
  I_no := M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int)
  G_no := M.schur

/-- **Norton's Theorem (Multi-Node MNA / Schur Complement Form)**:
if `G₂₂` is invertible (`IsUnit M.G₂₂.det`), then `M` has the exact same `(V, I)` terminal
relation as `M.toNorton` (even when `M.schur = 0`, i.e., an ideal current source!). -/
theorem norton_mna {K : Type*} [Field K] {m : ℕ} (M : MNANetwork K m)
    (hG₂₂ : IsUnit M.G₂₂.det) (V I : K) :
    M.Admits V I ↔ M.toNorton.Admits V I := by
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
    simp only [NortonSource.Admits, MNANetwork.toNorton, MNANetwork.schur]
    calc I = M.i₁ - (M.g₁₁ * V + (dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) -
            V * dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.g₂₁))) := by rw [h1]; ring
      _ = M.i₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.i_int) -
            (M.g₁₁ - dotProduct M.g₁₂ (M.G₂₂⁻¹ *ᵥ M.g₂₁)) * V := by ring
  · intro hI
    simp only [NortonSource.Admits, MNANetwork.toNorton, MNANetwork.schur] at hI
    refine ⟨M.G₂₂⁻¹ *ᵥ (M.i_int - V • M.g₂₁), ?_, ?_⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hI]
      ring
    · calc V • M.g₂₁ + M.G₂₂ *ᵥ (M.G₂₂⁻¹ *ᵥ (M.i_int - V • M.g₂₁))
          = V • M.g₂₁ + (M.G₂₂ * M.G₂₂⁻¹) *ᵥ (M.i_int - V • M.g₂₁) := by
            rw [Matrix.mulVec_mulVec]
        _ = V • M.g₂₁ + (M.i_int - V • M.g₂₁) := by rw [hmul', Matrix.one_mulVec]
        _ = M.i_int := add_sub_cancel _ _

end Norton

end
