module

public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space Hierarchy Theorem

This file formalizes the **Deterministic Space Hierarchy Theorem** (`Q7572588`) over an
abstract deterministic space-bounded machine model `SpaceHierarchy.SpaceModel`.

Unlike time, space-bounded machines can be simulated with **constant-factor** space overhead
`simConst * (s + 1)` while tracking a binary step counter up to `2 ^ (simConst * (g(n) + 1))`
(using `O(g(n))` space) to detect infinite loops and guarantee halting.

## Main Results

* `SpaceHierarchy.dspace_mono`: monotonicity of `InDSPACE` under linear domination.
* `SpaceHierarchy.space_hierarchy_theorem`: if `g` is space-constructible (`Nat.log2 n ≤ g n`,
  `IsSpaceClockFor C g`) and `f = o(g)` (`∀ c, ∃ N, ∀ n ≥ N, c * (f n + 1) < g n`), then there
  exists a language `L ∈ DSPACE(g) \ DSPACE(f)`.
* `SpaceHierarchy.space_hierarchy_strict_subset`: strict separation `DSPACE(f) ⊊ DSPACE(g)` when
  `f` is also `O(g)`.
-/

public section

namespace SpaceHierarchy

/-- Abstract deterministic space-bounded machine model with:
* space- and time-bounded execution `runSpace M x s t`,
* configuration-count halting bound (any halting run in space `s` halts within
  `2 ^ (stateConst M * (s + 1))` steps),
* self-delimiting machine encodings with arbitrary padding (`pad`, `decode`),
* space-constructible clocks `IsSpaceClockFor C g` (`Nat.log2 n ≤ g n`),
* a loop-detecting universal diagonalizer `diag C` running in space `O(g(n))`. -/
structure SpaceModel where
  Machine : Type
  /-- `runSpace M x s t = some b` iff `M` on `x` halts in space `≤ s` and time `≤ t`
  with output `b`. -/
  runSpace : Machine → List Bool → ℕ → ℕ → Option Bool
  runSpace_mono : ∀ M x s₁ s₂ t₁ t₂ b, s₁ ≤ s₂ → t₁ ≤ t₂ →
    runSpace M x s₁ t₁ = some b → runSpace M x s₂ t₂ = some b
  /-- Configuration-space exponent for `M`: any halting computation of `M` in space `s`
  takes at most `2 ^ (stateConst M * (s + 1))` steps. -/
  stateConst : Machine → ℕ
  stateConst_pos : ∀ M, 1 ≤ stateConst M
  space_time_bound : ∀ M x s t b, runSpace M x s t = some b →
    ∃ t' ≤ 2 ^ (stateConst M * (s + 1)), runSpace M x s t' = some b
  /-- Self-delimiting decoding and arbitrary padding. -/
  decode : List Bool → Option Machine
  pad : Machine → ℕ → List Bool
  decode_pad : ∀ M k, decode (pad M k) = some M
  pad_length : ∀ M k, k ≤ (pad M k).length
  /-- `IsSpaceClockFor C g` means `C` is a space-constructible clock for `g` (with `g n ≥ log₂ n`). -/
  IsSpaceClockFor : Machine → (ℕ → ℕ) → Prop
  clock_ge_log : ∀ C g, IsSpaceClockFor C g → ∀ n, Nat.log2 n ≤ g n
  /-- Universal space-bounded diagonalizer with binary step-counter loop detection. -/
  diag : Machine → Machine
  simConst : ℕ
  simConst_pos : 1 ≤ simConst
  /-- `diag C` halts on every input `x` using `O(g(|x|))` space. -/
  diag_halts : ∀ C g, IsSpaceClockFor C g →
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x : List Bool, ∃ b : Bool, ∃ t : ℕ,
      runSpace (diag C) x (c * g x.length + c) t = some b
  /-- If `x` decodes to `M` and `M(x)` halts in space `s` and time `t` within the simulator's
  space and step-counter bounds, then `diag C` flips `M(x)`. -/
  diag_flip : ∀ C g, IsSpaceClockFor C g → ∀ x M s t b,
    decode x = some M →
    runSpace M x s t = some b →
    simConst * (s + 1) ≤ g x.length →
    t ≤ 2 ^ (simConst * (g x.length + 1)) →
    ∃ S T : ℕ, runSpace (diag C) x S T = some (!b)

/-- A language `L : List Bool → Prop` is in `DSPACE(f)` if some machine `M` decides `L` on
every input `x` using at most `c * f(|x|) + c` space. -/
def InDSPACE (model : SpaceModel) (f : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ M : model.Machine, ∃ c : ℕ, 1 ≤ c ∧
    ∀ x : List Bool, ∃ b : Bool, ∃ t : ℕ,
      model.runSpace M x (c * f x.length + c) t = some b ∧ (L x ↔ b = true)

/-- Monotonicity of `DSPACE`: if `f(n) ≤ c₀ * g(n) + c₀` for all `n`, then
`DSPACE(f) ⊆ DSPACE(g)`. -/
theorem dspace_mono (model : SpaceModel) {f g : ℕ → ℕ} {c₀ : ℕ}
    (hfg : ∀ n, f n ≤ c₀ * g n + c₀) {L : List Bool → Prop}
    (hL : InDSPACE model f L) : InDSPACE model g L := by
  obtain ⟨M, c, hc, hrun⟩ := hL
  refine ⟨M, c * c₀ + c, by omega, fun x => ?_⟩
  obtain ⟨b, t, hrb, hLb⟩ := hrun x
  have hle : c * f x.length + c ≤ (c * c₀ + c) * g x.length + (c * c₀ + c) := by
    have := hfg x.length
    nlinarith
  exact ⟨b, t, model.runSpace_mono M x _ _ t t b hle le_rfl hrb, hLb⟩

/-- **Deterministic Space Hierarchy Theorem**:
If `g` is space-constructible (`model.IsSpaceClockFor C g`) and `f = o(g)`
(`∀ c, ∃ N, ∀ n ≥ N, c * (f n + 1) < g n`), then there exists a language
`L ∈ DSPACE(g) \ DSPACE(f)`. -/
theorem space_hierarchy_theorem (model : SpaceModel) {f g : ℕ → ℕ} {C : model.Machine}
    (hclock : model.IsSpaceClockFor C g)
    (hgap : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * (f n + 1) < g n) :
    ∃ L : List Bool → Prop, InDSPACE model g L ∧ ¬ InDSPACE model f L := by
  let L : List Bool → Prop := fun x => ∃ S T : ℕ, model.runSpace (model.diag C) x S T = some true
  refine ⟨L, ?_, ?_⟩
  · -- Prove `L ∈ DSPACE(g)`:
    obtain ⟨c, hc, hhalts⟩ := model.diag_halts C g hclock
    refine ⟨model.diag C, c, hc, fun x => ?_⟩
    obtain ⟨b, t, hrb⟩ := hhalts x
    refine ⟨b, t, hrb, ?_⟩
    constructor
    · rintro ⟨S, T, hST⟩
      have h1 := model.runSpace_mono (model.diag C) x S (max S (c * g x.length + c)) T (max T t)
        true (le_max_left _ _) (le_max_left _ _) hST
      have h2 := model.runSpace_mono (model.diag C) x (c * g x.length + c)
        (max S (c * g x.length + c)) t (max T t) b (le_max_right _ _) (le_max_right _ _) hrb
      rw [h1] at h2
      exact (Option.some.inj h2).symm
    · intro hb
      subst hb
      exact ⟨c * g x.length + c, t, hrb⟩
  · -- Prove `L ∉ DSPACE(f)` by diagonalization + padding + step-counter bound:
    rintro ⟨M, c, hc, hM⟩
    let k := model.stateConst M
    let K := max (model.simConst * (c + 1)) (k * (c + 1))
    obtain ⟨N, hN⟩ := hgap K
    let x := model.pad M N
    have hx_len : N ≤ x.length := model.pad_length M N
    have hx_dec : model.decode x = some M := model.decode_pad M N
    obtain ⟨b, t, hMb, hLb⟩ := hM x
    obtain ⟨t', ht'_le, hMt'⟩ := model.space_time_bound M x (c * f x.length + c) t b hMb
    have hgap_x : K * (f x.length + 1) < g x.length := hN x.length hx_len
    have hs_le : model.simConst * (c * f x.length + c + 1) ≤ g x.length := by
      have h1 : c * f x.length + c + 1 ≤ (c + 1) * (f x.length + 1) := by nlinarith
      have h2 : model.simConst * (c + 1) ≤ K := le_max_left _ _
      calc model.simConst * (c * f x.length + c + 1)
          ≤ model.simConst * ((c + 1) * (f x.length + 1)) :=
            Nat.mul_le_mul_left model.simConst h1
        _ = (model.simConst * (c + 1)) * (f x.length + 1) := by ring
        _ ≤ K * (f x.length + 1) := Nat.mul_le_mul_right _ h2
        _ ≤ g x.length := Nat.le_of_lt hgap_x
    have ht'_bound : t' ≤ 2 ^ (model.simConst * (g x.length + 1)) := by
      have hexp_le : k * (c * f x.length + c + 1) ≤ model.simConst * (g x.length + 1) := by
        have h1 : c * f x.length + c + 1 ≤ (c + 1) * (f x.length + 1) := by nlinarith
        have h2 : k * (c + 1) ≤ K := le_max_right _ _
        have h3 : k * (c * f x.length + c + 1) ≤ g x.length := by
          calc k * (c * f x.length + c + 1)
              ≤ k * ((c + 1) * (f x.length + 1)) := Nat.mul_le_mul_left k h1
            _ = (k * (c + 1)) * (f x.length + 1) := by ring
            _ ≤ K * (f x.length + 1) := Nat.mul_le_mul_right _ h2
            _ ≤ g x.length := Nat.le_of_lt hgap_x
        have h4 : g x.length ≤ model.simConst * (g x.length + 1) := by
          have := model.simConst_pos
          nlinarith
        exact le_trans h3 h4
      exact le_trans ht'_le (Nat.pow_le_pow_right (by norm_num) hexp_le)
    obtain ⟨S, T, hDT⟩ := model.diag_flip C g hclock x M (c * f x.length + c) t' b
      hx_dec hMt' hs_le ht'_bound
    cases b
    · have hLx : L x := ⟨S, T, hDT⟩
      have hcontra : false = true := hLb.mp hLx
      cases hcontra
    · have hLx : L x := hLb.mpr rfl
      obtain ⟨S', T', hT'⟩ := hLx
      have h1 := model.runSpace_mono (model.diag C) x S (max S S') T (max T T')
        false (le_max_left _ _) (le_max_left _ _) hDT
      have h2 := model.runSpace_mono (model.diag C) x S' (max S S') T' (max T T')
        true (le_max_right _ _) (le_max_right _ _) hT'
      rw [h1] at h2
      cases Option.some.inj h2

/-- **Strict Separation Form**: under the hypotheses of `space_hierarchy_theorem` together with
`f(n) ≤ c₀ * g(n) + c₀`, `DSPACE(f)` is a strict subset of `DSPACE(g)`. -/
theorem space_hierarchy_strict_subset (model : SpaceModel) {f g : ℕ → ℕ} {C : model.Machine}
    {c₀ : ℕ} (hfg : ∀ n, f n ≤ c₀ * g n + c₀)
    (hclock : model.IsSpaceClockFor C g)
    (hgap : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * (f n + 1) < g n) :
    (∀ L, InDSPACE model f L → InDSPACE model g L) ∧
    (∃ L, InDSPACE model g L ∧ ¬ InDSPACE model f L) :=
  ⟨fun _ hL => dspace_mono model hfg hL, space_hierarchy_theorem model hclock hgap⟩

end SpaceHierarchy
