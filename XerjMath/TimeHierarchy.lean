module

public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time Hierarchy Theorem

This file formalizes the **Deterministic Time Hierarchy Theorem** (`Q5251122`) in computational
complexity theory over an abstract deterministic machine model `TimeHierarchy.DetModel` equipped
with:
1. Step-bounded execution `run M x t : Option Bool` (monotone in step budget `t`).
2. Self-delimiting machine encodings with arbitrary padding (`pad`, `decode`, `decode_pad`,
   `pad_length`).
3. A clocked universal diagonalizer `diag C` for any time-constructible clock `C` computing `g(n)`,
   which runs in time `O(g(n))` and simulates any machine `M` on `x` whenever
   `simConst * overhead t ≤ g(|x|)`, where `overhead t = (t + 1) * (Nat.log2 (t + 1) + 1)`.

## Main Results

* `TimeHierarchy.overhead_linear_bound`: for any constant `c ≥ 1`,
  `overhead (c * t + c) ≤ C * overhead t` for a constant `C` depending only on `c`.
* `TimeHierarchy.dtime_mono`: monotonicity of `InDTIME` under linear-bounded domination.
* `TimeHierarchy.time_hierarchy_theorem`: if `g` is time-constructible and
  `∀ c, ∃ N, ∀ n ≥ N, c * overhead (f n) < g n`, then `∃ L, InDTIME model g L ∧ ¬ InDTIME model f L`.
* `TimeHierarchy.time_hierarchy_strict_subset`: strict separation `DTIME(f) ⊊ DTIME(g)` when `f`
  is also `O(g)`.
-/

public section

namespace TimeHierarchy

/-- Universal simulation overhead for `t` steps: `(t + 1) * (Nat.log2 (t + 1) + 1)`
(matching the Hennie–Stearns `O(T log T)` deterministic multitape simulation bound). -/
def overhead (t : ℕ) : ℕ :=
  (t + 1) * (Nat.log2 (t + 1) + 1)

lemma overhead_pos (t : ℕ) : 1 ≤ overhead t := by
  unfold overhead
  have h1 : 0 < t + 1 := by omega
  have h2 : 0 < Nat.log2 (t + 1) + 1 := by omega
  exact Nat.mul_pos h1 h2

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

private lemma log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  simp only [Nat.log2_eq_log_two]
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
      have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
      have hab_lt : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
          _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; ring_nf
      have hlt : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
        (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by positivity : a * b ≠ 0)).mpr hab_lt
      omega

lemma overhead_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : overhead t₁ ≤ overhead t₂ := by
  unfold overhead
  have h1 : t₁ + 1 ≤ t₂ + 1 := by omega
  have h2 : Nat.log2 (t₁ + 1) + 1 ≤ Nat.log2 (t₂ + 1) + 1 := by
    gcongr
    exact log2_mono h1
  exact Nat.mul_le_mul h1 h2

/-- A linear-time rescaling `c * t + c` only inflates `overhead` by a constant factor
depending on `c`. -/
lemma overhead_linear_bound (c : ℕ) (hc : 1 ≤ c) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, overhead (c * t + c) ≤ C * overhead t := by
  refine ⟨(c + 1) * (Nat.log2 (c + 1) + 2), by nlinarith, fun t => ?_⟩
  unfold overhead
  have hlin : c * t + c + 1 ≤ (c + 1) * (t + 1) := by nlinarith
  have hlog1 : Nat.log2 (c * t + c + 1) ≤ Nat.log2 ((c + 1) * (t + 1)) :=
    log2_mono hlin
  have hlog2 : Nat.log2 ((c + 1) * (t + 1)) ≤ Nat.log2 (c + 1) + Nat.log2 (t + 1) + 1 :=
    log2_mul_le (c + 1) (t + 1)
  have hlog3 : Nat.log2 (c * t + c + 1) + 1 ≤
      (Nat.log2 (c + 1) + 2) * (Nat.log2 (t + 1) + 1) := by
    have hpos : 1 ≤ Nat.log2 (t + 1) + 1 := by omega
    nlinarith
  calc (c * t + c + 1) * (Nat.log2 (c * t + c + 1) + 1)
      ≤ ((c + 1) * (t + 1)) * ((Nat.log2 (c + 1) + 2) * (Nat.log2 (t + 1) + 1)) :=
        Nat.mul_le_mul hlin hlog3
    _ = ((c + 1) * (Nat.log2 (c + 1) + 2)) * ((t + 1) * (Nat.log2 (t + 1) + 1)) := by ring

/-- Abstract deterministic computation model with step-bounded execution, padding,
time-constructible clocks, and a clocked universal diagonalizer. -/
structure DetModel where
  Machine : Type
  /-- `run M x t = some b` iff machine `M` on input `x` halts in `≤ t` steps with output `b`. -/
  run : Machine → List Bool → ℕ → Option Bool
  run_mono : ∀ M x t₁ t₂ b, t₁ ≤ t₂ → run M x t₁ = some b → run M x t₂ = some b
  /-- Self-delimiting decoding of a machine from an input string. -/
  decode : List Bool → Option Machine
  /-- Padding `pad M k` encodes `M` in a string of length at least `k`. -/
  pad : Machine → ℕ → List Bool
  decode_pad : ∀ M k, decode (pad M k) = some M
  pad_length : ∀ M k, k ≤ (pad M k).length
  /-- `IsClockFor C g` means `C` is a time-constructible clock for `g`. -/
  IsClockFor : Machine → (ℕ → ℕ) → Prop
  /-- Clocked universal diagonalizer built from a time-constructible clock `C`. -/
  diag : Machine → Machine
  /-- Universal simulator constant overhead factor. -/
  simConst : ℕ
  simConst_pos : 1 ≤ simConst
  /-- `diag C` halts on every input `x` in `O(g(|x|))` steps when `C` clocks `g`. -/
  diag_halts : ∀ C g, IsClockFor C g →
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x : List Bool, ∃ b : Bool, run (diag C) x (c * g x.length + c) = some b
  /-- When `x` decodes to `M` and `M(x)` halts in `t` steps with `simConst * overhead t ≤ g(|x|)`,
  `diag C` flips the output of `M(x)`. -/
  diag_flip : ∀ C g, IsClockFor C g → ∀ x M t b,
    decode x = some M → run M x t = some b → simConst * overhead t ≤ g x.length →
    ∃ T : ℕ, run (diag C) x T = some (!b)

/-- A language `L : List Bool → Prop` is in `DTIME(f)` (for `model`) if some machine `M`
decides `L` on every input `x` within `c * f(|x|) + c` steps for some constant `c ≥ 1`. -/
def InDTIME (model : DetModel) (f : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ M : model.Machine, ∃ c : ℕ, 1 ≤ c ∧
    ∀ x : List Bool, ∃ b : Bool,
      model.run M x (c * f x.length + c) = some b ∧ (L x ↔ b = true)

/-- Monotonicity of `DTIME`: if `f(n) ≤ c₀ * g(n) + c₀` for all `n`, then
`DTIME(f) ⊆ DTIME(g)`. -/
theorem dtime_mono (model : DetModel) {f g : ℕ → ℕ} {c₀ : ℕ}
    (hfg : ∀ n, f n ≤ c₀ * g n + c₀) {L : List Bool → Prop}
    (hL : InDTIME model f L) : InDTIME model g L := by
  obtain ⟨M, c, hc, hrun⟩ := hL
  refine ⟨M, c * c₀ + c, by omega, fun x => ?_⟩
  obtain ⟨b, hrb, hLb⟩ := hrun x
  have hle : c * f x.length + c ≤ (c * c₀ + c) * g x.length + (c * c₀ + c) := by
    have := hfg x.length
    nlinarith
  exact ⟨b, model.run_mono M x _ _ b hle hrb, hLb⟩

/-- **Deterministic Time Hierarchy Theorem**:
If `g` is time-constructible (`model.IsClockFor C g`) and grows strictly faster than every
constant multiple of `overhead (f n)`, then there exists a language `L ∈ DTIME(g) \ DTIME(f)`. -/
theorem time_hierarchy_theorem (model : DetModel) {f g : ℕ → ℕ} {C : model.Machine}
    (hclock : model.IsClockFor C g)
    (hgap : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * overhead (f n) < g n) :
    ∃ L : List Bool → Prop, InDTIME model g L ∧ ¬ InDTIME model f L := by
  let L : List Bool → Prop := fun x => ∃ T : ℕ, model.run (model.diag C) x T = some true
  refine ⟨L, ?_, ?_⟩
  · -- Prove `L ∈ DTIME(g)`:
    obtain ⟨c, hc, hhalts⟩ := model.diag_halts C g hclock
    refine ⟨model.diag C, c, hc, fun x => ?_⟩
    obtain ⟨b, hrb⟩ := hhalts x
    refine ⟨b, hrb, ?_⟩
    constructor
    · rintro ⟨T, hT⟩
      rcases le_total T (c * g x.length + c) with hle | hle
      · have h1 := model.run_mono (model.diag C) x T _ true hle hT
        rw [hrb] at h1
        exact Option.some.inj h1
      · have h1 := model.run_mono (model.diag C) x _ T b hle hrb
        rw [hT] at h1
        exact (Option.some.inj h1).symm
    · intro hb
      subst hb
      exact ⟨c * g x.length + c, hrb⟩
  · -- Prove `L ∉ DTIME(f)` by diagonalization + padding:
    rintro ⟨M, c, hc, hM⟩
    obtain ⟨K, _, hK⟩ := overhead_linear_bound c hc
    obtain ⟨N, hN⟩ := hgap (model.simConst * K)
    let x := model.pad M N
    have hx_len : N ≤ x.length := model.pad_length M N
    have hx_dec : model.decode x = some M := model.decode_pad M N
    obtain ⟨b, hMb, hLb⟩ := hM x
    have hsim_le : model.simConst * overhead (c * f x.length + c) ≤ g x.length := by
      have hgap_x := hN x.length hx_len
      have hK_x := hK (f x.length)
      calc model.simConst * overhead (c * f x.length + c)
          ≤ model.simConst * (K * overhead (f x.length)) :=
            Nat.mul_le_mul_left model.simConst hK_x
        _ = (model.simConst * K) * overhead (f x.length) := by ring
        _ ≤ g x.length := Nat.le_of_lt hgap_x
    obtain ⟨T, hDT⟩ := model.diag_flip C g hclock x M (c * f x.length + c) b hx_dec hMb hsim_le
    cases b
    · -- `b = false`: `M(x) = false` so `¬ L x`, yet `diag C` outputs `true` so `L x`.
      have hLx : L x := ⟨T, hDT⟩
      have hcontra : false = true := hLb.mp hLx
      cases hcontra
    · -- `b = true`: `M(x) = true` so `L x`, yet `diag C` outputs `false` so `¬ L x`.
      have hLx : L x := hLb.mpr rfl
      obtain ⟨T', hT'⟩ := hLx
      rcases le_total T T' with hle | hle
      · have h1 := model.run_mono (model.diag C) x T T' false hle hDT
        rw [hT'] at h1
        cases Option.some.inj h1
      · have h1 := model.run_mono (model.diag C) x T' T true hle hT'
        rw [hDT] at h1
        cases Option.some.inj h1

/-- **Strict Separation Form**: under the hypotheses of `time_hierarchy_theorem` together with
`f(n) ≤ c₀ * g(n) + c₀`, `DTIME(f)` is a strict subset of `DTIME(g)`. -/
theorem time_hierarchy_strict_subset (model : DetModel) {f g : ℕ → ℕ} {C : model.Machine}
    {c₀ : ℕ} (hfg : ∀ n, f n ≤ c₀ * g n + c₀)
    (hclock : model.IsClockFor C g)
    (hgap : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * overhead (f n) < g n) :
    (∀ L, InDTIME model f L → InDTIME model g L) ∧
    (∃ L, InDTIME model g L ∧ ¬ InDTIME model f L) :=
  ⟨fun _ hL => dtime_mono model hfg hL, time_hierarchy_theorem model hclock hgap⟩

end TimeHierarchy
