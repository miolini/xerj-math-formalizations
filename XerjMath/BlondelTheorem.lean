module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Blondel's Theorem

This file formalizes **Blondel's theorem** (`Q4927458`, André Blondel 1893) for polyphase
and general `N`-conductor electrical networks:

In any `N`-conductor system (`N ≥ 1`, or more generally any finite conductor set `ι`) whose
currents satisfy Kirchhoff's current law `∑ k, i k = 0`, the total power delivered to the
network can be measured using `N - 1` wattmeters by choosing any conductor `r` as the
common potential reference:
`∑ k, v k * i k = ∑ k ∈ Finset.univ.erase r, (v k - v r) * i k`.

We formalize:
1. **General algebraic / instantaneous form** over any commutative ring `R` (and `ℝ`):
   * `BlondelTheorem.blondel_theorem`: `∑ k, v k * i k = ∑ k ∈ Finset.univ.erase r, (v k - v r) * i k`.
   * `BlondelTheorem.blondel_potential_shift`: invariance under arbitrary reference potential shift
     `v ↦ (fun k => v k + c)`.
2. **Complex AC phasor form** (`V, I : ι → ℂ`, `∑ k, I k = 0`):
   * `BlondelTheorem.blondel_phasor_complex`: complex apparent power `∑ k, V k * star (I k)`
     equals `∑ k ∈ Finset.univ.erase r, (V k - V r) * star (I k)`.
   * `BlondelTheorem.blondel_ac_active_power` and `blondel_ac_reactive_power`: active power
     `∑ k, (V k * star (I k)).re` and reactive power `∑ k, (V k * star (I k)).im` measured by
     `N - 1` wattmeters / varmeters.
3. **Three-phase two-wattmeter method** (`Fin 3`):
   * `BlondelTheorem.two_wattmeter_method`: when `i 0 + i 1 + i 2 = 0`,
     `v 0 * i 0 + v 1 * i 1 + v 2 * i 2 = (v 0 - v 2) * i 0 + (v 1 - v 2) * i 1`.
-/

public section

namespace BlondelTheorem

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Total instantaneous power `∑ k, v k * i k` in a multi-conductor network. -/
def totalPower (v i : ι → R) : R :=
  ∑ k : ι, v k * i k

/-- Power measured by `|ι| - 1` wattmeters with common reference conductor `r : ι`. -/
def relativePower (v i : ι → R) (r : ι) : R :=
  ∑ k ∈ Finset.univ.erase r, (v k - v r) * i k

omit [DecidableEq ι] in
/-- **Potential-Shift Invariance**: under Kirchhoff's current law `∑ k, i k = 0`, shifting all
node potentials by a constant `c` leaves total power unchanged. -/
theorem blondel_potential_shift (v i : ι → R) (hkcl : ∑ k : ι, i k = 0) (c : R) :
    totalPower (fun k => v k + c) i = totalPower v i := by
  unfold totalPower
  have h : ∑ k : ι, (v k + c) * i k = (∑ k : ι, v k * i k) + c * ∑ k : ι, i k := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h, hkcl, mul_zero, add_zero]

omit [DecidableEq ι] in
/-- **Blondel's Theorem (all-conductors difference form)**:
Under Kirchhoff's current law `∑ k, i k = 0`, for any reference conductor `r`,
`∑ k, v k * i k = ∑ k, (v k - v r) * i k`. -/
theorem blondel_theorem_all (v i : ι → R) (hkcl : ∑ k : ι, i k = 0) (r : ι) :
    totalPower v i = ∑ k : ι, (v k - v r) * i k := by
  have h := blondel_potential_shift v i hkcl (-v r)
  simpa [totalPower, sub_eq_add_neg] using h.symm

/-- **Blondel's Theorem (`N - 1` wattmeters form)**:
In any finite-conductor electrical system satisfying Kirchhoff's current law `∑ k, i k = 0`,
for any choice of reference conductor `r : ι`, the total power equals the sum of the
`(v k - v r) * i k` readings over the remaining `|ι| - 1` conductors. -/
theorem blondel_theorem (v i : ι → R) (hkcl : ∑ k : ι, i k = 0) (r : ι) :
    totalPower v i = relativePower v i r := by
  rw [blondel_theorem_all v i hkcl r]
  unfold relativePower
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset ι)
    (fun k => (v k - v r) * i k) (Finset.mem_univ r)
  rw [← hsplit, sub_self, zero_mul, zero_add]

/-- **Blondel's Theorem (`Fin N` form)**:
For `N ≥ 1` conductors with potentials `v : Fin N → ℝ`, currents `i : Fin N → ℝ` satisfying
`∑ k, i k = 0`, and any reference conductor `r : Fin N`, total instantaneous power equals
`∑ k ∈ Finset.univ.erase r, (v k - v r) * i k`. -/
theorem blondel_theorem_fin {N : ℕ} (v i : Fin N → ℝ) (hkcl : ∑ k : Fin N, i k = 0)
    (r : Fin N) :
    ∑ k : Fin N, v k * i k = ∑ k ∈ Finset.univ.erase r, (v k - v r) * i k :=
  blondel_theorem v i hkcl r

/-- **Three-Phase Two-Wattmeter Method**:
For a 3-wire system (`i 0 + i 1 + i 2 = 0`), two wattmeters referenced to phase 2 measure
the exact total power: `v 0 * i 0 + v 1 * i 1 + v 2 * i 2 = (v 0 - v 2) * i 0 + (v 1 - v 2) * i 1`. -/
theorem two_wattmeter_method (v i : Fin 3 → R) (hkcl : i 0 + i 1 + i 2 = 0) :
    v 0 * i 0 + v 1 * i 1 + v 2 * i 2 = (v 0 - v 2) * i 0 + (v 1 - v 2) * i 1 := by
  have h1 : i 2 = -(i 0 + i 1) := by
    calc i 2 = (i 0 + i 1 + i 2) - (i 0 + i 1) := by ring
      _ = 0 - (i 0 + i 1) := by rw [hkcl]
      _ = -(i 0 + i 1) := zero_sub _
  rw [h1]
  ring

end CommRing

section ACPhasor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex apparent power `∑ k, V k * star (I k)` in an AC phasor network. -/
def complexPower (V I : ι → ℂ) : ℂ :=
  ∑ k : ι, V k * star (I k)

/-- Active (average) AC power `∑ k, (V k * star (I k)).re`. -/
def activePower (V I : ι → ℂ) : ℝ :=
  ∑ k : ι, (V k * star (I k)).re

/-- Reactive AC power `∑ k, (V k * star (I k)).im`. -/
def reactivePower (V I : ι → ℂ) : ℝ :=
  ∑ k : ι, (V k * star (I k)).im

/-- **Blondel's Theorem (Complex AC Phasor Form)**:
If the phasor currents satisfy Kirchhoff's current law `∑ k, I k = 0`, then for any
reference conductor `r : ι`, the total complex apparent power equals
`∑ k ∈ Finset.univ.erase r, (V k - V r) * star (I k)`. -/
theorem blondel_phasor_complex (V I : ι → ℂ) (hkcl : ∑ k : ι, I k = 0) (r : ι) :
    complexPower V I = ∑ k ∈ Finset.univ.erase r, (V k - V r) * star (I k) := by
  have hconj : ∑ k : ι, star (I k) = 0 := by
    rw [← star_sum, hkcl, star_zero]
  exact blondel_theorem V (fun k => star (I k)) hconj r

/-- **Blondel's Theorem (AC Active Power)**:
Under `∑ k, I k = 0`, total active AC power equals the sum of active power readings
`((V k - V r) * star (I k)).re` across `|ι| - 1` wattmeters. -/
theorem blondel_ac_active_power (V I : ι → ℂ) (hkcl : ∑ k : ι, I k = 0) (r : ι) :
    activePower V I = ∑ k ∈ Finset.univ.erase r, ((V k - V r) * star (I k)).re := by
  have h := congr_arg Complex.re (blondel_phasor_complex V I hkcl r)
  simpa [activePower, complexPower, Complex.re_sum] using h

/-- **Blondel's Theorem (AC Reactive Power)**:
Under `∑ k, I k = 0`, total reactive AC power equals the sum of reactive power readings
`((V k - V r) * star (I k)).im` across `|ι| - 1` varmeters. -/
theorem blondel_ac_reactive_power (V I : ι → ℂ) (hkcl : ∑ k : ι, I k = 0) (r : ι) :
    reactivePower V I = ∑ k ∈ Finset.univ.erase r, ((V k - V r) * star (I k)).im := by
  have h := congr_arg Complex.im (blondel_phasor_complex V I hkcl r)
  simpa [reactivePower, complexPower, Complex.im_sum] using h

omit [DecidableEq ι] in
/-- **AC Potential-Shift Invariance**:
Under `∑ k, I k = 0`, shifting all phasor potentials by `c : ℂ` preserves complex, active,
and reactive power. -/
theorem blondel_ac_potential_shift (V I : ι → ℂ) (hkcl : ∑ k : ι, I k = 0) (c : ℂ) :
    complexPower (fun k => V k + c) I = complexPower V I ∧
    activePower (fun k => V k + c) I = activePower V I ∧
    reactivePower (fun k => V k + c) I = reactivePower V I := by
  have hconj : ∑ k : ι, star (I k) = 0 := by
    rw [← star_sum, hkcl, star_zero]
  have hc : complexPower (fun k => V k + c) I = complexPower V I :=
    blondel_potential_shift V (fun k => star (I k)) hconj c
  refine ⟨hc, ?_, ?_⟩
  · have hre := congr_arg Complex.re hc
    simpa [activePower, complexPower, Complex.re_sum] using hre
  · have him := congr_arg Complex.im hc
    simpa [reactivePower, complexPower, Complex.im_sum] using him

end ACPhasor

end BlondelTheorem
