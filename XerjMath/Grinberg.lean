module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grinberg's Theorem

This file formalizes **Grinberg's theorem** (`Q5609384`), a necessary condition for a finite
planar map (plane graph) to admit a Hamiltonian cycle, together with its grouped-by-face-size
form and its famous modular non-Hamiltonicity criterion (used to prove non-Hamiltonicity of
Tutte's graph and Grinberg's graphs).

## Main Definitions

* `Grinberg.HamiltonianPlaneMap`: a finite plane map on `n` vertices equipped with a
  Hamiltonian cycle partitioning its faces into disjoint sets `facesIn` and `facesOut`, with
  `chordsIn` and `chordsOut` diagonal chords inside and outside the cycle, satisfying
  `|facesIn| = chordsIn + 1`, `|facesOut| = chordsOut + 1`,
  `∑_{f ∈ facesIn} deg(f) = n + 2 * chordsIn`, and
  `∑_{f ∈ facesOut} deg(f) = n + 2 * chordsOut`.

## Main Results

* `Grinberg.HamiltonianPlaneMap.euler_formula`: `n + |F| = |E| + 2`.
* `Grinberg.HamiltonianPlaneMap.grinberg_in` and `grinberg_out`:
  `∑_{f ∈ F_in} (deg(f) - 2) = n - 2 = ∑_{f ∈ F_out} (deg(f) - 2)`.
* `Grinberg.HamiltonianPlaneMap.grinberg_theorem`: **Grinberg's theorem** —
  `∑_{f ∈ F_in} (deg(f) - 2 : ℤ) = ∑_{f ∈ F_out} (deg(f) - 2 : ℤ)`.
* `Grinberg.HamiltonianPlaneMap.grinberg_grouped`: grouped-by-face-degree form
  `∑_k (k - 2) * (f'_k - f''_k) = 0`.
* `Grinberg.grinberg_finset`: unpacked `Finset` form of Grinberg's theorem.
* `Grinberg.no_hamiltonianPlaneMap_of_unique_face_not_dvd`: general modular non-Hamiltonicity
  criterion (if all faces except one satisfy `m ∣ deg(f) - 2`, no Hamiltonian cycle exists).
* `Grinberg.no_hamiltonianPlaneMap_of_unique_face_not_mod_three`: classic mod-3 corollary
  (if all faces except one have degree `≡ 2 (mod 3)`, no Hamiltonian cycle exists).
-/

public section

namespace Grinberg

/-- A finite planar map on `n` vertices equipped with a Hamiltonian cycle `C` that partitions
its faces into disjoint interior faces `facesIn` and exterior faces `facesOut`. -/
structure HamiltonianPlaneMap (ι : Type*) [DecidableEq ι] where
  n : ℕ
  facesIn : Finset ι
  facesOut : Finset ι
  deg : ι → ℕ
  chordsIn : ℕ
  chordsOut : ℕ
  disjoint_faces : Disjoint facesIn facesOut
  card_facesIn : facesIn.card = chordsIn + 1
  card_facesOut : facesOut.card = chordsOut + 1
  sum_deg_facesIn : ∑ f ∈ facesIn, deg f = n + 2 * chordsIn
  sum_deg_facesOut : ∑ f ∈ facesOut, deg f = n + 2 * chordsOut

namespace HamiltonianPlaneMap

variable {ι : Type*} [DecidableEq ι] (M : HamiltonianPlaneMap ι)

/-- The number of interior faces of degree `k`. -/
def countIn (k : ℕ) : ℕ :=
  (M.facesIn.filter (fun f => M.deg f = k)).card

/-- The number of exterior faces of degree `k`. -/
def countOut (k : ℕ) : ℕ :=
  (M.facesOut.filter (fun f => M.deg f = k)).card

/-- Euler's formula `V - E + F = 2` (written in `ℕ` as `V + F = E + 2`) for a Hamiltonian
plane map, where `E = n + chordsIn + chordsOut` and `F = |facesIn| + |facesOut|`. -/
theorem euler_formula :
    M.n + (M.facesIn.card + M.facesOut.card) = (M.n + M.chordsIn + M.chordsOut) + 2 := by
  rw [M.card_facesIn, M.card_facesOut]
  omega

/-- Interior half of Grinberg's identity: `∑_{f ∈ F_in} (deg(f) - 2) = n - 2`. -/
theorem grinberg_in :
    ∑ f ∈ M.facesIn, ((M.deg f : ℤ) - 2) = (M.n : ℤ) - 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum : ∑ f ∈ M.facesIn, (M.deg f : ℤ) = (M.n : ℤ) + 2 * (M.chordsIn : ℤ) := by
    exact_mod_cast M.sum_deg_facesIn
  have hcard : (M.facesIn.card : ℤ) = (M.chordsIn : ℤ) + 1 := by
    exact_mod_cast M.card_facesIn
  rw [hsum, hcard]
  ring

/-- Exterior half of Grinberg's identity: `∑_{f ∈ F_out} (deg(f) - 2) = n - 2`. -/
theorem grinberg_out :
    ∑ f ∈ M.facesOut, ((M.deg f : ℤ) - 2) = (M.n : ℤ) - 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum : ∑ f ∈ M.facesOut, (M.deg f : ℤ) = (M.n : ℤ) + 2 * (M.chordsOut : ℤ) := by
    exact_mod_cast M.sum_deg_facesOut
  have hcard : (M.facesOut.card : ℤ) = (M.chordsOut : ℤ) + 1 := by
    exact_mod_cast M.card_facesOut
  rw [hsum, hcard]
  ring

/-- **Grinberg's Theorem**: in any Hamiltonian plane map,
`∑_{f ∈ F_in} (deg(f) - 2) = ∑_{f ∈ F_out} (deg(f) - 2)`. -/
theorem grinberg_theorem :
    ∑ f ∈ M.facesIn, ((M.deg f : ℤ) - 2) = ∑ f ∈ M.facesOut, ((M.deg f : ℤ) - 2) :=
  M.grinberg_in.trans M.grinberg_out.symm

/-- Helper: grouping a sum over faces by face degree `k ∈ K`. -/
private lemma sum_faces_eq_sum_deg {F : Finset ι} {K : Finset ℕ}
    (hK : ∀ f ∈ F, M.deg f ∈ K) :
    ∑ f ∈ F, ((M.deg f : ℤ) - 2) =
    ∑ k ∈ K, ((k : ℤ) - 2) * ((F.filter (fun f => M.deg f = k)).card : ℤ) := by
  have hfiber : ∑ f ∈ F, ((M.deg f : ℤ) - 2) =
      ∑ k ∈ K, ∑ f ∈ F.filter (fun f => M.deg f = k), ((M.deg f : ℤ) - 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hK]
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro k _
  have hconst : ∑ f ∈ F.filter (fun f => M.deg f = k), ((M.deg f : ℤ) - 2) =
      ∑ _f ∈ F.filter (fun f => M.deg f = k), ((k : ℤ) - 2) := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [(Finset.mem_filter.mp hf).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Grinberg's Theorem (grouped-by-face-size form)**:
for any finite set `K : Finset ℕ` containing all face degrees (in particular
`(M.facesIn ∪ M.facesOut).image M.deg`),
`∑_{k ∈ K} (k - 2) * (f'_k - f''_k) = 0`. -/
theorem grinberg_grouped (K : Finset ℕ)
    (hK_in : ∀ f ∈ M.facesIn, M.deg f ∈ K)
    (hK_out : ∀ f ∈ M.facesOut, M.deg f ∈ K) :
    ∑ k ∈ K, ((k : ℤ) - 2) * ((M.countIn k : ℤ) - (M.countOut k : ℤ)) = 0 := by
  have hin : ∑ f ∈ M.facesIn, ((M.deg f : ℤ) - 2) =
      ∑ k ∈ K, ((k : ℤ) - 2) * (M.countIn k : ℤ) :=
    M.sum_faces_eq_sum_deg hK_in
  have hout : ∑ f ∈ M.facesOut, ((M.deg f : ℤ) - 2) =
      ∑ k ∈ K, ((k : ℤ) - 2) * (M.countOut k : ℤ) :=
    M.sum_faces_eq_sum_deg hK_out
  have hsub :
      ∑ k ∈ K, ((k : ℤ) - 2) * ((M.countIn k : ℤ) - (M.countOut k : ℤ)) =
      (∑ k ∈ K, ((k : ℤ) - 2) * (M.countIn k : ℤ)) -
      (∑ k ∈ K, ((k : ℤ) - 2) * (M.countOut k : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsub, ← hin, ← hout, M.grinberg_theorem, sub_self]

/-- **Grinberg's Theorem (canonical grouped form over all occurring face degrees)**. -/
theorem grinberg_grouped_image :
    ∑ k ∈ (M.facesIn ∪ M.facesOut).image M.deg,
      ((k : ℤ) - 2) * ((M.countIn k : ℤ) - (M.countOut k : ℤ)) = 0 :=
  M.grinberg_grouped _
    (fun _f hf => Finset.mem_image_of_mem M.deg (Finset.mem_union_left _ hf))
    (fun _f hf => Finset.mem_image_of_mem M.deg (Finset.mem_union_right _ hf))

end HamiltonianPlaneMap

/-- **Grinberg's Theorem (unpacked `Finset` form)**:
given finite sets of interior faces `F_in` and exterior faces `F_out` with
`|F_in| = d_in + 1`, `|F_out| = d_out + 1`, `∑_{f ∈ F_in} deg f = n + 2 d_in`, and
`∑_{f ∈ F_out} deg f = n + 2 d_out`, we have
`∑_{f ∈ F_in} (deg f - 2 : ℤ) = ∑_{f ∈ F_out} (deg f - 2 : ℤ)`. -/
theorem grinberg_finset {ι : Type*} [DecidableEq ι]
    (n d_in d_out : ℕ) (F_in F_out : Finset ι) (deg : ι → ℕ)
    (hcard_in : F_in.card = d_in + 1)
    (hcard_out : F_out.card = d_out + 1)
    (hsum_in : ∑ f ∈ F_in, deg f = n + 2 * d_in)
    (hsum_out : ∑ f ∈ F_out, deg f = n + 2 * d_out) :
    ∑ f ∈ F_in, ((deg f : ℤ) - 2) = ∑ f ∈ F_out, ((deg f : ℤ) - 2) := by
  have hin : ∑ f ∈ F_in, ((deg f : ℤ) - 2) = (n : ℤ) - 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ f ∈ F_in, (deg f : ℤ) = (n : ℤ) + 2 * (d_in : ℤ) := by exact_mod_cast hsum_in
    have h2 : (F_in.card : ℤ) = (d_in : ℤ) + 1 := by exact_mod_cast hcard_in
    rw [h1, h2]; ring
  have hout : ∑ f ∈ F_out, ((deg f : ℤ) - 2) = (n : ℤ) - 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ f ∈ F_out, (deg f : ℤ) = (n : ℤ) + 2 * (d_out : ℤ) := by exact_mod_cast hsum_out
    have h2 : (F_out.card : ℤ) = (d_out : ℤ) + 1 := by exact_mod_cast hcard_out
    rw [h1, h2]; ring
  exact hin.trans hout.symm

/-- **Modular Non-Hamiltonicity Criterion (corollary of Grinberg's theorem)**:
If a planar map's faces `F` contain a unique face `f₀ ∈ F` such that `¬ (m ∣ (deg f₀ : ℤ) - 2)`
while every other face `f ∈ F \ {f₀}` satisfies `m ∣ (deg f : ℤ) - 2`, then no Hamiltonian
cycle can partition `F` into interior and exterior faces. -/
theorem no_hamiltonianPlaneMap_of_unique_face_not_dvd {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (deg : ι → ℕ) (m : ℤ) (f₀ : ι) (hf₀ : f₀ ∈ F)
    (hnot : ¬ m ∣ ((deg f₀ : ℤ) - 2))
    (hother : ∀ f ∈ F, f ≠ f₀ → m ∣ ((deg f : ℤ) - 2)) :
    ¬ ∃ M : HamiltonianPlaneMap ι, M.facesIn ∪ M.facesOut = F ∧ M.deg = deg := by
  rintro ⟨M, hF, hdeg⟩
  have hgrin : ∑ f ∈ M.facesIn, ((deg f : ℤ) - 2) = ∑ f ∈ M.facesOut, ((deg f : ℤ) - 2) := by
    simpa [hdeg] using M.grinberg_theorem
  have hf₀_mem : f₀ ∈ M.facesIn ∪ M.facesOut := hF.symm ▸ hf₀
  rcases Finset.mem_union.mp hf₀_mem with hf₀_in | hf₀_out
  · -- `f₀ ∈ M.facesIn`, so `f₀ ∉ M.facesOut`
    have hf₀_not_out : f₀ ∉ M.facesOut := Finset.disjoint_left.mp M.disjoint_faces hf₀_in
    have hdvd_out : m ∣ ∑ f ∈ M.facesOut, ((deg f : ℤ) - 2) :=
      Finset.dvd_sum fun f hf =>
        hother f (hF ▸ Finset.mem_union_right _ hf) (fun h => hf₀_not_out (h ▸ hf))
    have hdvd_in : m ∣ ∑ f ∈ M.facesIn, ((deg f : ℤ) - 2) := hgrin ▸ hdvd_out
    have hsplit : ∑ f ∈ M.facesIn, ((deg f : ℤ) - 2) =
        ((deg f₀ : ℤ) - 2) + ∑ f ∈ M.facesIn.erase f₀, ((deg f : ℤ) - 2) :=
      (Finset.add_sum_erase _ _ hf₀_in).symm
    have hdvd_er : m ∣ ∑ f ∈ M.facesIn.erase f₀, ((deg f : ℤ) - 2) :=
      Finset.dvd_sum fun f hf => by
        obtain ⟨hne, hf_in⟩ := Finset.mem_erase.mp hf
        exact hother f (hF ▸ Finset.mem_union_left _ hf_in) hne
    rw [hsplit] at hdvd_in
    exact hnot ((dvd_add_left hdvd_er).mp hdvd_in)
  · -- `f₀ ∈ M.facesOut`, so `f₀ ∉ M.facesIn`
    have hf₀_not_in : f₀ ∉ M.facesIn := Finset.disjoint_right.mp M.disjoint_faces hf₀_out
    have hdvd_in : m ∣ ∑ f ∈ M.facesIn, ((deg f : ℤ) - 2) :=
      Finset.dvd_sum fun f hf =>
        hother f (hF ▸ Finset.mem_union_left _ hf) (fun h => hf₀_not_in (h ▸ hf))
    have hdvd_out : m ∣ ∑ f ∈ M.facesOut, ((deg f : ℤ) - 2) := hgrin.symm ▸ hdvd_in
    have hsplit : ∑ f ∈ M.facesOut, ((deg f : ℤ) - 2) =
        ((deg f₀ : ℤ) - 2) + ∑ f ∈ M.facesOut.erase f₀, ((deg f : ℤ) - 2) :=
      (Finset.add_sum_erase _ _ hf₀_out).symm
    have hdvd_er : m ∣ ∑ f ∈ M.facesOut.erase f₀, ((deg f : ℤ) - 2) :=
      Finset.dvd_sum fun f hf => by
        obtain ⟨hne, hf_out⟩ := Finset.mem_erase.mp hf
        exact hother f (hF ▸ Finset.mem_union_right _ hf_out) hne
    rw [hsplit] at hdvd_out
    exact hnot ((dvd_add_left hdvd_er).mp hdvd_out)

/-- **Classic Mod-3 Non-Hamiltonicity Criterion (Grinberg 1968)**:
If every face of a planar map except one has degree `≡ 2 (mod 3)`, and the remaining face
has degree `≢ 2 (mod 3)`, then the planar map is not Hamiltonian. -/
theorem no_hamiltonianPlaneMap_of_unique_face_not_mod_three {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (deg : ι → ℕ) (f₀ : ι) (hf₀ : f₀ ∈ F)
    (hnot : ¬ (deg f₀ % 3 = 2))
    (hother : ∀ f ∈ F, f ≠ f₀ → deg f % 3 = 2) :
    ¬ ∃ M : HamiltonianPlaneMap ι, M.facesIn ∪ M.facesOut = F ∧ M.deg = deg := by
  apply no_hamiltonianPlaneMap_of_unique_face_not_dvd F deg 3 f₀ hf₀
  · intro h
    obtain ⟨k, hk⟩ := h
    apply hnot
    omega
  · intro f hf hne
    have hmod := hother f hf hne
    exact ⟨((deg f : ℤ) - 2) / 3, by omega⟩

end Grinberg
