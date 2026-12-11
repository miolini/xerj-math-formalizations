module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Platonic solids

This file proves the classification of the five Platonic solids (`Q188745` in the Xerj Math
observatory / Mathlib 1000+ list):

* `PlatonicSolids.schlafli_classification`: A tuple `(p, q, V, E, F)` of natural numbers satisfies
  the Platonic Schläfli–Euler equations (`3 ≤ p`, `3 ≤ q`, `p * F = 2 * E`, `q * V = 2 * E`,
  `(V : ℤ) - E + F = 2`) if and only if it is one of the 5 Platonic solids:
  `(3, 3, 4, 6, 4)` (tetrahedron), `(4, 3, 8, 12, 6)` (cube), `(3, 4, 6, 12, 8)` (octahedron),
  `(5, 3, 20, 30, 12)` (dodecahedron), or `(3, 5, 12, 30, 20)` (icosahedron).
* `PlatonicSolids.exists_geometric_realization`: Conversely, for every tuple `(p, q, V, E, F)`
  satisfying the Platonic Schläfli–Euler equations, there exists a connected `q`-regular
  `SimpleGraph (Fin V)` with `E` edges and an injective 3D spherical embedding
  `coords : Fin V → Fin 3 → ℝ` (all vertices on a sphere of constant squared radius `Rsq > 0`)
  whose adjacency relation is precisely equality of squared Euclidean distance to a constant
  `edgeLenSq > 0`.
-/

namespace PlatonicSolids

section ZPhi

/-- Elements of `ℤ[φ]` represented as `(a, b)` standing for `a + b * φ`, where
`φ = goldenRatio = (1 + √5) / 2` satisfies `φ ^ 2 = φ + 1`. -/
private abbrev ZPhi := ℤ × ℤ

private def zphiSub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)

private def zphiAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)

/-- Squaring in `ℤ[φ]`: `(a + b φ)^2 = (a^2 + b^2) + (2 a b + b^2) φ`. -/
private def zphiSq (x : ZPhi) : ZPhi := (x.1 * x.1 + x.2 * x.2, 2 * x.1 * x.2 + x.2 * x.2)

/-- Squared norm of a 3D vector over `ℤ[φ]`. -/
private def zphiNormSq (v : ZPhi × ZPhi × ZPhi) : ZPhi :=
  zphiAdd (zphiAdd (zphiSq v.1) (zphiSq v.2.1)) (zphiSq v.2.2)

/-- Squared distance between two 3D vectors over `ℤ[φ]`. -/
private def zphiDistSq (u v : ZPhi × ZPhi × ZPhi) : ZPhi :=
  zphiNormSq (zphiSub u.1 v.1, zphiSub u.2.1 v.2.1, zphiSub u.2.2 v.2.2)

/-- Evaluation of `ℤ[φ]` into `ℝ` via `φ = Real.goldenRatio`. -/
private noncomputable def zphiToReal (x : ZPhi) : ℝ :=
  (x.1 : ℝ) + (x.2 : ℝ) * Real.goldenRatio

private lemma zphiToReal_sub (x y : ZPhi) :
    zphiToReal (zphiSub x y) = zphiToReal x - zphiToReal y := by
  simp only [zphiToReal, zphiSub, Int.cast_sub]
  ring

private lemma zphiToReal_add (x y : ZPhi) :
    zphiToReal (zphiAdd x y) = zphiToReal x + zphiToReal y := by
  simp only [zphiToReal, zphiAdd, Int.cast_add]
  ring

private lemma zphiToReal_sq (x : ZPhi) :
    zphiToReal (zphiSq x) = (zphiToReal x) ^ 2 := by
  simp only [zphiToReal, zphiSq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  calc
    (x.1 : ℝ) * (x.1 : ℝ) + (x.2 : ℝ) * (x.2 : ℝ) +
        (2 * (x.1 : ℝ) * (x.2 : ℝ) + (x.2 : ℝ) * (x.2 : ℝ)) * Real.goldenRatio
      = (x.1 : ℝ) ^ 2 + 2 * (x.1 : ℝ) * (x.2 : ℝ) * Real.goldenRatio +
          (x.2 : ℝ) ^ 2 * (Real.goldenRatio + 1) := by ring
    _ = (x.1 : ℝ) ^ 2 + 2 * (x.1 : ℝ) * (x.2 : ℝ) * Real.goldenRatio +
          (x.2 : ℝ) ^ 2 * Real.goldenRatio ^ 2 := by rw [← hsq]
    _ = ((x.1 : ℝ) + (x.2 : ℝ) * Real.goldenRatio) ^ 2 := by ring

/-- `zphiToReal` is injective because `Real.goldenRatio` is irrational. -/
private lemma zphiToReal_injective : Function.Injective zphiToReal := by
  intro x y hxy
  have hdiff : ((x.1 - y.1 : ℤ) : ℝ) + ((x.2 - y.2 : ℤ) : ℝ) * Real.goldenRatio = 0 := by
    simp only [zphiToReal] at hxy
    push_cast
    linarith
  by_cases hb : x.2 = y.2
  · have ha : x.1 = y.1 := by
      rw [hb, sub_self, Int.cast_zero, zero_mul, add_zero] at hdiff
      have hsub : x.1 - y.1 = 0 := Int.cast_eq_zero.mp hdiff
      omega
    exact Prod.ext ha hb
  · exfalso
    have hb0 : ((x.2 - y.2 : ℤ) : ℝ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hb)
    have hrat : Real.goldenRatio = ((-(x.1 - y.1) / (x.2 - y.2) : ℚ) : ℝ) := by
      push_cast at hb0 hdiff ⊢
      rw [eq_div_iff hb0]
      linarith
    exact Real.goldenRatio_irrational ⟨-(x.1 - y.1) / (x.2 - y.2), hrat.symm⟩

private noncomputable def zphiVecToReal (v : ZPhi × ZPhi × ZPhi) : Fin 3 → ℝ
  | ⟨0, _⟩ => zphiToReal v.1
  | ⟨1, _⟩ => zphiToReal v.2.1
  | ⟨2, _⟩ => zphiToReal v.2.2

private lemma sum_sq_zphiVecToReal (v : ZPhi × ZPhi × ZPhi) :
    ∑ k : Fin 3, (zphiVecToReal v k) ^ 2 = zphiToReal (zphiNormSq v) := by
  rw [Fin.sum_univ_three]
  simp only [zphiVecToReal, zphiNormSq, zphiToReal_add, zphiToReal_sq]

private lemma sum_sub_sq_zphiVecToReal (u v : ZPhi × ZPhi × ZPhi) :
    ∑ k : Fin 3, (zphiVecToReal u k - zphiVecToReal v k) ^ 2 = zphiToReal (zphiDistSq u v) := by
  rw [Fin.sum_univ_three]
  simp only [zphiVecToReal, zphiDistSq, zphiNormSq, zphiToReal_add, zphiToReal_sq, zphiToReal_sub]

/-- Build a `SimpleGraph (Fin V)` from `ℤ[φ]` coordinates and target squared edge length `d`. -/
private def zphiGraph {V : ℕ} (pts : Fin V → ZPhi × ZPhi × ZPhi) (d : ZPhi) :
    SimpleGraph (Fin V) where
  Adj i j := i ≠ j ∧ zphiDistSq (pts i) (pts j) = d
  symm := ⟨by
    intro i j ⟨hne, hdist⟩
    refine ⟨hne.symm, ?_⟩
    have hsym : ∀ a b : ZPhi, zphiSq (zphiSub b a) = zphiSq (zphiSub a b) := by
      intro a b
      simp only [zphiSq, zphiSub, Prod.mk.injEq]
      constructor <;> ring
    simpa [zphiDistSq, zphiNormSq, hsym] using hdist⟩
  loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩

private instance zphiGraph_decidableRel {V : ℕ} (pts : Fin V → ZPhi × ZPhi × ZPhi) (d : ZPhi) :
    DecidableRel (zphiGraph pts d).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ zphiDistSq (pts i) (pts j) = d))

/-- Reachability witness for finite `SimpleGraph (Fin V)`: if every vertex is within `k` steps of
vertex `0`, then the graph is connected. -/
private def adjPow {V : ℕ} [NeZero V] (G : SimpleGraph (Fin V)) [DecidableRel G.Adj] :
    ℕ → Fin V → Bool
  | 0, i => i == 0
  | k + 1, i => adjPow G k i || (List.finRange V).any (fun j => adjPow G k j && decide (G.Adj j i))

private lemma reachable_of_adjPow {V : ℕ} [NeZero V] (G : SimpleGraph (Fin V))
    [DecidableRel G.Adj] :
    ∀ (k : ℕ) (i : Fin V), adjPow G k i = true → G.Reachable 0 i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [adjPow, beq_iff_eq] at hi
    rw [hi]
  | succ k ih =>
    intro i hi
    simp only [adjPow, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with h1 | ⟨j, _, hj, hji⟩
    · exact ih i h1
    · exact (ih j hj).trans hji.reachable

private lemma connected_of_adjPow_all {V : ℕ} [NeZero V] (G : SimpleGraph (Fin V))
    [DecidableRel G.Adj] (k : ℕ) (hall : ∀ i : Fin V, adjPow G k i = true) :
    G.Connected := by
  have : Nonempty (Fin V) := ⟨0⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  exact (reachable_of_adjPow G k a (hall a)).symm.trans (reachable_of_adjPow G k b (hall b))

/-- General builder turning a verified `ℤ[φ]` point set into a geometric realization of a Platonic
solid. -/
private lemma geometric_realization_of_zphi {V q E : ℕ} [NeZero V]
    (pts : Fin V → ZPhi × ZPhi × ZPhi) (Rsq d : ZPhi)
    (hinj : ∀ i j : Fin V, pts i = pts j → i = j)
    (hsphere : ∀ i : Fin V, zphiNormSq (pts i) = Rsq)
    (hRpos : 0 < zphiToReal Rsq)
    (hdpos : 0 < zphiToReal d)
    (hreg : ∀ i : Fin V, (Finset.univ.filter fun j => (zphiGraph pts d).Adj i j).card = q)
    (hconn_steps : ∃ k : ℕ, ∀ i : Fin V, adjPow (zphiGraph pts d) k i = true)
    (hE : q * V = 2 * E) :
    ∃ (G : SimpleGraph (Fin V)) (_ : DecidableRel G.Adj)
      (coords : Fin V → Fin 3 → ℝ) (RsqR edgeLenSqR : ℝ),
      G.IsRegularOfDegree q ∧ G.Connected ∧ G.edgeFinset.card = E ∧
      Function.Injective coords ∧
      0 < RsqR ∧ 0 < edgeLenSqR ∧
      (∀ i : Fin V, ∑ k : Fin 3, (coords i k) ^ 2 = RsqR) ∧
      (∀ i j : Fin V, G.Adj i j ↔ ∑ k : Fin 3, (coords i k - coords j k) ^ 2 = edgeLenSqR) := by
  let G := zphiGraph pts d
  let coords : Fin V → Fin 3 → ℝ := fun i => zphiVecToReal (pts i)
  have hregG : G.IsRegularOfDegree q := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    convert hreg i using 2
    ext j
    simp [G, SimpleGraph.mem_neighborFinset]
  have hconnG : G.Connected := by
    obtain ⟨k, hk⟩ := hconn_steps
    exact connected_of_adjPow_all G k hk
  have hcardE : G.edgeFinset.card = E := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg_sum : ∑ v : Fin V, G.degree v = q * V := by
      simp [hregG.degree_eq, mul_comm]
    rw [hdeg_sum] at hsum
    omega
  have hinj_coords : Function.Injective coords := by
    intro i j hij
    apply hinj i j
    have h0 : zphiToReal (pts i).1 = zphiToReal (pts j).1 := congrFun hij 0
    have h1 : zphiToReal (pts i).2.1 = zphiToReal (pts j).2.1 := congrFun hij 1
    have h2 : zphiToReal (pts i).2.2 = zphiToReal (pts j).2.2 := congrFun hij 2
    exact Prod.ext (zphiToReal_injective h0)
      (Prod.ext (zphiToReal_injective h1) (zphiToReal_injective h2))
  refine ⟨G, inferInstance, coords, zphiToReal Rsq, zphiToReal d,
    hregG, hconnG, hcardE, hinj_coords, hRpos, hdpos, ?_, ?_⟩
  · intro i
    rw [sum_sq_zphiVecToReal, hsphere i]
  · intro i j
    rw [sum_sub_sq_zphiVecToReal]
    constructor
    · intro ⟨_, hdist⟩
      rw [hdist]
    · intro hdist
      have hdist_zphi : zphiDistSq (pts i) (pts j) = d := zphiToReal_injective hdist
      refine ⟨?_, hdist_zphi⟩
      intro hij
      subst hij
      have h0 : ∑ k : Fin 3, (coords i k - coords i k) ^ 2 = 0 := by simp
      rw [sum_sub_sq_zphiVecToReal] at h0
      linarith

/-! ### Explicit `ℤ[φ]` coordinates for the 5 Platonic solids -/

private def tetraPts : Fin 4 → ZPhi × ZPhi × ZPhi
  | ⟨0, _⟩ => ((1, 0), (1, 0), (1, 0))
  | ⟨1, _⟩ => ((1, 0), (-1, 0), (-1, 0))
  | ⟨2, _⟩ => ((-1, 0), (1, 0), (-1, 0))
  | ⟨3, _⟩ => ((-1, 0), (-1, 0), (1, 0))

private def cubePts : Fin 8 → ZPhi × ZPhi × ZPhi
  | ⟨0, _⟩ => ((1, 0), (1, 0), (1, 0))
  | ⟨1, _⟩ => ((1, 0), (1, 0), (-1, 0))
  | ⟨2, _⟩ => ((1, 0), (-1, 0), (1, 0))
  | ⟨3, _⟩ => ((1, 0), (-1, 0), (-1, 0))
  | ⟨4, _⟩ => ((-1, 0), (1, 0), (1, 0))
  | ⟨5, _⟩ => ((-1, 0), (1, 0), (-1, 0))
  | ⟨6, _⟩ => ((-1, 0), (-1, 0), (1, 0))
  | ⟨7, _⟩ => ((-1, 0), (-1, 0), (-1, 0))

private def octaPts : Fin 6 → ZPhi × ZPhi × ZPhi
  | ⟨0, _⟩ => ((1, 0), (0, 0), (0, 0))
  | ⟨1, _⟩ => ((-1, 0), (0, 0), (0, 0))
  | ⟨2, _⟩ => ((0, 0), (1, 0), (0, 0))
  | ⟨3, _⟩ => ((0, 0), (-1, 0), (0, 0))
  | ⟨4, _⟩ => ((0, 0), (0, 0), (1, 0))
  | ⟨5, _⟩ => ((0, 0), (0, 0), (-1, 0))

/-- Vertices of the regular icosahedron: cyclic permutations of `(0, ±1, ±φ)`. -/
private def icosaPts : Fin 12 → ZPhi × ZPhi × ZPhi
  | ⟨0, _⟩ => ((0, 0), (1, 0), (0, 1))
  | ⟨1, _⟩ => ((0, 0), (1, 0), (0, -1))
  | ⟨2, _⟩ => ((0, 0), (-1, 0), (0, 1))
  | ⟨3, _⟩ => ((0, 0), (-1, 0), (0, -1))
  | ⟨4, _⟩ => ((1, 0), (0, 1), (0, 0))
  | ⟨5, _⟩ => ((1, 0), (0, -1), (0, 0))
  | ⟨6, _⟩ => ((-1, 0), (0, 1), (0, 0))
  | ⟨7, _⟩ => ((-1, 0), (0, -1), (0, 0))
  | ⟨8, _⟩ => ((0, 1), (0, 0), (1, 0))
  | ⟨9, _⟩ => ((0, -1), (0, 0), (1, 0))
  | ⟨10, _⟩ => ((0, 1), (0, 0), (-1, 0))
  | ⟨11, _⟩ => ((0, -1), (0, 0), (-1, 0))

/-- Vertices of the regular dodecahedron: `(±1, ±1, ±1)` and cyclic permutations of
`(0, ±(φ - 1), ±φ)` (recall `1 / φ = φ - 1`). -/
private def dodecaPts : Fin 20 → ZPhi × ZPhi × ZPhi
  | ⟨0, _⟩ => ((1, 0), (1, 0), (1, 0))
  | ⟨1, _⟩ => ((1, 0), (1, 0), (-1, 0))
  | ⟨2, _⟩ => ((1, 0), (-1, 0), (1, 0))
  | ⟨3, _⟩ => ((1, 0), (-1, 0), (-1, 0))
  | ⟨4, _⟩ => ((-1, 0), (1, 0), (1, 0))
  | ⟨5, _⟩ => ((-1, 0), (1, 0), (-1, 0))
  | ⟨6, _⟩ => ((-1, 0), (-1, 0), (1, 0))
  | ⟨7, _⟩ => ((-1, 0), (-1, 0), (-1, 0))
  | ⟨8, _⟩ => ((0, 0), (-1, 1), (0, 1))
  | ⟨9, _⟩ => ((0, 0), (-1, 1), (0, -1))
  | ⟨10, _⟩ => ((0, 0), (1, -1), (0, 1))
  | ⟨11, _⟩ => ((0, 0), (1, -1), (0, -1))
  | ⟨12, _⟩ => ((-1, 1), (0, 1), (0, 0))
  | ⟨13, _⟩ => ((-1, 1), (0, -1), (0, 0))
  | ⟨14, _⟩ => ((1, -1), (0, 1), (0, 0))
  | ⟨15, _⟩ => ((1, -1), (0, -1), (0, 0))
  | ⟨16, _⟩ => ((0, 1), (0, 0), (-1, 1))
  | ⟨17, _⟩ => ((0, -1), (0, 0), (-1, 1))
  | ⟨18, _⟩ => ((0, 1), (0, 0), (1, -1))
  | ⟨19, _⟩ => ((0, -1), (0, 0), (1, -1))
  | ⟨_ + 20, h⟩ => absurd h (by omega)

end ZPhi

end PlatonicSolids

public section

namespace PlatonicSolids

/-- **Classification of Platonic solids** (Schläfli–Euler classification):
positive integers `(p, q, V, E, F)` satisfy `3 ≤ p`, `3 ≤ q`, `p * F = 2 * E`, `q * V = 2 * E`,
and Euler's polyhedron formula `(V : ℤ) - E + F = 2` if and only if `(p, q, V, E, F)` is one of
the five Platonic solids:
* `(3, 3, 4, 6, 4)` (tetrahedron),
* `(4, 3, 8, 12, 6)` (cube),
* `(3, 4, 6, 12, 8)` (octahedron),
* `(5, 3, 20, 30, 12)` (dodecahedron),
* `(3, 5, 12, 30, 20)` (icosahedron). -/
theorem schlafli_classification {p q V E F : ℕ} :
    (3 ≤ p ∧ 3 ≤ q ∧ p * F = 2 * E ∧ q * V = 2 * E ∧ (V : ℤ) - E + F = 2) ↔
      (p, q, V, E, F) = (3, 3, 4, 6, 4) ∨
      (p, q, V, E, F) = (4, 3, 8, 12, 6) ∨
      (p, q, V, E, F) = (3, 4, 6, 12, 8) ∨
      (p, q, V, E, F) = (5, 3, 20, 30, 12) ∨
      (p, q, V, E, F) = (3, 5, 12, 30, 20) := by
  constructor
  · rintro ⟨hp, hq, hpF, hqV, heuler⟩
    have hE_eq : (E : ℤ) * (2 * p + 2 * q - p * q) = 2 * p * q := by
      have hpF' : (p : ℤ) * F = 2 * E := by exact_mod_cast hpF
      have hqV' : (q : ℤ) * V = 2 * E := by exact_mod_cast hqV
      have hmul : (p : ℤ) * q * ((V : ℤ) - E + F) = 2 * p * q := by
        rw [heuler]; ring
      linear_combination hmul - (p : ℤ) * hqV' - (q : ℤ) * hpF'
    have hpos : (0 : ℤ) < 2 * p + 2 * q - p * q := by
      by_contra hle
      push Not at hle
      have hE0 : (0 : ℤ) ≤ E := Nat.cast_nonneg E
      have hprod : (E : ℤ) * (2 * p + 2 * q - p * q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE0 hle
      have hpq_pos : (0 : ℤ) < 2 * p * q := by positivity
      linarith
    have hlt4 : (p - 2) * (q - 2) < 4 := by
      have hltZ : ((p : ℤ) - 2) * ((q : ℤ) - 2) < 4 := by linarith
      zify [show 2 ≤ p by omega, show 2 ≤ q by omega]
      exact hltZ
    have hp5 : p ≤ 5 := by nlinarith
    have hq5 : q ≤ 5 := by nlinarith
    have hcases : (p = 3 ∧ q = 3) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨
        (p = 5 ∧ q = 3) ∨ (p = 3 ∧ q = 5) := by
      have hp_cases : p = 3 ∨ p = 4 ∨ p = 5 := by omega
      have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl <;> omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; norm_num at hE_eq; simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
    · right; left; norm_num at hE_eq; simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
    · right; right; left; norm_num at hE_eq; simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
    · right; right; right; left; norm_num at hE_eq; simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
    · right; right; right; right; norm_num at hE_eq; simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega, by omega⟩
  · rintro (h | h | h | h | h) <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      norm_num

/-- **Existence of geometric realizations** for all five Platonic solids: every tuple
`(p, q, V, E, F)` satisfying the Platonic Schläfli–Euler equations is realized by a connected
`q`-regular finite simple graph on `Fin V` with `E` edges and an injective 3D spherical embedding
`coords : Fin V → Fin 3 → ℝ` (all vertices at equal squared radius `Rsq > 0`) whose edges are
precisely the vertex pairs at squared Euclidean distance `edgeLenSq > 0`. -/
theorem exists_geometric_realization {p q V E F : ℕ}
    (h : 3 ≤ p ∧ 3 ≤ q ∧ p * F = 2 * E ∧ q * V = 2 * E ∧ (V : ℤ) - E + F = 2) :
    ∃ (G : SimpleGraph (Fin V)) (_ : DecidableRel G.Adj)
      (coords : Fin V → Fin 3 → ℝ) (Rsq edgeLenSq : ℝ),
      G.IsRegularOfDegree q ∧ G.Connected ∧ G.edgeFinset.card = E ∧
      Function.Injective coords ∧
      0 < Rsq ∧ 0 < edgeLenSq ∧
      (∀ i : Fin V, ∑ k : Fin 3, (coords i k) ^ 2 = Rsq) ∧
      (∀ i j : Fin V, G.Adj i j ↔ ∑ k : Fin 3, (coords i k - coords j k) ^ 2 = edgeLenSq) := by
  have hclass := schlafli_classification.mp h
  rcases hclass with h1 | h2 | h3 | h4 | h5
  · -- Tetrahedron: (3, 3, 4, 6, 4)
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact geometric_realization_of_zphi tetraPts (3, 0) (8, 0)
      (by decide) (by decide) (by simp [zphiToReal]) (by simp [zphiToReal])
      (by decide) ⟨1, by decide⟩ (by decide)
  · -- Cube: (4, 3, 8, 12, 6)
    simp only [Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact geometric_realization_of_zphi cubePts (3, 0) (4, 0)
      (by decide) (by decide) (by simp [zphiToReal]) (by simp [zphiToReal])
      (by decide) ⟨3, by decide⟩ (by decide)
  · -- Octahedron: (3, 4, 6, 12, 8)
    simp only [Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact geometric_realization_of_zphi octaPts (1, 0) (2, 0)
      (by decide) (by decide) (by simp [zphiToReal]) (by simp [zphiToReal])
      (by decide) ⟨2, by decide⟩ (by decide)
  · -- Dodecahedron: (5, 3, 20, 30, 12)
    simp only [Prod.mk.injEq] at h4
    rcases h4 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hphi_lt2 : Real.goldenRatio < 2 := by
      have h5 : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      rw [Real.goldenRatio]
      linarith
    exact geometric_realization_of_zphi dodecaPts (3, 0) (8, -4)
      (by decide) (by decide) (by simp [zphiToReal])
      (by simp only [zphiToReal, Int.cast_ofNat, Int.cast_neg]; linarith)
      (by decide) ⟨5, by decide⟩ (by decide)
  · -- Icosahedron: (3, 5, 12, 30, 20)
    simp only [Prod.mk.injEq] at h5
    rcases h5 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    exact geometric_realization_of_zphi icosaPts (2, 1) (4, 0)
      (by decide) (by decide)
      (by simp only [zphiToReal, Int.cast_ofNat, Int.cast_one, one_mul]; linarith)
      (by simp [zphiToReal])
      (by decide) ⟨3, by decide⟩ (by decide)

end PlatonicSolids

end
