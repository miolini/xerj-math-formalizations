module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kharitonov's Theorem

This file formalizes **Kharitonov's theorem** (`Q6400676`) from robust control theory:
a real interval polynomial family `p(s) = ∑_{k=0}^n c_k s^k` with `a_k ≤ c_k ≤ b_k`
(`0 < a_n`) is entirely Hurwitz-stable (every complex root of every member has strictly
negative real part) if and only if the four **Kharitonov polynomials** `K₁, K₂, K₃, K₄`
are Hurwitz-stable.

The proof follows the elementary method of Minnichelli–Anagnost–Desoer (1989):
1. **Hermite–Biehler positive phase derivative**: for any Hurwitz polynomial `p` of degree
   `n ≥ 1` with `p(iω) = u(ω) + i v(ω)`, we have `u(ω) v'(ω) - u'(ω) v(ω) > 0` for all `ω ∈ ℝ`.
2. **Zero exclusion principle**: on a convex segment of fixed-degree real polynomials starting
   at a Hurwitz polynomial, if no member vanishes on the imaginary axis `iℝ`, then every
   member is Hurwitz.
3. **Edge lemmas**: convex combinations of two Hurwitz polynomials sharing the same odd part
   (or sharing the same even part) remain Hurwitz.
4. **Kharitonov rectangle bounding property**: for every `ω ≥ 0` and every `c` in the interval,
   `Re(K₁(iω)) ≤ Re(c(iω)) ≤ Re(K₃(iω))` and `Im(K₁(iω)) ≤ Im(c(iω)) ≤ Im(K₂(iω))`.
   Combining the edge lemmas along `[K₁, K₃]`, `[K₄, K₂]`, and the vertical segment between
   them shows `c(iω) ≠ 0`, and zero exclusion concludes Hurwitz stability.

## Main Definitions

* `Kharitonov.evalC`: complex evaluation `∑ k : Fin (n + 1), (c k : ℂ) * z ^ k.val`.
* `Kharitonov.IsHurwitz`: `∀ z : ℂ, evalC c z = 0 → z.re < 0`.
* `Kharitonov.InInterval a b c`: `∀ k, a k ≤ c k ∧ c k ≤ b k`.
* `Kharitonov.kharitonov1`, `kharitonov2`, `kharitonov3`, `kharitonov4`: the four Kharitonov
  coefficient vectors (`a,a,b,b`, `b,b,a,a`, `b,a,a,b`, `a,b,b,a` mod 4).

## Main Results

* `Kharitonov.hermite_biehler_pos`: positive phase derivative `u(ω) v'(ω) - u'(ω) v(ω) > 0`
  for Hurwitz polynomials of degree `n ≥ 1`.
* `Kharitonov.zero_exclusion`: zero exclusion principle on a segment of fixed-degree real
  polynomials.
* `Kharitonov.kharitonov_rectangle`: for `ω ≥ 0` and `InInterval a b c`, `evalC c (iω)` lies
  in the rectangle bounded by `K₁(iω), K₂(iω), K₃(iω), K₄(iω)`.
* `Kharitonov.kharitonov_theorem`: **Kharitonov's theorem** — every polynomial in the
  interval `[a, b]` is Hurwitz-stable if and only if `K₁, K₂, K₃, K₄` are Hurwitz-stable.
-/

public section

namespace Kharitonov

/-- Complex evaluation of a real polynomial with coefficients `c : Fin (n + 1) → ℝ`. -/
def evalC {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin (n + 1), (c k : ℂ) * z ^ k.val

/-- Real part of `evalC c (I * ω)` as a function of `ω : ℝ`. -/
def rePart {n : ℕ} (c : Fin (n + 1) → ℝ) (ω : ℝ) : ℝ :=
  (evalC c (Complex.I * (ω : ℂ))).re

/-- Imaginary part of `evalC c (I * ω)` as a function of `ω : ℝ`. -/
def imPart {n : ℕ} (c : Fin (n + 1) → ℝ) (ω : ℝ) : ℝ :=
  (evalC c (Complex.I * (ω : ℂ))).im

/-- A real polynomial `c` is **Hurwitz-stable** if all its complex roots have strictly
negative real part. -/
def IsHurwitz {n : ℕ} (c : Fin (n + 1) → ℝ) : Prop :=
  ∀ z : ℂ, evalC c z = 0 → z.re < 0

/-- Coefficient vector `c` lies in the box `[a, b]`. -/
def InInterval {n : ℕ} (a b c : Fin (n + 1) → ℝ) : Prop :=
  ∀ k : Fin (n + 1), a k ≤ c k ∧ c k ≤ b k

/-- First Kharitonov polynomial `K₁` (pattern `a, a, b, b` mod 4: min even, min odd). -/
def kharitonov1 {n : ℕ} (a b : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k => if k.val % 4 = 0 ∨ k.val % 4 = 1 then a k else b k

/-- Second Kharitonov polynomial `K₂` (pattern `b, b, a, a` mod 4: max even, max odd). -/
def kharitonov2 {n : ℕ} (a b : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k => if k.val % 4 = 0 ∨ k.val % 4 = 1 then b k else a k

/-- Third Kharitonov polynomial `K₃` (pattern `b, a, a, b` mod 4: max even, min odd). -/
def kharitonov3 {n : ℕ} (a b : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k => if k.val % 4 = 0 ∨ k.val % 4 = 3 then b k else a k

/-- Fourth Kharitonov polynomial `K₄` (pattern `a, b, b, a` mod 4: min even, max odd). -/
def kharitonov4 {n : ℕ} (a b : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k => if k.val % 4 = 0 ∨ k.val % 4 = 3 then a k else b k

lemma kharitonov1_inInterval {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ k, a k ≤ b k) :
    InInterval a b (kharitonov1 a b) := by
  intro k; unfold kharitonov1; split_ifs
  · exact ⟨le_refl _, hab k⟩
  · exact ⟨hab k, le_refl _⟩

lemma kharitonov2_inInterval {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ k, a k ≤ b k) :
    InInterval a b (kharitonov2 a b) := by
  intro k; unfold kharitonov2; split_ifs
  · exact ⟨hab k, le_refl _⟩
  · exact ⟨le_refl _, hab k⟩

lemma kharitonov3_inInterval {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ k, a k ≤ b k) :
    InInterval a b (kharitonov3 a b) := by
  intro k; unfold kharitonov3; split_ifs
  · exact ⟨hab k, le_refl _⟩
  · exact ⟨le_refl _, hab k⟩

lemma kharitonov4_inInterval {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ k, a k ≤ b k) :
    InInterval a b (kharitonov4 a b) := by
  intro k; unfold kharitonov4; split_ifs
  · exact ⟨le_refl _, hab k⟩
  · exact ⟨hab k, le_refl _⟩

/-! ### Complex polynomial correspondence and factorization -/

/-- The `Polynomial ℂ` associated to real coefficients `c : Fin (n + 1) → ℝ`. -/
private noncomputable def toPolyC {n : ℕ} (c : Fin (n + 1) → ℝ) : Polynomial ℂ :=
  ∑ k : Fin (n + 1), Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val

private lemma eval_toPolyC {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) :
    (toPolyC c).eval z = evalC c z := by
  unfold toPolyC evalC
  change (Polynomial.evalRingHom z) (∑ k : Fin (n + 1), Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val) = _
  rw [map_sum]
  apply Finset.sum_congr rfl; intro k _
  simp

private lemma coeff_toPolyC {n : ℕ} (c : Fin (n + 1) → ℝ) (m : ℕ) :
    (toPolyC c).coeff m = if h : m < n + 1 then (c ⟨m, h⟩ : ℂ) else 0 := by
  unfold toPolyC
  change (Polynomial.lcoeff ℂ m) (∑ k : Fin (n + 1), Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro k _ hne
      have : m ≠ k.val := fun heq => hne (Fin.ext heq.symm)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro k _
    have : m ≠ k.val := by omega
    simp [this]

private lemma natDegree_toPolyC {n : ℕ} {c : Fin (n + 1) → ℝ} (hlead : c (Fin.last n) ≠ 0) :
    (toPolyC c).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_toPolyC]
    have : ¬ (m < n + 1) := by omega
    simp [this]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_toPolyC]
    have hlt : n < n + 1 := Nat.lt_succ_self n
    simp only [hlt, ↓reduceDIte]
    exact Complex.ofReal_ne_zero.mpr hlead

private lemma leadingCoeff_toPolyC {n : ℕ} {c : Fin (n + 1) → ℝ} (hlead : c (Fin.last n) ≠ 0) :
    (toPolyC c).leadingCoeff = (c (Fin.last n) : ℂ) := by
  rw [Polynomial.leadingCoeff, natDegree_toPolyC hlead, coeff_toPolyC]
  have hlt : n < n + 1 := Nat.lt_succ_self n
  simp [hlt, Fin.last]

/-- Complex factorization of `evalC c z` into its leading coefficient times `∏ (z - r)`. -/
private lemma evalC_eq_prod_roots {n : ℕ} {c : Fin (n + 1) → ℝ} (hlead : c (Fin.last n) ≠ 0) :
    ∃ (R : Multiset ℂ), R.card = n ∧
      (∀ r ∈ R, evalC c r = 0) ∧
      (∀ z : ℂ, evalC c z = (c (Fin.last n) : ℂ) * (R.map (fun r => z - r)).prod) := by
  let P := toPolyC c
  have hdeg : P.natDegree = n := natDegree_toPolyC hlead
  have hlc : P.leadingCoeff = (c (Fin.last n) : ℂ) := leadingCoeff_toPolyC hlead
  have hP0 : P ≠ 0 := by
    intro h0
    have : P.leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
    rw [hlc] at this
    exact hlead (Complex.ofReal_eq_zero.mp this)
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]
  refine ⟨P.roots, hcard, ?_, ?_⟩
  · intro r hr
    rw [← eval_toPolyC]
    exact (Polynomial.mem_roots hP0).mp hr
  · intro z
    rw [← eval_toPolyC]
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
    have hev := congr_arg (Polynomial.eval z) hfac
    rw [Polynomial.eval_mul, Polynomial.eval_C, hlc, Polynomial.eval_multiset_prod] at hev
    rw [← hev]
    congr 2
    rw [Multiset.map_map]
    congr 1
    funext r
    simp

/-- Conjugate symmetry of real polynomials: `evalC c (star z) = star (evalC c z)`. -/
private lemma evalC_conj {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) :
    evalC c (starRingEnd ℂ z) = starRingEnd ℂ (evalC c z) := by
  simp only [evalC, map_sum, map_mul, map_pow, Complex.conj_ofReal]

/-- On the imaginary axis, `evalC c (I * (-ω)) = conj (evalC c (I * ω))`. -/
private lemma evalC_neg_imag {n : ℕ} (c : Fin (n + 1) → ℝ) (ω : ℝ) :
    evalC c (Complex.I * ((-ω : ℝ) : ℂ)) = starRingEnd ℂ (evalC c (Complex.I * (ω : ℂ))) := by
  rw [← evalC_conj]
  congr 1
  simp

/-! ### Step 1: Hermite–Biehler positive phase derivative -/

/-- Derivative of `evalC c` with respect to `z`. -/
private def evalC' {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin (n + 1), (c k : ℂ) * ((k.val : ℂ) * z ^ (k.val - 1))

private lemma hasDerivAt_evalC {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) :
    HasDerivAt (evalC c) (evalC' c z) z := by
  unfold evalC evalC'
  have h : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasDerivAt (fun w : ℂ => (c k : ℂ) * w ^ k.val)
        ((c k : ℂ) * ((k.val : ℂ) * z ^ (k.val - 1))) z := fun k _ =>
    (hasDerivAt_pow k.val z).const_mul (c k : ℂ)
  simpa using HasDerivAt.fun_sum h

private lemma hasDerivAt_rePart_imPart {n : ℕ} (c : Fin (n + 1) → ℝ) (ω : ℝ) :
    HasDerivAt (rePart c) (-(evalC' c (Complex.I * (ω : ℂ))).im) ω ∧
    HasDerivAt (imPart c) ((evalC' c (Complex.I * (ω : ℂ))).re) ω := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I ω := by
    have := (Complex.ofRealCLM.hasDerivAt (x := ω)).const_mul Complex.I
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => evalC c (Complex.I * (t : ℂ)))
      (Complex.I * evalC' c (Complex.I * (ω : ℂ))) ω := by
    have h := ((hasDerivAt_evalC c (Complex.I * (ω : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ω h1
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
  have hre : HasDerivAt (rePart c) (Complex.reCLM (Complex.I * evalC' c (Complex.I * (ω : ℂ)))) ω :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω h2
  have him : HasDerivAt (imPart c) (Complex.imCLM (Complex.I * evalC' c (Complex.I * (ω : ℂ)))) ω :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ω h2
  refine ⟨?_, ?_⟩
  · simpa [Complex.mul_re] using hre
  · simpa [Complex.mul_im] using him

/-- Logarithmic derivative identity for a polynomial factored as `a * ∏ (z - r)`:
`p'(z) / p(z) = ∑_{r ∈ R} (z - r)⁻¹` whenever `p(z) ≠ 0`. -/
private lemma logDeriv_prod_multiset (a : ℂ) (R : Multiset ℂ) (z : ℂ)
    (ha : a ≠ 0) (hz : ∀ r ∈ R, z - r ≠ 0) :
    HasDerivAt (fun w : ℂ => a * (R.map (fun r => w - r)).prod)
      ((a * (R.map (fun r => z - r)).prod) * (R.map (fun r => (z - r)⁻¹)).sum) z := by
  induction R using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.sum_zero, mul_zero]
    exact hasDerivAt_const z a
  | cons r₀ R ih =>
    have hz0 : z - r₀ ≠ 0 := hz r₀ (Multiset.mem_cons_self r₀ R)
    have hzR : ∀ r ∈ R, z - r ≠ 0 := fun r hr => hz r (Multiset.mem_cons_of_mem hr)
    have h1 := ih hzR
    have h2 : HasDerivAt (fun w : ℂ => w - r₀) 1 z := (hasDerivAt_id z).sub_const r₀
    have hmul := h2.mul h1
    have hfun : (fun w : ℂ => a * ((r₀ ::ₘ R).map (fun r => w - r)).prod) =
        (fun w : ℂ => (w - r₀) * (a * (R.map (fun r => w - r)).prod)) := by
      funext w; simp [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hfun]
    convert hmul using 1
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, one_mul]
    field_simp [hz0]

/-- **Hermite–Biehler positive phase derivative**:
For any Hurwitz-stable real polynomial `c` of degree `n ≥ 1` (`c_n ≠ 0`) and any `ω : ℝ`,
let `u(ω) = Re(c(iω))` and `v(ω) = Im(c(iω))`. Then `u(ω) * v'(ω) - u'(ω) * v(ω) > 0`. -/
theorem hermite_biehler_pos {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℝ}
    (hlead : c (Fin.last n) ≠ 0) (hhurw : IsHurwitz c) (ω : ℝ) :
    0 < rePart c ω * deriv (imPart c) ω - deriv (rePart c) ω * imPart c ω := by
  obtain ⟨hre_d, him_d⟩ := hasDerivAt_rePart_imPart c ω
  rw [hre_d.deriv, him_d.deriv]
  set s : ℂ := Complex.I * (ω : ℂ)
  have hps_ne : evalC c s ≠ 0 := by
    intro h0
    have hlt := hhurw s h0
    simp [s] at hlt
  obtain ⟨R, hRcard, hRroots, hRprod⟩ := evalC_eq_prod_roots hlead
  have hz_ne : ∀ r ∈ R, s - r ≠ 0 := by
    intro r hr h0
    have hrs : r = s := (sub_eq_zero.mp h0).symm
    have hlt := hhurw r (hRroots r hr)
    rw [hrs] at hlt
    simp [s] at hlt
  have hd1 := hasDerivAt_evalC c s
  have hd2 := logDeriv_prod_multiset (c (Fin.last n) : ℂ) R s
    (Complex.ofReal_ne_zero.mpr hlead) hz_ne
  have hfeq : evalC c = fun w => (c (Fin.last n) : ℂ) * (R.map (fun r => w - r)).prod :=
    funext hRprod
  rw [hfeq] at hd1
  have hderiv_eq : evalC' c s =
      evalC c s * (R.map (fun r => (s - r)⁻¹)).sum := by
    rw [← hRprod s] at hd2
    exact hd1.unique hd2
  have hdiv : evalC' c s / evalC c s = (R.map (fun r => (s - r)⁻¹)).sum := by
    rw [hderiv_eq, mul_div_cancel_left₀ _ hps_ne]
  have hre_pos : 0 < (evalC' c s / evalC c s).re := by
    rw [hdiv]
    have hsum_re : ((R.map (fun r => (s - r)⁻¹)).sum).re =
        (R.map (fun r => ((s - r)⁻¹).re)).sum := by
      have h1 := map_multiset_sum Complex.reAddGroupHom (R.map (fun r => (s - r)⁻¹))
      simpa [Multiset.map_map] using h1
    rw [hsum_re]
    have hRne : R ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hRcard; omega
    have hterm_pos : ∀ r ∈ R, 0 < ((s - r)⁻¹).re := by
      intro r hr
      have hlt : r.re < 0 := hhurw r (hRroots r hr)
      rw [Complex.inv_re]
      have hsr_re : (s - r).re = -r.re := by simp [s]
      rw [hsr_re]
      have hnorm : 0 < Complex.normSq (s - r) :=
        Complex.normSq_pos.mpr (hz_ne r hr)
      exact div_pos (by linarith) hnorm
    obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hRne
    have hge : ∀ x ∈ R.map (fun r => ((s - r)⁻¹).re), 0 ≤ x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact le_of_lt (hterm_pos r hr)
    obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hr₀
    rw [hR', Multiset.map_cons, Multiset.sum_cons]
    have hpos0 : 0 < ((s - r₀)⁻¹).re := hterm_pos r₀ hr₀
    have hnn : 0 ≤ (R'.map (fun r => ((s - r)⁻¹).re)).sum :=
      Multiset.sum_nonneg fun x hx => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact le_of_lt (hterm_pos r (hR' ▸ Multiset.mem_cons_of_mem hr))
    linarith
  have hdiv_re : (evalC' c s / evalC c s).re =
      (rePart c ω * (evalC' c s).re + imPart c ω * (evalC' c s).im) /
        Complex.normSq (evalC c s) := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp only [rePart, imPart, s]
    ring
  rw [hdiv_re] at hre_pos
  have hnsq_pos : 0 < Complex.normSq (evalC c s) := Complex.normSq_pos.mpr hps_ne
  have hnum_pos : 0 < rePart c ω * (evalC' c s).re + imPart c ω * (evalC' c s).im :=
    (div_pos_iff_of_pos_right hnsq_pos).mp hre_pos
  linarith

/-! ### Step 2: Zero Exclusion Principle -/

/-- Convex combination of two coefficient vectors. -/
def seg {n : ℕ} (c₀ c₁ : Fin (n + 1) → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun k => (1 - t) * c₀ k + t * c₁ k

private lemma seg_zero {n : ℕ} (c₀ c₁ : Fin (n + 1) → ℝ) : seg c₀ c₁ 0 = c₀ := by
  funext k; simp [seg]

private lemma seg_one {n : ℕ} (c₀ c₁ : Fin (n + 1) → ℝ) : seg c₀ c₁ 1 = c₁ := by
  funext k; simp [seg]

private lemma seg_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * x + t * y := by
  have hmin : 0 < min x y := lt_min hx hy
  have := min_le_left x y
  have := min_le_right x y
  nlinarith

private lemma continuous_evalC_seg {n : ℕ} (c₀ c₁ : Fin (n + 1) → ℝ) :
    Continuous (fun p : ℝ × ℂ => evalC (seg c₀ c₁ p.1) p.2) := by
  unfold evalC seg
  have hterm : ∀ k : Fin (n + 1),
      Continuous (fun p : ℝ × ℂ => (((1 - p.1) * c₀ k + p.1 * c₁ k : ℝ) : ℂ) * p.2 ^ k.val) := by
    intro k
    have h1 : Continuous (fun p : ℝ × ℂ => (((1 - p.1) * c₀ k + p.1 * c₁ k : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul continuous_const))
    exact h1.mul (continuous_snd.pow k.val)
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have heq : (fun p : ℝ × ℂ => ∑ x ∈ Finset.cons a s ha,
        (((1 - p.1) * c₀ x + p.1 * c₁ x : ℝ) : ℂ) * p.2 ^ x.val) =
      (fun p : ℝ × ℂ => (((1 - p.1) * c₀ a + p.1 * c₁ a : ℝ) : ℂ) * p.2 ^ a.val +
        ∑ x ∈ s, (((1 - p.1) * c₀ x + p.1 * c₁ x : ℝ) : ℂ) * p.2 ^ x.val) := by
      funext p; rw [Finset.sum_cons]
    rw [heq]
    exact (hterm a).add ih

/-- Uniform Cauchy root bound along a segment `[c₀, c₁]` with positive leading coefficients. -/
private lemma exists_root_bound_seg {n : ℕ} {c₀ c₁ : Fin (n + 1) → ℝ}
    (h0 : 0 < c₀ (Fin.last n)) (h1 : 0 < c₁ (Fin.last n)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
      evalC (seg c₀ c₁ t) z = 0 → ‖z‖ ≤ R := by
  let a_min : ℝ := min (c₀ (Fin.last n)) (c₁ (Fin.last n))
  have ha_pos : 0 < a_min := lt_min h0 h1
  let M : ℝ := ∑ k : Fin (n + 1), max |c₀ k| |c₁ k|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ => le_trans (abs_nonneg _) (le_max_left _ _)
  let R : ℝ := max 1 (1 + M / a_min)
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ⟨ht0, ht1⟩ z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) (le_of_lt hgt)
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hlead_ge : a_min ≤ seg c₀ c₁ t (Fin.last n) := by
    have hle0 : a_min ≤ c₀ (Fin.last n) := min_le_left _ _
    have hle1 : a_min ≤ c₁ (Fin.last n) := min_le_right _ _
    dsimp [seg]
    nlinarith
  have hsplit : evalC (seg c₀ c₁ t) z =
      (seg c₀ c₁ t (Fin.last n) : ℂ) * z ^ n +
      ∑ k : Fin n, (seg c₀ c₁ t k.castSucc : ℂ) * z ^ k.val := by
    unfold evalC
    rw [Fin.sum_univ_castSucc, add_comm]
    simp [Fin.last]
  have htail_le : ‖∑ k : Fin n, (seg c₀ c₁ t k.castSucc : ℂ) * z ^ k.val‖ ≤
      M * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k : Fin n, (seg c₀ c₁ t k.castSucc : ℂ) * z ^ k.val‖
        ≤ ∑ k : Fin n, ‖(seg c₀ c₁ t k.castSucc : ℂ) * z ^ k.val‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, |seg c₀ c₁ t k.castSucc| * ‖z‖ ^ k.val := by
          apply Finset.sum_congr rfl; intro k _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ ∑ k : Fin n, max |c₀ k.castSucc| |c₁ k.castSucc| * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum; intro k _
          have hcoeff : |seg c₀ c₁ t k.castSucc| ≤ max |c₀ k.castSucc| |c₁ k.castSucc| := by
            dsimp [seg]
            calc |(1 - t) * c₀ k.castSucc + t * c₁ k.castSucc|
                ≤ |(1 - t) * c₀ k.castSucc| + |t * c₁ k.castSucc| := abs_add_le _ _
              _ = (1 - t) * |c₀ k.castSucc| + t * |c₁ k.castSucc| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
              _ ≤ (1 - t) * max |c₀ k.castSucc| |c₁ k.castSucc| +
                    t * max |c₀ k.castSucc| |c₁ k.castSucc| := by
                  have := le_max_left |c₀ k.castSucc| |c₁ k.castSucc|
                  have := le_max_right |c₀ k.castSucc| |c₁ k.castSucc|
                  nlinarith
              _ = max |c₀ k.castSucc| |c₁ k.castSucc| := by ring
          have hpow : ‖z‖ ^ k.val ≤ ‖z‖ ^ (n - 1) :=
            pow_le_pow_right₀ hz1 (by omega)
          exact mul_le_mul hcoeff hpow (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
      _ = (∑ k : Fin n, max |c₀ k.castSucc| |c₁ k.castSucc|) * ‖z‖ ^ (n - 1) := by
          rw [Finset.sum_mul]
      _ ≤ M * ‖z‖ ^ (n - 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [M]
          rw [Fin.sum_univ_castSucc]
          have hnn : 0 ≤ max |c₀ (Fin.last n)| |c₁ (Fin.last n)| :=
            le_trans (abs_nonneg _) (le_max_left _ _)
          linarith
  cases n with
  | zero =>
    simp [evalC] at hz
    have : (0 : ℝ) < seg c₀ c₁ t (Fin.last 0) := lt_of_lt_of_le ha_pos hlead_ge
    exact absurd hz (ne_of_gt this)
  | succ m =>
    have hmain_ge : a_min * ‖z‖ ^ (m + 1) ≤ ‖(seg c₀ c₁ t (Fin.last (m + 1)) : ℂ) * z ^ (m + 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        abs_of_pos (lt_of_lt_of_le ha_pos hlead_ge)]
      exact mul_le_mul_of_nonneg_right hlead_ge (by positivity)
    have hstrict : M * ‖z‖ ^ m < a_min * ‖z‖ ^ (m + 1) := by
      have hR : 1 + M / a_min < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hgt
      have hMa : M < a_min * ‖z‖ := by
        have h1 : M / a_min < ‖z‖ := by linarith
        have h2 := (div_lt_iff₀ ha_pos).mp h1
        linarith
      calc M * ‖z‖ ^ m < (a_min * ‖z‖) * ‖z‖ ^ m :=
            mul_lt_mul_of_pos_right hMa (pow_pos hz_pos m)
        _ = a_min * ‖z‖ ^ (m + 1) := by rw [pow_succ']; ring
    have hnorm0 : 0 < ‖evalC (seg c₀ c₁ t) z‖ := by
      rw [hsplit]
      have htri := norm_sub_norm_le
        ((seg c₀ c₁ t (Fin.last (m + 1)) : ℂ) * z ^ (m + 1))
        (-(∑ k : Fin (m + 1), (seg c₀ c₁ t k.castSucc : ℂ) * z ^ k.val))
      rw [sub_neg_eq_add, norm_neg] at htri
      simp only [Nat.add_sub_cancel] at htail_le
      linarith
    rw [hz, norm_zero] at hnorm0
    linarith

/-- **Zero Exclusion Principle**:
If `c₀` and `c₁` have positive leading coefficients, `c₀` is Hurwitz-stable, and no convex
combination `(1 - t) c₀ + t c₁` (`t ∈ [0, 1]`) has a root on the imaginary axis `iℝ`, then
`c₁` is Hurwitz-stable. -/
theorem zero_exclusion {n : ℕ} {c₀ c₁ : Fin (n + 1) → ℝ}
    (h0 : 0 < c₀ (Fin.last n)) (h1 : 0 < c₁ (Fin.last n))
    (hhurw₀ : IsHurwitz c₀)
    (hno_imag : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ,
      evalC (seg c₀ c₁ t) (Complex.I * (ω : ℂ)) ≠ 0) :
    IsHurwitz c₁ := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let S : Set I := {t : I | IsHurwitz (seg c₀ c₁ t.1)}
  have hS_nonempty : S.Nonempty := ⟨⟨0, by simp [I]⟩, by change IsHurwitz (seg c₀ c₁ 0); rw [seg_zero]; exact hhurw₀⟩
  obtain ⟨R, hRpos, hRbound⟩ := exists_root_bound_seg h0 h1
  have hlead_pos : ∀ t : I, 0 < seg c₀ c₁ t.1 (Fin.last n) :=
    fun ⟨_, ht0, ht1⟩ => seg_pos h0 h1 ht0 ht1
  -- Part 1: `S` is open in `I` (equivalently, `Sᶜ` is closed in `I`, proved by compactness).
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
    intro u t hu hlim
    have hex : ∀ m, ∃ z : ℂ, evalC (seg c₀ c₁ (u m).1) z = 0 ∧ 0 ≤ z.re ∧ ‖z‖ ≤ R := by
      intro m
      have hnot : ¬ IsHurwitz (seg c₀ c₁ (u m).1) := hu m
      unfold IsHurwitz at hnot
      push Not at hnot
      obtain ⟨z, hz0, hzre⟩ := hnot
      exact ⟨z, hz0, hzre, hRbound (u m).1 (u m).2 z hz0⟩
    choose z hz0 hzre hzR using hex
    have hK_comp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have hz_mem : ∀ m, z m ∈ Metric.closedBall (0 : ℂ) R := fun m => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzR m
    obtain ⟨z₀, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hz_mem
    have hu_sub : Filter.Tendsto (fun m => (u (φ m)).1) Filter.atTop (nhds t.1) :=
      (continuous_subtypeVal.tendsto t).comp (hlim.comp hφ_mono.tendsto_atTop)
    have hpair : Filter.Tendsto (fun m => ((u (φ m)).1, z (φ m))) Filter.atTop (nhds (t.1, z₀)) :=
      hu_sub.prodMk_nhds hφ_lim
    have hev_lim := ((continuous_evalC_seg c₀ c₁).tendsto (t.1, z₀)).comp hpair
    have hev0 : evalC (seg c₀ c₁ t.1) z₀ = 0 := by
      have hzero : Filter.Tendsto
          ((fun p : ℝ × ℂ => evalC (seg c₀ c₁ p.1) p.2) ∘ fun m => ((u (φ m)).1, z (φ m)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr fun m => (hz0 (φ m)).symm
      exact tendsto_nhds_unique hev_lim hzero
    have hz₀_re : 0 ≤ z₀.re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hφ_lim)
        (Filter.Eventually.of_forall fun m => hzre (φ m))
    show ¬ IsHurwitz (seg c₀ c₁ t.1)
    intro hh
    linarith [hh z₀ hev0]
  -- Part 2: `S` is closed in `I` (via factorization lower bound + zero exclusion on `iℝ`).
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u t hu hlim
    show IsHurwitz (seg c₀ c₁ t.1)
    intro z₀ hz₀
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hre0 | hre_pos
    · -- `z₀.re = 0`, contradicting `hno_imag`
      have hz_eq : z₀ = Complex.I * (z₀.im : ℂ) := by
        apply Complex.ext <;> simp [← hre0]
      rw [hz_eq] at hz₀
      exact hno_imag t.1 t.2 z₀.im hz₀
    · -- `z₀.re > 0`: for every `m`, `‖evalC (seg (u m)) z₀‖ ≥ a_min * (z₀.re)^n > 0`
      let a_min : ℝ := min (c₀ (Fin.last n)) (c₁ (Fin.last n))
      have ha_pos : 0 < a_min := lt_min h0 h1
      have hlb : ∀ m, a_min * z₀.re ^ n ≤ ‖evalC (seg c₀ c₁ (u m).1) z₀‖ := by
        intro m
        have hlm_pos : 0 < seg c₀ c₁ (u m).1 (Fin.last n) := hlead_pos (u m)
        obtain ⟨R_m, hRm_card, hRm_roots, hRm_prod⟩ :=
          evalC_eq_prod_roots (ne_of_gt hlm_pos)
        have hnorm_prod : ∀ M : Multiset ℂ, ‖M.prod‖ = (M.map norm).prod := by
          intro M
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [ih]
        rw [hRm_prod z₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlm_pos,
          hnorm_prod]
        have hlead_ge : a_min ≤ seg c₀ c₁ (u m).1 (Fin.last n) := by
          have ⟨ht0, ht1⟩ := (u m).2
          have := min_le_left (c₀ (Fin.last n)) (c₁ (Fin.last n))
          have := min_le_right (c₀ (Fin.last n)) (c₁ (Fin.last n))
          dsimp [seg]; nlinarith
        have hprod_ge : z₀.re ^ n ≤ ((R_m.map (fun r => z₀ - r)).map norm).prod := by
          rw [← hRm_card]
          have hbound_r : ∀ r ∈ R_m, z₀.re ≤ ‖z₀ - r‖ := fun r hr => by
            have hrr : r.re < 0 := hu m r (hRm_roots r hr)
            have hre_le : (z₀ - r).re ≤ ‖z₀ - r‖ := Complex.re_le_norm (z₀ - r)
            simp only [Complex.sub_re] at hre_le
            linarith
          clear hRm_card hRm_roots hRm_prod
          induction R_m using Multiset.induction_on with
          | empty => simp
          | cons r₀ R ih =>
            simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
            have h1 : z₀.re ≤ ‖z₀ - r₀‖ := hbound_r r₀ (Multiset.mem_cons_self r₀ R)
            have h2 := ih fun r hr => hbound_r r (Multiset.mem_cons_of_mem hr)
            exact mul_le_mul h1 h2 (pow_nonneg (le_of_lt hre_pos) R.card) (norm_nonneg _)
        exact mul_le_mul hlead_ge hprod_ge (pow_nonneg (le_of_lt hre_pos) n) (le_of_lt hlm_pos)
      have hu_lim : Filter.Tendsto (fun m => (u m).1) Filter.atTop (nhds t.1) :=
        (continuous_subtypeVal.tendsto t).comp hlim
      have hev_lim : Filter.Tendsto (fun m => ‖evalC (seg c₀ c₁ (u m).1) z₀‖)
          Filter.atTop (nhds ‖evalC (seg c₀ c₁ t.1) z₀‖) :=
        (continuous_norm.comp ((continuous_evalC_seg c₀ c₁).comp
          (continuous_id.prodMk continuous_const))).tendsto t.1 |>.comp hu_lim
      rw [hz₀, norm_zero] at hev_lim
      have hge0 : a_min * z₀.re ^ n ≤ 0 :=
        ge_of_tendsto' hev_lim hlb
      have hpos : 0 < a_min * z₀.re ^ n := mul_pos ha_pos (pow_pos hre_pos n)
      linarith
  have : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left hS_nonempty.ne_empty
  have h1_mem : (⟨1, by simp [I]⟩ : I) ∈ S := by rw [hS_univ]; trivial
  change IsHurwitz (seg c₀ c₁ 1) at h1_mem
  rwa [seg_one] at h1_mem

/-! ### Step 3: Edge Lemmas (same odd part / same even part) -/

/-- **Edge Lemma 1 (same odd part)**: if `c₀` and `c₁` are Hurwitz-stable polynomials of
degree `n ≥ 1` with positive leading coefficients and the same imaginary part on `iℝ`, then
every convex combination `(1 - λ) c₀ + λ c₁` (`λ ∈ [0, 1]`) is Hurwitz-stable. -/
private lemma hurwitz_seg_same_im {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : Fin (n + 1) → ℝ}
    (h0 : 0 < c₀ (Fin.last n)) (h1 : 0 < c₁ (Fin.last n))
    (hh0 : IsHurwitz c₀) (hh1 : IsHurwitz c₁)
    (him : ∀ ω : ℝ, imPart c₀ ω = imPart c₁ ω)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHurwitz (seg c₀ c₁ t) := by
  have hno_imag : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ,
      evalC (seg c₀ (seg c₀ c₁ t) s) (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro s ⟨hs0, hs1⟩ ω hev0
    let u : ℝ := s * t
    have hu0 : 0 ≤ u := mul_nonneg hs0 ht0
    have hu1 : u ≤ 1 := by nlinarith
    have hseg_eq : seg c₀ (seg c₀ c₁ t) s = seg c₀ c₁ u := by
      funext k; simp only [seg, u]; ring
    rw [hseg_eq] at hev0
    have heval_lin : evalC (seg c₀ c₁ u) (Complex.I * (ω : ℂ)) =
        ((1 - u : ℝ) : ℂ) * evalC c₀ (Complex.I * (ω : ℂ)) +
        (u : ℂ) * evalC c₁ (Complex.I * (ω : ℂ)) := by
      simp only [evalC, seg, Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    have hre0 : (1 - u) * rePart c₀ ω + u * rePart c₁ ω = 0 := by
      have := congr_arg Complex.re (heval_lin.symm.trans hev0)
      simpa [rePart] using this
    have him0 : imPart c₀ ω = 0 := by
      have := congr_arg Complex.im (heval_lin.symm.trans hev0)
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at this
      have h1' : imPart c₁ ω = imPart c₀ ω := (him ω).symm
      change (1 - u) * imPart c₀ ω + u * imPart c₁ ω = 0 at this
      rw [h1'] at this
      linarith
    have hhb0 := hermite_biehler_pos hn (ne_of_gt h0) hh0 ω
    have hhb1 := hermite_biehler_pos hn (ne_of_gt h1) hh1 ω
    have hderiv_im : deriv (imPart c₁) ω = deriv (imPart c₀) ω := by
      have heq : imPart c₁ = imPart c₀ := funext fun x => (him x).symm
      rw [heq]
    rw [him0, mul_zero, sub_zero] at hhb0
    rw [← him ω, him0, mul_zero, sub_zero, hderiv_im] at hhb1
    have hprod_pos : 0 < (rePart c₀ ω * rePart c₁ ω) * (deriv (imPart c₀) ω) ^ 2 := by
      have : (rePart c₀ ω * rePart c₁ ω) * (deriv (imPart c₀) ω) ^ 2 =
          (rePart c₀ ω * deriv (imPart c₀) ω) * (rePart c₁ ω * deriv (imPart c₀) ω) := by ring
      rw [this]
      exact mul_pos hhb0 hhb1
    have hprod_pos' : 0 < rePart c₀ ω * rePart c₁ ω := by
      have hsq : 0 ≤ (deriv (imPart c₀) ω) ^ 2 := sq_nonneg _
      nlinarith
    -- Yet `(1 - u) * re₀ + u * re₁ = 0` with `u ∈ [0, 1]` implies `re₀ * re₁ ≤ 0`!
    have hprod_le : rePart c₀ ω * rePart c₁ ω ≤ 0 := by
      by_cases hu0' : u = 0
      · rw [hu0'] at hre0; simp at hre0; rw [hre0, zero_mul]
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
        have hre1 : rePart c₁ ω = -((1 - u) / u) * rePart c₀ ω := by
          field_simp [ne_of_gt hupos]; linarith
        rw [hre1]
        have : rePart c₀ ω * (-((1 - u) / u) * rePart c₀ ω) =
            -((1 - u) / u) * (rePart c₀ ω) ^ 2 := by ring
        rw [this]
        have hdiv : 0 ≤ (1 - u) / u := div_nonneg (by linarith) (le_of_lt hupos)
        nlinarith [sq_nonneg (rePart c₀ ω)]
    linarith
  have hlead_t : 0 < seg c₀ c₁ t (Fin.last n) := by
    dsimp [seg]
    have hmin : 0 < min (c₀ (Fin.last n)) (c₁ (Fin.last n)) := lt_min h0 h1
    have := min_le_left (c₀ (Fin.last n)) (c₁ (Fin.last n))
    have := min_le_right (c₀ (Fin.last n)) (c₁ (Fin.last n))
    nlinarith
  exact zero_exclusion h0 hlead_t hh0 hno_imag

/-- **Edge Lemma 2 (same even part)**: if `c₀` and `c₁` are Hurwitz-stable polynomials of
degree `n ≥ 1` with positive leading coefficients and the same real part on `iℝ`, then
every convex combination `(1 - λ) c₀ + λ c₁` (`λ ∈ [0, 1]`) is Hurwitz-stable. -/
private lemma hurwitz_seg_same_re {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : Fin (n + 1) → ℝ}
    (h0 : 0 < c₀ (Fin.last n)) (h1 : 0 < c₁ (Fin.last n))
    (hh0 : IsHurwitz c₀) (hh1 : IsHurwitz c₁)
    (hre : ∀ ω : ℝ, rePart c₀ ω = rePart c₁ ω)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHurwitz (seg c₀ c₁ t) := by
  have hno_imag : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ,
      evalC (seg c₀ (seg c₀ c₁ t) s) (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro s ⟨hs0, hs1⟩ ω hev0
    let u : ℝ := s * t
    have hu0 : 0 ≤ u := mul_nonneg hs0 ht0
    have hu1 : u ≤ 1 := by nlinarith
    have hseg_eq : seg c₀ (seg c₀ c₁ t) s = seg c₀ c₁ u := by
      funext k; simp only [seg, u]; ring
    rw [hseg_eq] at hev0
    have heval_lin : evalC (seg c₀ c₁ u) (Complex.I * (ω : ℂ)) =
        ((1 - u : ℝ) : ℂ) * evalC c₀ (Complex.I * (ω : ℂ)) +
        (u : ℂ) * evalC c₁ (Complex.I * (ω : ℂ)) := by
      simp only [evalC, seg, Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    have him0 : (1 - u) * imPart c₀ ω + u * imPart c₁ ω = 0 := by
      have := congr_arg Complex.im (heval_lin.symm.trans hev0)
      simpa [imPart] using this
    have hre0 : rePart c₀ ω = 0 := by
      have := congr_arg Complex.re (heval_lin.symm.trans hev0)
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at this
      have h1' : rePart c₁ ω = rePart c₀ ω := (hre ω).symm
      change (1 - u) * rePart c₀ ω + u * rePart c₁ ω = 0 at this
      rw [h1'] at this
      linarith
    have hhb0 := hermite_biehler_pos hn (ne_of_gt h0) hh0 ω
    have hhb1 := hermite_biehler_pos hn (ne_of_gt h1) hh1 ω
    have hderiv_re : deriv (rePart c₁) ω = deriv (rePart c₀) ω := by
      have heq : rePart c₁ = rePart c₀ := funext fun x => (hre x).symm
      rw [heq]
    rw [hre0, zero_mul, zero_sub] at hhb0
    rw [← hre ω, hre0, zero_mul, zero_sub, hderiv_re] at hhb1
    have hprod_pos : 0 < (imPart c₀ ω * imPart c₁ ω) * (deriv (rePart c₀) ω) ^ 2 := by
      have : (imPart c₀ ω * imPart c₁ ω) * (deriv (rePart c₀) ω) ^ 2 =
          (-(deriv (rePart c₀) ω * imPart c₀ ω)) * (-(deriv (rePart c₀) ω * imPart c₁ ω)) := by
        ring
      rw [this]
      exact mul_pos hhb0 hhb1
    have hprod_pos' : 0 < imPart c₀ ω * imPart c₁ ω := by
      have hsq : 0 ≤ (deriv (rePart c₀) ω) ^ 2 := sq_nonneg _
      nlinarith
    have hprod_le : imPart c₀ ω * imPart c₁ ω ≤ 0 := by
      by_cases hu0' : u = 0
      · rw [hu0'] at him0; simp at him0; rw [him0, zero_mul]
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
        have him1 : imPart c₁ ω = -((1 - u) / u) * imPart c₀ ω := by
          field_simp [ne_of_gt hupos]; linarith
        rw [him1]
        have : imPart c₀ ω * (-((1 - u) / u) * imPart c₀ ω) =
            -((1 - u) / u) * (imPart c₀ ω) ^ 2 := by ring
        rw [this]
        have hdiv : 0 ≤ (1 - u) / u := div_nonneg (by linarith) (le_of_lt hupos)
        nlinarith [sq_nonneg (imPart c₀ ω)]
    linarith
  have hlead_t : 0 < seg c₀ c₁ t (Fin.last n) := by
    dsimp [seg]
    have hmin : 0 < min (c₀ (Fin.last n)) (c₁ (Fin.last n)) := lt_min h0 h1
    have := min_le_left (c₀ (Fin.last n)) (c₁ (Fin.last n))
    have := min_le_right (c₀ (Fin.last n)) (c₁ (Fin.last n))
    nlinarith
  exact zero_exclusion h0 hlead_t hh0 hno_imag

/-! ### Step 4: Kharitonov Rectangle Bounding Property -/

private lemma I_pow_re_im (k : ℕ) :
    ((Complex.I ^ k).re = if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0) ∧
    ((Complex.I ^ k).im = if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0) := by
  have hmod : Complex.I ^ k = Complex.I ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hmod]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  interval_cases h : k % 4 <;> simp [pow_succ]

private lemma rePart_eq_sum {n : ℕ} (c : Fin (n + 1) → ℝ) (ω : ℝ) :
    rePart c ω = ∑ k : Fin (n + 1),
      c k * ω ^ k.val * (if k.val % 4 = 0 then 1 else if k.val % 4 = 2 then -1 else 0) := by
  unfold rePart evalC
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, ← Complex.ofReal_pow, ← mul_assoc, mul_comm ((c k : ℂ)) (Complex.I ^ k.val),
    mul_assoc, ← Complex.ofReal_mul]
  rw [mul_comm (Complex.I ^ k.val), Complex.re_ofReal_mul, (I_pow_re_im k.val).1]

private lemma imPart_eq_sum {n : ℕ} (c : Fin (n + 1) → ℝ) (ω : ℝ) :
    imPart c ω = ∑ k : Fin (n + 1),
      c k * ω ^ k.val * (if k.val % 4 = 1 then 1 else if k.val % 4 = 3 then -1 else 0) := by
  unfold imPart evalC
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, ← Complex.ofReal_pow, ← mul_assoc, mul_comm ((c k : ℂ)) (Complex.I ^ k.val),
    mul_assoc, ← Complex.ofReal_mul]
  rw [mul_comm (Complex.I ^ k.val), Complex.im_ofReal_mul, (I_pow_re_im k.val).2]

/-- **Kharitonov Rectangle Property**:
For every `ω ≥ 0` and every `c` in the interval `[a, b]`:
* `rePart K₁ ω = rePart K₄ ω ≤ rePart c ω ≤ rePart K₃ ω = rePart K₂ ω`, and
* `imPart K₁ ω = imPart K₃ ω ≤ imPart c ω ≤ imPart K₄ ω = imPart K₂ ω`. -/
theorem kharitonov_rectangle {n : ℕ} {a b c : Fin (n + 1) → ℝ}
    (hc : InInterval a b c) {ω : ℝ} (hω : 0 ≤ ω) :
    (rePart (kharitonov1 a b) ω = rePart (kharitonov4 a b) ω ∧
     rePart (kharitonov3 a b) ω = rePart (kharitonov2 a b) ω ∧
     rePart (kharitonov1 a b) ω ≤ rePart c ω ∧
     rePart c ω ≤ rePart (kharitonov3 a b) ω) ∧
    (imPart (kharitonov1 a b) ω = imPart (kharitonov3 a b) ω ∧
     imPart (kharitonov4 a b) ω = imPart (kharitonov2 a b) ω ∧
     imPart (kharitonov1 a b) ω ≤ imPart c ω ∧
     imPart c ω ≤ imPart (kharitonov2 a b) ω) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [rePart_eq_sum]
    apply Finset.sum_congr rfl; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    unfold kharitonov1 kharitonov4
    interval_cases h : k.val % 4 <;> simp
  · simp only [rePart_eq_sum]
    apply Finset.sum_congr rfl; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    unfold kharitonov3 kharitonov2
    interval_cases h : k.val % 4 <;> simp
  · simp only [rePart_eq_sum]
    apply Finset.sum_le_sum; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    have ⟨hlo, hhi⟩ := hc k
    have hpow : 0 ≤ ω ^ k.val := pow_nonneg hω k.val
    unfold kharitonov1
    interval_cases h : k.val % 4 <;> simp <;> nlinarith
  · simp only [rePart_eq_sum]
    apply Finset.sum_le_sum; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    have ⟨hlo, hhi⟩ := hc k
    have hpow : 0 ≤ ω ^ k.val := pow_nonneg hω k.val
    unfold kharitonov3
    interval_cases h : k.val % 4 <;> simp <;> nlinarith
  · simp only [imPart_eq_sum]
    apply Finset.sum_congr rfl; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    unfold kharitonov1 kharitonov3
    interval_cases h : k.val % 4 <;> simp
  · simp only [imPart_eq_sum]
    apply Finset.sum_congr rfl; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    unfold kharitonov4 kharitonov2
    interval_cases h : k.val % 4 <;> simp
  · simp only [imPart_eq_sum]
    apply Finset.sum_le_sum; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    have ⟨hlo, hhi⟩ := hc k
    have hpow : 0 ≤ ω ^ k.val := pow_nonneg hω k.val
    unfold kharitonov1
    interval_cases h : k.val % 4 <;> simp <;> nlinarith
  · simp only [imPart_eq_sum]
    apply Finset.sum_le_sum; intro k _
    have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
    have ⟨hlo, hhi⟩ := hc k
    have hpow : 0 ≤ ω ^ k.val := pow_nonneg hω k.val
    unfold kharitonov2
    interval_cases h : k.val % 4 <;> simp <;> nlinarith

/-! ### Step 5: Kharitonov's Theorem -/

/-- **Kharitonov's Theorem**:
For a real interval polynomial family `a_k ≤ c_k ≤ b_k` (`k = 0, ..., n`) with `0 < a_n`,
every polynomial in the interval family is Hurwitz-stable if and only if the four Kharitonov
polynomials `K₁, K₂, K₃, K₄` are Hurwitz-stable. -/
theorem kharitonov_theorem {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k, a k ≤ b k) (han : 0 < a (Fin.last n)) :
    (∀ c, InInterval a b c → IsHurwitz c) ↔
    (IsHurwitz (kharitonov1 a b) ∧ IsHurwitz (kharitonov2 a b) ∧
     IsHurwitz (kharitonov3 a b) ∧ IsHurwitz (kharitonov4 a b)) := by
  constructor
  · intro hall
    exact ⟨hall _ (kharitonov1_inInterval hab), hall _ (kharitonov2_inInterval hab),
      hall _ (kharitonov3_inInterval hab), hall _ (kharitonov4_inInterval hab)⟩
  · rintro ⟨hK1, hK2, hK3, hK4⟩
    cases n with
    | zero =>
      intro c hc z hz
      simp only [evalC] at hz
      have hpos : 0 < c 0 := lt_of_lt_of_le han (hc 0).1
      have : c 0 = 0 := Complex.ofReal_eq_zero.mp (by simpa using hz)
      linarith
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hK1_lead : 0 < kharitonov1 a b (Fin.last (m + 1)) :=
        lt_of_lt_of_le han (kharitonov1_inInterval hab (Fin.last (m + 1))).1
      have hK2_lead : 0 < kharitonov2 a b (Fin.last (m + 1)) :=
        lt_of_lt_of_le han (kharitonov2_inInterval hab (Fin.last (m + 1))).1
      have hK3_lead : 0 < kharitonov3 a b (Fin.last (m + 1)) :=
        lt_of_lt_of_le han (kharitonov3_inInterval hab (Fin.last (m + 1))).1
      have hK4_lead : 0 < kharitonov4 a b (Fin.last (m + 1)) :=
        lt_of_lt_of_le han (kharitonov4_inInterval hab (Fin.last (m + 1))).1
      have him_13 : ∀ ω : ℝ, imPart (kharitonov1 a b) ω = imPart (kharitonov3 a b) ω := by
        intro ω
        simp only [imPart_eq_sum]
        apply Finset.sum_congr rfl; intro k _
        have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
        unfold kharitonov1 kharitonov3
        interval_cases h : k.val % 4 <;> simp
      have him_42 : ∀ ω : ℝ, imPart (kharitonov4 a b) ω = imPart (kharitonov2 a b) ω := by
        intro ω
        simp only [imPart_eq_sum]
        apply Finset.sum_congr rfl; intro k _
        have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
        unfold kharitonov4 kharitonov2
        interval_cases h : k.val % 4 <;> simp
      have hre_14 : ∀ ω : ℝ, rePart (kharitonov1 a b) ω = rePart (kharitonov4 a b) ω := by
        intro ω
        simp only [rePart_eq_sum]
        apply Finset.sum_congr rfl; intro k _
        have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
        unfold kharitonov1 kharitonov4
        interval_cases h : k.val % 4 <;> simp
      have hre_32 : ∀ ω : ℝ, rePart (kharitonov3 a b) ω = rePart (kharitonov2 a b) ω := by
        intro ω
        simp only [rePart_eq_sum]
        apply Finset.sum_congr rfl; intro k _
        have hlt : k.val % 4 < 4 := Nat.mod_lt k.val (by norm_num)
        unfold kharitonov3 kharitonov2
        interval_cases h : k.val % 4 <;> simp
      -- Every `c` in the interval is nonzero on `iℝ`.
      have hno_imag_all : ∀ c, InInterval a b c → ∀ ω : ℝ,
          evalC c (Complex.I * (ω : ℂ)) ≠ 0 := by
        -- First prove for `ω ≥ 0`, then use conjugation for `ω < 0`.
        have hnonneg : ∀ c, InInterval a b c → ∀ ω : ℝ, 0 ≤ ω →
            evalC c (Complex.I * (ω : ℂ)) ≠ 0 := by
          intro c hc ω hω
          obtain ⟨⟨_, _, hre_lo, hre_hi⟩, ⟨_, _, him_lo, him_hi⟩⟩ :=
            kharitonov_rectangle hc hω
          -- Pick `t ∈ [0, 1]` matching `rePart c ω` between `K₁` and `K₃`.
          obtain ⟨t, ht0, ht1, ht_eq⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
              (1 - t) * rePart (kharitonov1 a b) ω + t * rePart (kharitonov3 a b) ω =
                rePart c ω := by
            by_cases heq : rePart (kharitonov1 a b) ω = rePart (kharitonov3 a b) ω
            · refine ⟨0, le_refl 0, by norm_num, ?_⟩; linarith
            · have hlt : rePart (kharitonov1 a b) ω < rePart (kharitonov3 a b) ω :=
                lt_of_le_of_ne (le_trans hre_lo hre_hi) heq
              let t := (rePart c ω - rePart (kharitonov1 a b) ω) /
                (rePart (kharitonov3 a b) ω - rePart (kharitonov1 a b) ω)
              refine ⟨t, div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith), ?_⟩
              dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          -- Pick `s ∈ [0, 1]` matching `imPart c ω` between `K₁` and `K₂`.
          obtain ⟨s, hs0, hs1, hs_eq⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
              (1 - s) * imPart (kharitonov1 a b) ω + s * imPart (kharitonov2 a b) ω =
                imPart c ω := by
            by_cases heq : imPart (kharitonov1 a b) ω = imPart (kharitonov2 a b) ω
            · refine ⟨0, le_refl 0, by norm_num, ?_⟩; linarith
            · have hlt : imPart (kharitonov1 a b) ω < imPart (kharitonov2 a b) ω :=
                lt_of_le_of_ne (le_trans him_lo him_hi) heq
              let s := (imPart c ω - imPart (kharitonov1 a b) ω) /
                (imPart (kharitonov2 a b) ω - imPart (kharitonov1 a b) ω)
              refine ⟨s, div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith), ?_⟩
              dsimp [s]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          let pBot := seg (kharitonov1 a b) (kharitonov3 a b) t
          let pTop := seg (kharitonov4 a b) (kharitonov2 a b) t
          have hpBot : IsHurwitz pBot :=
            hurwitz_seg_same_im hn hK1_lead hK3_lead hK1 hK3 him_13 ht0 ht1
          have hpTop : IsHurwitz pTop :=
            hurwitz_seg_same_im hn hK4_lead hK2_lead hK4 hK2 him_42 ht0 ht1
          have hpBot_lead : 0 < pBot (Fin.last (m + 1)) :=
            seg_pos hK1_lead hK3_lead ht0 ht1
          have hpTop_lead : 0 < pTop (Fin.last (m + 1)) :=
            seg_pos hK4_lead hK2_lead ht0 ht1
          have hre_eq : ∀ ξ : ℝ, rePart pBot ξ = rePart pTop ξ := by
            intro ξ
            have hlin : ∀ c₀ c₁ : Fin (m + 2) → ℝ,
                rePart (seg c₀ c₁ t) ξ = (1 - t) * rePart c₀ ξ + t * rePart c₁ ξ := by
              intro c₀ c₁
              have h := congr_arg Complex.re (show evalC (seg c₀ c₁ t) (Complex.I * (ξ : ℂ)) =
                  ((1 - t : ℝ) : ℂ) * evalC c₀ (Complex.I * (ξ : ℂ)) +
                  (t : ℂ) * evalC c₁ (Complex.I * (ξ : ℂ)) by
                simp only [evalC, seg, Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro k _; ring)
              simpa [rePart] using h
            rw [hlin, hlin, hre_14 ξ, hre_32 ξ]
          let q := seg pBot pTop s
          have hq : IsHurwitz q :=
            hurwitz_seg_same_re hn hpBot_lead hpTop_lead hpBot hpTop hre_eq hs0 hs1
          have hq_eq : evalC q (Complex.I * (ω : ℂ)) = evalC c (Complex.I * (ω : ℂ)) := by
            have hlin_re : ∀ (c₀ c₁ : Fin (m + 2) → ℝ) (r : ℝ),
                rePart (seg c₀ c₁ r) ω = (1 - r) * rePart c₀ ω + r * rePart c₁ ω := by
              intro c₀ c₁ r
              have h := congr_arg Complex.re (show evalC (seg c₀ c₁ r) (Complex.I * (ω : ℂ)) =
                  ((1 - r : ℝ) : ℂ) * evalC c₀ (Complex.I * (ω : ℂ)) +
                  (r : ℂ) * evalC c₁ (Complex.I * (ω : ℂ)) by
                simp only [evalC, seg, Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro k _; ring)
              simpa [rePart] using h
            have hlin_im : ∀ (c₀ c₁ : Fin (m + 2) → ℝ) (r : ℝ),
                imPart (seg c₀ c₁ r) ω = (1 - r) * imPart c₀ ω + r * imPart c₁ ω := by
              intro c₀ c₁ r
              have h := congr_arg Complex.im (show evalC (seg c₀ c₁ r) (Complex.I * (ω : ℂ)) =
                  ((1 - r : ℝ) : ℂ) * evalC c₀ (Complex.I * (ω : ℂ)) +
                  (r : ℂ) * evalC c₁ (Complex.I * (ω : ℂ)) by
                simp only [evalC, seg, Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro k _; ring)
              simpa [imPart] using h
            apply Complex.ext
            · change rePart q ω = rePart c ω
              rw [hlin_re pBot pTop s, ← hre_eq ω]
              have : (1 - s) * rePart pBot ω + s * rePart pBot ω = rePart pBot ω := by ring
              rw [this, hlin_re, ht_eq]
            · change imPart q ω = imPart c ω
              rw [hlin_im pBot pTop s, hlin_im, hlin_im, ← him_13 ω, him_42 ω]
              have h1 : (1 - t) * imPart (kharitonov1 a b) ω + t * imPart (kharitonov1 a b) ω =
                  imPart (kharitonov1 a b) ω := by ring
              have h2 : (1 - t) * imPart (kharitonov2 a b) ω + t * imPart (kharitonov2 a b) ω =
                  imPart (kharitonov2 a b) ω := by ring
              rw [h1, h2, hs_eq]
          intro h0
          rw [← hq_eq] at h0
          have hlt := hq (Complex.I * (ω : ℂ)) h0
          simp at hlt
        intro c hc ω
        by_cases hω : 0 ≤ ω
        · exact hnonneg c hc ω hω
        · intro h0
          have h0' : evalC c (Complex.I * ((-ω : ℝ) : ℂ)) = 0 := by
            rw [evalC_neg_imag, h0, map_zero]
          exact hnonneg c hc (-ω) (by linarith) h0'
      -- Now apply the zero exclusion principle along the segment `[K₁, c]`.
      intro c hc
      have hc_lead : 0 < c (Fin.last (m + 1)) := lt_of_lt_of_le han (hc (Fin.last (m + 1))).1
      apply zero_exclusion hK1_lead hc_lead hK1
      intro t ⟨ht0, ht1⟩ ω
      apply hno_imag_all (seg (kharitonov1 a b) c t) _ ω
      intro k
      have ⟨h1lo, h1hi⟩ := kharitonov1_inInterval hab k
      have ⟨hclo, hchi⟩ := hc k
      dsimp [seg]
      exact ⟨by nlinarith, by nlinarith⟩

end Kharitonov
