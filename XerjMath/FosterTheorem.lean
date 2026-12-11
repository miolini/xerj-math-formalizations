module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Foster's Theorem

This file formalizes **Foster's theorem** for finite connected electrical networks and graphs:

* `FosterTheorem.weightedLaplacian`: the weighted graph Laplacian `L` for symmetric conductances
  `c : V → V → ℝ`.
* `FosterTheorem.laplacian`: the unweighted graph Laplacian `L_G` of a `SimpleGraph V`.
* `FosterTheorem.pseudoinverse`: the Moore–Penrose pseudoinverse `L⁺` of a real symmetric matrix,
  together with its defining properties (`mul_pseudoinverse_mul`, `pseudoinverse_mul_pseudoinverse`,
  `isHermitian_pseudoinverse`).
* `FosterTheorem.effectiveResistance`: the effective resistance
  `R_eff(u, v) = (e_u - e_v)ᵀ L⁺ (e_u - e_v) = L⁺ u u + L⁺ v v - L⁺ u v - L⁺ v u`.
* `FosterTheorem.foster_theorem_weighted_pairs`:
  `(1 / 2) * ∑ u, ∑ v, c u v * R_eff(u, v) = |V| - 1`.
* `FosterTheorem.foster_theorem_weighted`:
  `∑ e ∈ G.edgeFinset, c(e) * R_eff(e) = |V| - 1`.
* `FosterTheorem.foster_theorem`: unweighted Foster's theorem
  `∑ e ∈ G.edgeFinset, R_eff(e) = |V| - 1`.
-/

namespace FosterTheorem

public section

/-- The weighted graph Laplacian `L` with entries `L u u = ∑ w, c u w` and `L u v = -c u v`
for `u ≠ v`. -/
def weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v => if u = v then ∑ w : V, c u w else -c u v

/-- The unweighted graph Laplacian `L_G` of a finite simple graph `G`. -/
def laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  weightedLaplacian (fun u v => if G.Adj u v then 1 else 0)

/-- The weighted Laplacian of symmetric conductances is symmetric (`IsHermitian`). -/
theorem isHermitian_weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u) :
    (weightedLaplacian c).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, weightedLaplacian, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', hsym]

/-- The unweighted graph Laplacian is symmetric (`IsHermitian`). -/
theorem isHermitian_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (laplacian G).IsHermitian :=
  isHermitian_weightedLaplacian fun u v => by
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
      simp [h, h']

/-- The Moore–Penrose pseudoinverse `A⁺ = U * diag(λ⁻¹) * Uᵀ` of a real symmetric matrix `A`
(using Lean's convention `0⁻¹ = 0`). -/
noncomputable def pseudoinverse {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) : Matrix V V ℝ :=
  (hA.eigenvectorUnitary : Matrix V V ℝ) *
    Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) *
    star (hA.eigenvectorUnitary : Matrix V V ℝ)

/-- The pseudoinverse of a real symmetric matrix is symmetric. -/
theorem isHermitian_pseudoinverse {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (pseudoinverse hA).IsHermitian := by
  unfold Matrix.IsHermitian pseudoinverse
  change star ((hA.eigenvectorUnitary : Matrix V V ℝ) *
    Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) *
    star (hA.eigenvectorUnitary : Matrix V V ℝ)) = _
  simp [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]

/-- First Moore–Penrose identity: `A * A⁺ * A = A`. -/
theorem mul_pseudoinverse_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A * pseudoinverse hA * A = A := by
  set U : Matrix V V ℝ := hA.eigenvectorUnitary.1
  set d : V → ℝ := hA.eigenvalues
  have hspec : A = U * Matrix.diagonal d * star U := by
    simpa [U, d, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hpinv : pseudoinverse hA = U * Matrix.diagonal (fun i => (d i)⁻¹) * star U := rfl
  rw [hpinv, hspec]
  calc
    (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * star U) *
        (U * Matrix.diagonal d * star U)
      = U * (Matrix.diagonal d * (star U * U) * Matrix.diagonal (fun i => (d i)⁻¹) *
          (star U * U) * Matrix.diagonal d) * star U := by simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => d i * (d i)⁻¹ * d i) * star U := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
    _ = U * Matrix.diagonal d * star U := by
          congr 2
          congr 1; ext i; by_cases h : d i = 0
          · simp [h]
          · rw [mul_inv_cancel₀ h, one_mul]

/-- Second Moore–Penrose identity: `A⁺ * A * A⁺ = A⁺`. -/
theorem pseudoinverse_mul_pseudoinverse {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    pseudoinverse hA * A * pseudoinverse hA = pseudoinverse hA := by
  set U : Matrix V V ℝ := hA.eigenvectorUnitary.1
  set d : V → ℝ := hA.eigenvalues
  have hspec : A = U * Matrix.diagonal d * star U := by
    simpa [U, d, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hpinv : pseudoinverse hA = U * Matrix.diagonal (fun i => (d i)⁻¹) * star U := rfl
  rw [hpinv, hspec]
  calc
    (U * Matrix.diagonal (fun i => (d i)⁻¹) * star U) * (U * Matrix.diagonal d * star U) *
        (U * Matrix.diagonal (fun i => (d i)⁻¹) * star U)
      = U * (Matrix.diagonal (fun i => (d i)⁻¹) * (star U * U) * Matrix.diagonal d *
          (star U * U) * Matrix.diagonal (fun i => (d i)⁻¹)) * star U := by simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (d i)⁻¹ * d i * (d i)⁻¹) * star U := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
    _ = U * Matrix.diagonal (fun i => (d i)⁻¹) * star U := by
          congr 2
          congr 1; ext i; by_cases h : d i = 0
          · simp [h]
          · rw [inv_mul_cancel₀ h, one_mul]

/-- The effective resistance `R_eff(u, v) = (e_u - e_v)ᵀ L⁺ (e_u - e_v)` between vertices `u` and
`v` with respect to a Laplacian pseudoinverse `L⁺`. -/
def effectiveResistance {V : Type*} [DecidableEq V] (Lplus : Matrix V V ℝ) (u v : V) : ℝ :=
  Lplus u u + Lplus v v - Lplus u v - Lplus v u

/-- `effectiveResistance L⁺ u v` equals the quadratic form `(e_u - e_v)ᵀ L⁺ (e_u - e_v)`. -/
theorem effectiveResistance_eq_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (Lplus : Matrix V V ℝ) (u v : V) :
    effectiveResistance Lplus u v =
      dotProduct (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ))
        (Lplus.mulVec (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ))) := by
  simp only [effectiveResistance, dotProduct, Matrix.mulVec, Pi.sub_apply,
    Finset.sum_sub_distrib, mul_sub, sub_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end

private lemma quadForm_weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u) (hdiag : ∀ u, c u u = 0) (x : V → ℝ) :
    dotProduct x ((weightedLaplacian c).mulVec x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * (x u - x v) ^ 2 := by
  have hlhs : dotProduct x ((weightedLaplacian c).mulVec x) =
      ∑ u : V, (∑ v : V, c u v) * x u ^ 2 - ∑ u : V, ∑ v : V, c u v * (x u * x v) := by
    have hmul : ∀ u : V, ((weightedLaplacian c).mulVec x) u =
        (∑ w : V, c u w) * x u - ∑ v : V, c u v * x v := by
      intro u
      simp only [Matrix.mulVec, dotProduct, weightedLaplacian, Matrix.of_apply]
      have hsplit : ∑ v : V, (if u = v then ∑ w : V, c u w else -c u v) * x v =
          (∑ w : V, c u w) * x u - ∑ v ∈ Finset.univ.erase u, c u v * x v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [↓reduceIte, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        simp [hne]
      rw [hsplit]
      have herase : ∑ v : V, c u v * x v =
          c u u * x u + ∑ v ∈ Finset.univ.erase u, c u v * x v :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
      rw [herase, hdiag u, zero_mul, zero_add]
    simp only [dotProduct, hmul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
  have hrhs : ∑ u : V, ∑ v : V, c u v * (x u - x v) ^ 2 =
      2 * (∑ u : V, (∑ v : V, c u v) * x u ^ 2 - ∑ u : V, ∑ v : V, c u v * (x u * x v)) := by
    have hexp : ∀ u v : V, c u v * (x u - x v) ^ 2 =
        c u v * x u ^ 2 + c u v * x v ^ 2 - 2 * (c u v * (x u * x v)) := fun u v => by ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ u : V, ∑ v : V, c u v * x u ^ 2 = ∑ u : V, (∑ v : V, c u v) * x u ^ 2 :=
      Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ u : V, ∑ v : V, c u v * x v ^ 2 = ∑ u : V, (∑ v : V, c u v) * x u ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [hsym _ v]
      exact (Finset.sum_mul _ _ _).symm
    rw [h1, h2]
    ring
  rw [hlhs, hrhs]
  ring

private lemma const_of_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hzero : ∀ u v, ¬ G.Adj u v → c u v = 0)
    {x : V → ℝ} (hx : (weightedLaplacian c).mulVec x = 0) :
    ∀ u v : V, x u = x v := by
  have hdiag : ∀ u, c u u = 0 := fun u => hzero u u (G.loopless.irrefl u)
  have hnonneg : ∀ u v, 0 ≤ c u v := fun u v => by
    by_cases h : G.Adj u v
    · exact (hpos u v h).le
    · rw [hzero u v h]
  have hq : ∑ u : V, ∑ v : V, c u v * (x u - x v) ^ 2 = 0 := by
    have := quadForm_weightedLaplacian hsym hdiag x
    rw [hx, dotProduct_zero] at this
    linarith
  have hadj : ∀ u v : V, G.Adj u v → x u = x v := by
    intro u v huv
    have h1 : ∑ v' : V, c u v' * (x u - x v') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
        Finset.sum_nonneg fun v' _ => mul_nonneg (hnonneg u' v') (sq_nonneg _)).mp hq u
        (Finset.mem_univ u)
    have h2 : c u v * (x u - x v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v' _ =>
        mul_nonneg (hnonneg u v') (sq_nonneg _)).mp h1 v (Finset.mem_univ v)
    have hsq : (x u - x v) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (hpos u v huv).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  intro u v
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

private lemma card_eigenvalues_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hzero : ∀ u v, ¬ G.Adj u v → c u v = 0) :
    (Finset.univ.filter (fun i : V =>
      (isHermitian_weightedLaplacian hsym).eigenvalues i ≠ 0)).card = Fintype.card V - 1 := by
  set hL := isHermitian_weightedLaplacian hsym
  have : Nonempty V := hconn.nonempty
  -- First show `|{i | λ_i = 0}| = 1`
  have hcard_zero : (Finset.univ.filter (fun i : V => hL.eigenvalues i = 0)).card = 1 := by
    refine le_antisymm ?_ ?_
    · -- At most 1 zero eigenvalue (eigenvectors are constant and orthonormal)
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      by_contra hij
      have hbi : (weightedLaplacian c).mulVec (hL.eigenvectorBasis i) = 0 := by
        rw [hL.mulVec_eigenvectorBasis i, hi.2, zero_smul]
      have hbj : (weightedLaplacian c).mulVec (hL.eigenvectorBasis j) = 0 := by
        rw [hL.mulVec_eigenvectorBasis j, hj.2, zero_smul]
      have hci := const_of_mulVec_eq_zero hconn hsym hpos hzero hbi
      have hcj := const_of_mulVec_eq_zero hconn hsym hpos hzero hbj
      obtain ⟨v₀⟩ := hconn.nonempty
      have horth : inner ℝ (hL.eigenvectorBasis i) (hL.eigenvectorBasis j) = 0 :=
        hL.eigenvectorBasis.orthonormal.2 hij
      have hi1 : ‖hL.eigenvectorBasis i‖ = 1 := hL.eigenvectorBasis.orthonormal.1 i
      have hj1 : ‖hL.eigenvectorBasis j‖ = 1 := hL.eigenvectorBasis.orthonormal.1 j
      have hci_ne : hL.eigenvectorBasis i v₀ ≠ 0 := by
        intro h0
        have : hL.eigenvectorBasis i = 0 := by ext v; rw [hci v v₀, h0]; rfl
        simp [this] at hi1
      have hcj_ne : hL.eigenvectorBasis j v₀ ≠ 0 := by
        intro h0
        have : hL.eigenvectorBasis j = 0 := by ext v; rw [hcj v v₀, h0]; rfl
        simp [this] at hj1
      have hinner : inner ℝ (hL.eigenvectorBasis i) (hL.eigenvectorBasis j) =
          (Fintype.card V : ℝ) * (hL.eigenvectorBasis i v₀ * hL.eigenvectorBasis j v₀) := by
        rw [PiLp.inner_apply]
        calc
          ∑ v : V, inner ℝ (hL.eigenvectorBasis i v) (hL.eigenvectorBasis j v)
            = ∑ _v : V, (hL.eigenvectorBasis i v₀ * hL.eigenvectorBasis j v₀) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [hci v v₀, hcj v v₀, real_inner_eq_re_inner]; simp [mul_comm]
          _ = (Fintype.card V : ℝ) * (hL.eigenvectorBasis i v₀ * hL.eigenvectorBasis j v₀) := by
                simp
      rw [hinner] at horth
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have := (mul_eq_zero.mp horth).resolve_left hcard_ne
      rcases mul_eq_zero.mp this with h | h
      · exact hci_ne h
      · exact hcj_ne h
    · -- At least 1 zero eigenvalue (the constant vector `1` is in `ker L`)
      rw [Finset.one_le_card]
      set ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V => (1 : ℝ))
      have hones_ne : ones ≠ 0 := by
        intro h0
        obtain ⟨v₀⟩ := hconn.nonempty
        have := congrArg (fun x : EuclideanSpace ℝ V => x v₀) h0
        simp [ones] at this
      have hones_ker : (weightedLaplacian c).mulVec ones.ofLp = 0 := by
        ext u
        simp only [Matrix.mulVec, dotProduct, weightedLaplacian, Matrix.of_apply, Pi.zero_apply,
          ones, mul_one]
        have hdiag : c u u = 0 := hzero u u (G.loopless.irrefl u)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [↓reduceIte]
        have herase : ∑ v ∈ Finset.univ.erase u, (if u = v then ∑ w, c u w else -c u v) =
            -(∑ v ∈ Finset.univ.erase u, c u v) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
          simp [hne]
        rw [herase, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag, zero_add]
        ring
      have hsum_pos : 0 < ∑ i : V, ‖inner ℝ (hL.eigenvectorBasis i) ones‖ ^ 2 := by
        rw [hL.eigenvectorBasis.sum_sq_norm_inner_right ones]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hones_ne)
      have hex : ∃ i : V, inner ℝ (hL.eigenvectorBasis i) ones ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ i : V, ‖inner ℝ (hL.eigenvectorBasis i) ones‖ ^ 2 = 0 := by
          simp [hall]
        linarith
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      have hinner0 : inner ℝ (Matrix.toEuclideanLin (weightedLaplacian c) (hL.eigenvectorBasis i))
          ones = 0 := by
        calc
          inner ℝ (Matrix.toEuclideanLin (weightedLaplacian c) (hL.eigenvectorBasis i)) ones
            = inner ℝ (hL.eigenvectorBasis i)
                (Matrix.toEuclideanLin (weightedLaplacian c) ones) :=
                (Matrix.isSymmetric_toEuclideanLin_iff.mpr hL) _ _
          _ = inner ℝ (hL.eigenvectorBasis i) 0 := by
                congr 1; ext v; exact congrFun hones_ker v
          _ = 0 := inner_zero_right _
      have heig : Matrix.toEuclideanLin (weightedLaplacian c) (hL.eigenvectorBasis i) =
          hL.eigenvalues i • hL.eigenvectorBasis i := by
        ext v
        exact congrFun (hL.mulVec_eigenvectorBasis i) v
      rw [heig, inner_smul_left] at hinner0
      exact (mul_eq_zero.mp (by simpa using hinner0)).resolve_right hi
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun i => hL.eigenvalues i = 0)
  simp only [Finset.card_univ] at hcomp
  change (Finset.univ.filter (fun i : V => ¬ hL.eigenvalues i = 0)).card = Fintype.card V - 1
  omega

private lemma trace_mul_pseudoinverse {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Matrix.trace (A * pseudoinverse hA) =
      ((Finset.univ.filter (fun i : V => hA.eigenvalues i ≠ 0)).card : ℝ) := by
  set U : Matrix V V ℝ := hA.eigenvectorUnitary.1
  set d : V → ℝ := hA.eigenvalues
  have hspec : A = U * Matrix.diagonal d * star U := by
    simpa [U, d, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hpinv : pseudoinverse hA = U * Matrix.diagonal (fun i => (d i)⁻¹) * star U := rfl
  have hprod : A * pseudoinverse hA =
      U * Matrix.diagonal (fun i => d i * (d i)⁻¹) * star U := by
    rw [hpinv, hspec]
    calc
      (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * star U)
        = U * (Matrix.diagonal d * (star U * U) * Matrix.diagonal (fun i => (d i)⁻¹)) * star U := by
            simp [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d i = 0 <;> simp [d, h]

private lemma sum_effectiveResistance_eq_two_trace {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u) (hdiag : ∀ u, c u u = 0)
    (Lplus : Matrix V V ℝ) :
    ∑ u : V, ∑ v : V, c u v * effectiveResistance Lplus u v =
      2 * Matrix.trace (weightedLaplacian c * Lplus) := by
  have htr : Matrix.trace (weightedLaplacian c * Lplus) =
      ∑ u : V, (∑ w : V, c u w) * Lplus u u - ∑ u : V, ∑ v : V, c u v * Lplus v u := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, weightedLaplacian, Matrix.of_apply]
    have hinner : ∀ u : V,
        ∑ v : V, (if u = v then ∑ w : V, c u w else -c u v) * Lplus v u =
          (∑ w : V, c u w) * Lplus u u - ∑ v : V, c u v * Lplus v u := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [↓reduceIte]
      have herase : ∑ v ∈ Finset.univ.erase u,
          (if u = v then ∑ w : V, c u w else -c u v) * Lplus v u =
          -(∑ v ∈ Finset.univ.erase u, c u v * Lplus v u) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        simp [hne]
      rw [herase]
      have hfull : ∑ v : V, c u v * Lplus v u =
          c u u * Lplus u u + ∑ v ∈ Finset.univ.erase u, c u v * Lplus v u :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
      rw [hfull, hdiag u, zero_mul, zero_add]
      ring
    simp_rw [hinner, Finset.sum_sub_distrib]
  have hsum : ∑ u : V, ∑ v : V, c u v * effectiveResistance Lplus u v =
      (∑ u : V, ∑ v : V, c u v * Lplus u u) + (∑ u : V, ∑ v : V, c u v * Lplus v v) -
        (∑ u : V, ∑ v : V, c u v * Lplus u v) - (∑ u : V, ∑ v : V, c u v * Lplus v u) := by
    simp only [effectiveResistance, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ v : V, c u v * Lplus u u = ∑ u : V, (∑ w : V, c u w) * Lplus u u :=
    Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
  have h2 : ∑ u : V, ∑ v : V, c u v * Lplus v v = ∑ u : V, (∑ w : V, c u w) * Lplus u u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [hsym _ v]
    exact (Finset.sum_mul _ _ _).symm
  have h3 : ∑ u : V, ∑ v : V, c u v * Lplus u v = ∑ u : V, ∑ v : V, c u v * Lplus v u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hsym v u]
  rw [hsum, h1, h2, h3, htr]
  ring

public section

/-- **Foster's theorem (weighted, ordered-pair sum form)**:
For a finite connected undirected graph `G` on `V` with symmetric positive edge conductances `c`,
`(1 / 2) * ∑ u, ∑ v, c u v * R_eff(u, v) = |V| - 1`. -/
theorem foster_theorem_weighted_pairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hzero : ∀ u v, ¬ G.Adj u v → c u v = 0) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      c u v * effectiveResistance (pseudoinverse (isHermitian_weightedLaplacian hsym)) u v =
      (Fintype.card V - 1 : ℕ) := by
  have hdiag : ∀ u, c u u = 0 := fun u => hzero u u (G.loopless.irrefl u)
  rw [sum_effectiveResistance_eq_two_trace hsym hdiag,
    trace_mul_pseudoinverse (isHermitian_weightedLaplacian hsym),
    card_eigenvalues_ne_zero hconn hsym hpos hzero]
  ring

/-- The conductance-weighted effective resistance of an undirected edge `e : Sym2 V`. -/
def edgeWeightedResistance {V : Type*} [DecidableEq V]
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u) (Lplus : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => c u v * effectiveResistance Lplus u v, fun u v => by
    simp only [effectiveResistance, hsym u v]; ring⟩

/-- **Foster's theorem (weighted, undirected edge-set form)**:
For a finite connected undirected graph `G` on `V` with symmetric positive edge conductances `c`,
`∑ e ∈ G.edgeFinset, c(e) * R_eff(e) = |V| - 1`. -/
theorem foster_theorem_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {c : V → V → ℝ} (hsym : ∀ u v, c u v = c v u)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hzero : ∀ u v, ¬ G.Adj u v → c u v = 0) :
    ∑ e ∈ G.edgeFinset,
      edgeWeightedResistance hsym (pseudoinverse (isHermitian_weightedLaplacian hsym)) e =
      (Fintype.card V - 1 : ℕ) := by
  set Lplus := pseudoinverse (isHermitian_weightedLaplacian hsym)
  have h2 : 2 * ∑ e ∈ G.edgeFinset, edgeWeightedResistance hsym Lplus e =
      ∑ u : V, ∑ v : V, c u v * effectiveResistance Lplus u v := by
    have hsum_edge : 2 * ∑ e ∈ G.edgeFinset, edgeWeightedResistance hsym Lplus e =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, c u v * effectiveResistance Lplus u v := by
      have hdart : ∑ d : G.Dart, c d.fst d.snd * effectiveResistance Lplus d.fst d.snd =
          2 * ∑ e ∈ G.edgeFinset, edgeWeightedResistance hsym Lplus e := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset G.Dart))
          (t := G.edgeFinset)
          (g := fun d : G.Dart => d.edge)
          (f := fun d : G.Dart => c d.fst d.snd * effectiveResistance Lplus d.fst d.snd)
          (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)
        rw [← hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          have hne : u ≠ v := G.ne_of_adj huv
          let d₁ : G.Dart := ⟨(u, v), huv⟩
          let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
          have hd_ne : d₁ ≠ d₂ := fun h => hne (congrArg (fun d : G.Dart => d.fst) h)
          have hfilter : Finset.univ.filter (fun d : G.Dart => d.edge = s(u, v)) = {d₁, d₂} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; cases d with | mk p hp => cases p; simp_all [d₁]
              · right; cases d with | mk p hp => cases p; simp_all [d₂]
            · rintro (rfl | rfl)
              · left; exact ⟨rfl, rfl⟩
              · right; exact ⟨rfl, rfl⟩
          rw [hfilter, Finset.sum_pair hd_ne]
          simp only [d₁, d₂, edgeWeightedResistance, Sym2.lift_mk, effectiveResistance, hsym v u]
          ring
      rw [← hdart]
      -- Biject `G.Dart` with `Σ u, G.neighborFinset u`
      have hsigma :
          ∑ u : V, ∑ v ∈ G.neighborFinset u, c u v * effectiveResistance Lplus u v =
            ∑ p ∈ (Finset.univ : Finset V).sigma (fun u => G.neighborFinset u),
              c p.1 p.2 * effectiveResistance Lplus p.1 p.2 :=
        Finset.sum_sigma' _ _ (fun u v => c u v * effectiveResistance Lplus u v)
      rw [hsigma]
      refine Finset.sum_bij (fun d _ => ⟨d.fst, d.snd⟩)
        (fun d _ => by simp [d.adj])
        (fun d₁ _ d₂ _ h => by
          rcases d₁ with ⟨⟨u₁, v₁⟩, hp₁⟩
          rcases d₂ with ⟨⟨u₂, v₂⟩, hp₂⟩
          have h1 : u₁ = u₂ := congrArg Sigma.fst h
          have h2 : v₁ = v₂ := by simpa using congrArg Sigma.snd h
          subst h1; subst h2; rfl)
        (fun ⟨u, v⟩ huv => ⟨⟨(u, v), by simpa using huv⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_edge]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
    intro v _ hv
    have hnadj : ¬ G.Adj u v := by simpa using hv
    simp [hzero u v hnadj]
  have hpairs := foster_theorem_weighted_pairs hconn hsym hpos hzero
  linarith

/-- **Foster's theorem (unweighted graph form)**:
For any finite connected undirected graph `G` on `V`, the sum of the effective resistances over
all edges of `G` equals `|V| - 1`. -/
theorem foster_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => effectiveResistance (pseudoinverse (isHermitian_laplacian G)) u v,
        fun u v => by simp only [effectiveResistance]; ring⟩ e =
      (Fintype.card V - 1 : ℕ) := by
  have hsym : ∀ u v : V, (if G.Adj u v then (1 : ℝ) else 0) = if G.Adj v u then 1 else 0 :=
    fun u v => by
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
        simp [h, h']
  have h := foster_theorem_weighted G hconn hsym
    (fun u v huv => by simp [huv])
    (fun u v huv => by simp [huv])
  convert h using 2 with e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    simp [edgeWeightedResistance, huv, laplacian]

end

end FosterTheorem
