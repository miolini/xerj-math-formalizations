module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace TsenTheorem

open MvPolynomial

/-- Every system of `s.card < N` polynomials in `MvPolynomial (Fin N) K` over an
algebraically closed field `K`, all vanishing at `0`, admits a nontrivial common zero `c ≠ 0`. -/
theorem exists_nontrivial_zero_of_lt {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
    (s : Finset (MvPolynomial (Fin N) K)) (hs_card : s.card < N)
    (hs0 : ∀ f ∈ s, MvPolynomial.eval 0 f = 0) :
    ∃ c : Fin N → K, c ≠ 0 ∧ ∀ f ∈ s, MvPolynomial.eval c f = 0 := by
  let M : Ideal (MvPolynomial (Fin N) K) := vanishingIdeal K {(0 : Fin N → K)}
  have hM_prime : M.IsPrime := inferInstance
  have hle_M : Ideal.span (s : Set (MvPolynomial (Fin N) K)) ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]
    exact hs0 f hf
  obtain ⟨P, hP_min, hPM⟩ := Ideal.exists_minimalPrimes_le hle_M
  have hP_prime : P.IsPrime := hP_min.1.1
  have hP_height : P.height ≤ s.card :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP_min
  -- Lower bound `N ≤ M.height` via the chain of prime ideals `P_k = ker (eval (if i < k then 0 else X i))`
  have hM_height : (N : ENat) ≤ M.height := by
    let φ : ℕ → MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) K := fun k =>
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin N => if i.1 < k then 0 else MvPolynomial.X i)
    have hprime : ∀ k, (RingHom.ker (φ k)).IsPrime := fun k => RingHom.ker_isPrime _
    have hstrict : ∀ k < N, RingHom.ker (φ k) < RingHom.ker (φ (k + 1)) := by
      intro k hk
      refine lt_of_le_of_ne ?_ ?_
      · intro f hf
        rw [RingHom.mem_ker] at hf ⊢
        have heq : φ (k + 1) = (φ (k + 1)).comp (φ k) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [φ]
          · intro i
            simp only [RingHom.coe_comp, Function.comp_apply, φ, eval₂Hom_X']
            by_cases h1 : i.1 < k + 1 <;> by_cases h2 : i.1 < k
            · simp only [h1, h2, ↓reduceIte, map_zero]
            · simp only [h1, h2, ↓reduceIte, eval₂Hom_X']
            · exfalso; omega
            · simp only [h1, h2, ↓reduceIte, eval₂Hom_X']
        rw [heq, RingHom.comp_apply, hf, map_zero]
      · intro heq
        have hk_mem : MvPolynomial.X ⟨k, hk⟩ ∈ RingHom.ker (φ (k + 1)) := by
          change φ (k + 1) (MvPolynomial.X ⟨k, hk⟩) = 0
          simp [φ]
        rw [← heq] at hk_mem
        change φ k (MvPolynomial.X ⟨k, hk⟩) = 0 at hk_mem
        simp only [φ, eval₂Hom_X', lt_self_iff_false, ↓reduceIte] at hk_mem
        exact MvPolynomial.X_ne_zero _ hk_mem
    have hchain : ∀ k ≤ N, (k : ENat) ≤ (RingHom.ker (φ k)).height := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt := hstrict k hk
        have hk_le : (k : ENat) ≤ (RingHom.ker (φ k)).height := ih (Nat.le_of_succ_le hk)
        calc ((k + 1 : ℕ) : ENat)
            = (k : ENat) + 1 := by push_cast; rfl
          _ ≤ (RingHom.ker (φ k)).height + 1 := add_le_add_left hk_le 1
          _ ≤ (RingHom.ker (φ (k + 1))).height :=
            Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hlast_le : RingHom.ker (φ N) ≤ M := by
      intro f hf
      rw [mem_vanishingIdeal_singleton_iff]
      change φ N f = 0 at hf
      have heval : ∀ g : MvPolynomial (Fin N) K,
          MvPolynomial.aeval (0 : Fin N → K) g =
            MvPolynomial.aeval (0 : Fin N → K) (φ N g) := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a => simp [φ]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp => simp [φ]
      rw [heval f, hf, map_zero]
    exact (hchain N le_rfl).trans (Ideal.height_mono hlast_le)
  have hP_ne_M : P ≠ M := by
    intro hPM_eq
    rw [hPM_eq] at hP_height
    have h1 : (N : ENat) ≤ s.card := le_trans hM_height hP_height
    have h2 : N ≤ s.card := by exact_mod_cast h1
    omega
  have hnot_sub : ¬ (zeroLocus K P ⊆ {(0 : Fin N → K)}) := by
    intro hsub
    have hM_le_P : M ≤ P := by
      calc M = vanishingIdeal K {(0 : Fin N → K)} := rfl
        _ ≤ vanishingIdeal K (zeroLocus K P) := vanishingIdeal_anti_mono hsub
        _ = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
    exact hP_ne_M (le_antisymm hPM hM_le_P)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨c, hcP, hc0⟩ := hnot_sub
  refine ⟨c, hc0, fun f hf => ?_⟩
  exact hcP f (hP_min.1.2 (Ideal.subset_span hf))

/-- **Tsen's theorem** (polynomial ring form):
For an algebraically closed field `K`, every homogeneous polynomial `P ∈ MvPolynomial (Fin n) K[X]`
of total degree `d ≥ 1` with `d < n` has a nontrivial zero `x : Fin n → K[X]` (`x ≠ 0` and
`MvPolynomial.eval x P = 0`). -/
theorem tsen_theorem_polynomial {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n)
    (P : MvPolynomial (Fin n) (Polynomial K))
    (hP : MvPolynomial.IsHomogeneous P d) :
    ∃ x : Fin n → Polynomial K, x ≠ 0 ∧ MvPolynomial.eval x P = 0 := by
  classical
  let M : ℕ := P.support.sup (fun m => (P.coeff m).natDegree)
  let R : ℕ := M + d * M + 1
  let N : ℕ := n * (M + 1)
  have hRN : R < N := by
    dsimp only [R, N]
    have hn : d + 1 ≤ n := hdn
    have h1 : (d + 1) * M + 1 ≤ n * M + 1 := by gcongr
    nlinarith
  let e : Fin n × Fin (M + 1) ≃ Fin N := finProdFinEquiv
  let Xpoly : Fin n → Polynomial (MvPolynomial (Fin N) K) := fun i =>
    ∑ j : Fin (M + 1), Polynomial.C (MvPolynomial.X (e (i, j))) * Polynomial.X ^ j.1
  let P_lift : MvPolynomial (Fin n) (Polynomial (MvPolynomial (Fin N) K)) :=
    MvPolynomial.map (Polynomial.mapRingHom MvPolynomial.C) P
  let F : Polynomial (MvPolynomial (Fin N) K) := MvPolynomial.eval Xpoly P_lift
  let s : Finset (MvPolynomial (Fin N) K) :=
    (Finset.univ : Finset (Fin R)).image (fun r => F.coeff r.1)
  have hs_card : s.card < N := calc
    s.card ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_image_le
    _ = R := Finset.card_fin R
    _ < N := hRN
  have hF_eval : ∀ c : Fin N → K,
      F.map (MvPolynomial.eval c) =
        MvPolynomial.eval (fun i => (Xpoly i).map (MvPolynomial.eval c)) P := by
    intro c
    let evc : Polynomial (MvPolynomial (Fin N) K) →+* Polynomial K :=
      Polynomial.mapRingHom (MvPolynomial.eval c)
    have hevc_comp : evc.comp (Polynomial.mapRingHom MvPolynomial.C) = RingHom.id (Polynomial K) := by
      ext a
      · simp [evc]
      · simp [evc]
    change evc (MvPolynomial.eval Xpoly P_lift) = _
    rw [show P_lift = MvPolynomial.map (Polynomial.mapRingHom MvPolynomial.C) P from rfl]
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂ P (Polynomial.mapRingHom MvPolynomial.C) evc Xpoly]
    rw [hevc_comp]
    rfl
  have hs0 : ∀ f ∈ s, MvPolynomial.eval 0 f = 0 := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨r, _, rfl⟩
    have hX0 : (fun i => (Xpoly i).map (MvPolynomial.eval (0 : Fin N → K))) = 0 := by
      funext i
      simp [Xpoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]
    have hF0 : F.map (MvPolynomial.eval (0 : Fin N → K)) = 0 := by
      rw [hF_eval 0, hX0]
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_eq_zero fun m hm => ?_
      have hdeg : ∑ i, m i = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (mem_support_iff.mp hm)
      have hne0 : ∃ i, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i, m i = 0 := Finset.sum_eq_zero fun i _ => hall i
        omega
      obtain ⟨i₀, hi₀⟩ := hne0
      have hprod0 : (∏ i : Fin n, (0 : Polynomial K) ^ m i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀)
      simp only [Pi.zero_apply]
      rw [hprod0, mul_zero]
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff r.1) hF0
    simpa [Polynomial.coeff_map] using hcoeff
  obtain ⟨c, hc0, hc_zero⟩ := exists_nontrivial_zero_of_lt s hs_card hs0
  let x : Fin n → Polynomial K := fun i => (Xpoly i).map (MvPolynomial.eval c)
  have hx_ne : x ≠ 0 := by
    have hk : ∃ k : Fin N, c k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc0 (funext hall)
    obtain ⟨k, hk0⟩ := hk
    let ij := e.symm k
    have hcoeff : (x ij.1).coeff ij.2.1 = c k := by
      simp only [x, Xpoly, Polynomial.coeff_map]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ij.2]
      · simp [ij]
      · intro b _ hb
        have hne : ij.2.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ ij.2) hmem
    intro hx0
    rw [hx0, Pi.zero_apply, Polynomial.coeff_zero] at hcoeff
    exact hk0 hcoeff.symm
  have hx_eval : MvPolynomial.eval x P = 0 := by
    have hdeg_x : ∀ i : Fin n, (x i).natDegree ≤ M := by
      intro i
      refine Polynomial.natDegree_map_le.trans ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      exact Nat.lt_succ_iff.mp j.2
    have hdeg_eval : ∀ k : ℕ, R ≤ k → (MvPolynomial.eval x P).coeff k = 0 := by
      intro k hk
      rw [MvPolynomial.eval_eq', ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_deg : (P.coeff m).natDegree ≤ M := Finset.le_sup (f := fun m => (P.coeff m).natDegree) hm
      have hprod_deg : (∏ i : Fin n, x i ^ m i).natDegree ≤ d * M := by
        calc (∏ i : Fin n, x i ^ m i).natDegree
            ≤ ∑ i : Fin n, (x i ^ m i).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ i : Fin n, m i * (x i).natDegree := by
              gcongr with i _
              exact Polynomial.natDegree_pow_le
          _ ≤ ∑ i : Fin n, m i * M := by
              gcongr with i _
              exact hdeg_x i
          _ = (∑ i : Fin n, m i) * M := by rw [Finset.sum_mul]
          _ = d * M := by
              congr 1
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (mem_support_iff.mp hm)
      have hterm_deg : (P.coeff m * ∏ i : Fin n, x i ^ m i).natDegree < R := by
        calc (P.coeff m * ∏ i : Fin n, x i ^ m i).natDegree
            ≤ (P.coeff m).natDegree + (∏ i : Fin n, x i ^ m i).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ M + d * M := add_le_add hm_deg hprod_deg
          _ < R := Nat.lt_succ_self _
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hterm_deg hk)
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < R
    · rw [← hF_eval c, Polynomial.coeff_map]
      exact hc_zero (F.coeff k) (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
    · exact hdeg_eval k (le_of_not_gt hk)
  exact ⟨x, hx_ne, hx_eval⟩

/-- **Tsen's theorem** (`C₁` property of `RatFunc K`):
For an algebraically closed field `K`, every homogeneous polynomial `P ∈ MvPolynomial (Fin n) (RatFunc K)`
of total degree `d ≥ 1` with `d < n` has a nontrivial zero `x : Fin n → RatFunc K`
(`x ≠ 0` and `MvPolynomial.eval x P = 0`). -/
theorem tsen_theorem {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n)
    (P : MvPolynomial (Fin n) (RatFunc K))
    (hP : MvPolynomial.IsHomogeneous P d) :
    ∃ x : Fin n → RatFunc K, x ≠ 0 ∧ MvPolynomial.eval x P = 0 := by
  classical
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial K) (RatFunc K)
  obtain ⟨D, hmult⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Polynomial K)) (P.support.image P.coeff)
  have hD_ne : (D : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero D.2
  have hcoeff_lift : ∀ m : Fin n →₀ ℕ, ∃ q : Polynomial K,
      ι q = ι (D : Polynomial K) * P.coeff m := by
    intro m
    by_cases hm : m ∈ P.support
    · obtain ⟨q, hq⟩ := hmult (P.coeff m) (Finset.mem_image_of_mem _ hm)
      exact ⟨q, by simpa [ι, Algebra.smul_def, mul_comm] using hq⟩
    · refine ⟨0, ?_⟩
      simp [notMem_support_iff.mp hm]
  choose q hq using hcoeff_lift
  let Q : MvPolynomial (Fin n) (Polynomial K) :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (q m)
  have hQ_hom : MvPolynomial.IsHomogeneous Q d := by
    intro m hm
    have hm_supp : m ∈ P.support := by
      by_contra hnot
      have h0 : Q.coeff m = 0 := by
        simp only [Q, coeff_sum, coeff_monomial]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hnot (h ▸ hm')
        simp [hne]
      exact hm h0
    exact hP (mem_support_iff.mp hm_supp)
  have hQ_map : MvPolynomial.map ι Q = MvPolynomial.C (ι (D : Polynomial K)) * P := by
    ext m
    simp only [Q, map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
    by_cases hm : m ∈ P.support
    · rw [← hq m, Finset.sum_eq_single m]
      · simp
      · intro m' _ hmm'
        simp [hmm']
      · intro hnot
        exact absurd hm hnot
    · have hP0 : P.coeff m = 0 := notMem_support_iff.mp hm
      rw [hP0, mul_zero]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      simp [hne]
  obtain ⟨x, hx0, hx_eval⟩ := tsen_theorem_polynomial hd1 hdn Q hQ_hom
  refine ⟨fun i => ι (x i), ?_, ?_⟩
  · intro h
    apply hx0
    funext i
    exact hι_inj (by simpa using congrFun h i)
  · have hev : MvPolynomial.eval (fun i => ι (x i)) (MvPolynomial.map ι Q) =
        ι (MvPolynomial.eval x Q) := by
      rw [MvPolynomial.eval_map]
      simpa [RingHom.comp_id] using
        (MvPolynomial.hom_eval₂ Q (RingHom.id (Polynomial K)) ι x).symm
    rw [hQ_map, map_mul, eval_C, hx_eval, map_zero] at hev
    have hD_rat : ι (D : Polynomial K) ≠ 0 := by
      intro h0
      exact hD_ne (hι_inj (by simpa using h0))
    exact (mul_eq_zero.mp hev).resolve_left hD_rat

end TsenTheorem
