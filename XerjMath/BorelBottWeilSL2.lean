module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Borel-Bott-Weil Theorem for `SL₂` / `ℙ¹` via Cech Cohomology

This file computes the Cech cohomology of the line bundles `𝒪(k)` (`k : ℤ`)
on `ℙ¹` with respect to the standard two-chart affine cover `U₀ ∪ U₁`:

- `cechDiff k : (F[X] × F[X]) →ₗ[F] F[T;T⁻¹]` given by `(f, g) ↦ f(t) - t^k g(t⁻¹)`.
- `H0 k` and `H1 k`: kernel and cokernel of `cechDiff k`.
- `finrank_H0`: `Module.finrank F (H0 k) = (k + 1).toNat`.
- `finrank_H1`: `Module.finrank F (H1 k) = (-k - 1).toNat`.
- Singular vanishing at `k = -1`: `H0 (-1)` and `H1 (-1)` are subsingletons.
- `serreDuality`: `H1 (-k - 2) ≃ₗ[F] Module.Dual F (H0 k)` via the residue pairing.
- `sl_2` highest-weight irreducible representation on `H0 (k : ℕ)` for `CharZero F`.
-/

namespace BorelBottWeilSL2

open LaurentPolynomial Polynomial

section CechCohomology

variable {F : Type*} [Field F]

/-- The `F`-algebra automorphism `t ↦ t⁻¹` on `F[T;T⁻¹]`, sending `T n` to `T (-n)`. -/
noncomputable def invLaurent : F[T;T⁻¹] ≃ₐ[F] F[T;T⁻¹] :=
  AddMonoidAlgebra.domCongr F F (AddEquiv.neg ℤ)

@[simp]
theorem invLaurent_single (n : ℤ) (a : F) :
    invLaurent (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single (-n) a :=
  AddMonoidAlgebra.domCongr_single (AddEquiv.neg ℤ) n a

@[simp]
theorem invLaurent_T (n : ℤ) :
    invLaurent (T n : F[T;T⁻¹]) = T (-n) :=
  invLaurent_single n 1

theorem invLaurent_mul (p q : F[T;T⁻¹]) :
    invLaurent (p * q) = invLaurent p * invLaurent q :=
  map_mul invLaurent p q

theorem invLaurent_coeff (p : F[T;T⁻¹]) (n : ℤ) :
    (invLaurent p).coeff n = p.coeff (-n) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    change (invLaurent (p + q)).coeff n = (p + q).coeff (-n)
    rw [map_add]
    change (invLaurent p).coeff n + (invLaurent q).coeff n = p.coeff (-n) + q.coeff (-n)
    rw [hp, hq]
  | single m a =>
    rw [invLaurent_single]
    change (Finsupp.single (-m) a) n = (Finsupp.single m a) (-n)
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 <;> try rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff F m) f s

private theorem toLaurent_coeff (p : F[X]) (n : ℤ) :
    (Polynomial.toLaurent p).coeff n = if 0 ≤ n then p.coeff n.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (Polynomial.toLaurent p).coeff n + (Polynomial.toLaurent q).coeff n =
      if 0 ≤ n then (p + q).coeff n.toNat else 0
    rw [hp, hq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial]
    by_cases h0 : 0 ≤ n <;> by_cases hm : (m : ℤ) = n
    · have hm' : m = n.toNat := by omega
      simp [h0, hm']
    · have hm' : m ≠ n.toNat := by omega
      simp [h0, hm, hm']
    · exfalso; omega
    · simp [h0, hm]

private theorem T_mul_coeff (k : ℤ) (p : F[T;T⁻¹]) (n : ℤ) :
    (T k * p).coeff n = p.coeff (n - k) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [mul_add]
    change (T k * p).coeff n + (T k * q).coeff n = p.coeff (n - k) + q.coeff (n - k)
    rw [hp, hq]
  | single m a =>
    rw [T, AddMonoidAlgebra.single_mul_single, one_mul]
    change (Finsupp.single (k + m) a) n = (Finsupp.single m a) (n - k)
    simp only [Finsupp.single_apply]
    by_cases h : k + m = n
    · have h' : m = n - k := by omega
      simp [h']
    · have h' : m ≠ n - k := by omega
      simp [h, h']

/-- The Cech differential `d_k : F[X] × F[X] →ₗ[F] F[T;T⁻¹]` for `𝒪(k)` on `ℙ¹`:
`d_k(f, g) = f(t) - t^k g(t⁻¹)`. -/
noncomputable def cechDiff (k : ℤ) : (F[X] × F[X]) →ₗ[F] F[T;T⁻¹] where
  toFun fg := Polynomial.toLaurentAlg fg.1 - T k * invLaurent (Polynomial.toLaurentAlg fg.2)
  map_add' fg₁ fg₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    abel
  map_smul' c fg := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub, mul_smul_comm]

theorem cechDiff_coeff (k : ℤ) (fg : F[X] × F[X]) (n : ℤ) :
    (cechDiff k fg).coeff n =
      (if 0 ≤ n then fg.1.coeff n.toNat else 0) -
        (if n ≤ k then fg.2.coeff (k - n).toNat else 0) := by
  dsimp [cechDiff]
  change (Polynomial.toLaurentAlg fg.1).coeff n -
      (T k * invLaurent (Polynomial.toLaurentAlg fg.2)).coeff n = _
  rw [Polynomial.coe_toLaurentAlg, toLaurent_coeff, T_mul_coeff, invLaurent_coeff,
    toLaurent_coeff]
  congr 1
  rw [show -(n - k) = k - n by ring]
  split_ifs with h1 h2 <;> try rfl
  · exfalso; omega
  · exfalso; omega

/-- Global sections `H⁰(ℙ¹, 𝒪(k)) = ker(d_k)`. -/
abbrev H0 (F : Type*) [Field F] (k : ℤ) := ↥(LinearMap.ker (cechDiff (F := F) k))

/-- First Cech cohomology `H¹(ℙ¹, 𝒪(k)) = coker(d_k)`. -/
abbrev H1 (F : Type*) [Field F] (k : ℤ) := F[T;T⁻¹] ⧸ LinearMap.range (cechDiff (F := F) k)

/-- Explicit linear equivalence `H⁰(ℙ¹, 𝒪(k)) ≃ₗ[F] (Fin (k + 1).toNat → F)`. -/
noncomputable def H0Equiv (k : ℤ) : H0 F k ≃ₗ[F] (Fin (k + 1).toNat → F) where
  toFun s i := s.1.1.coeff i.1
  map_add' s₁ s₂ := by ext i; simp
  map_smul' c s := by ext i; simp
  invFun v :=
    ⟨(∑ i : Fin (k + 1).toNat, Polynomial.C (v i) * Polynomial.X ^ i.1,
      ∑ i : Fin (k + 1).toNat, Polynomial.C (v i) * Polynomial.X ^ (k.toNat - i.1)), by
      rw [LinearMap.mem_ker]
      ext n
      rw [cechDiff_coeff]
      change _ - _ = (0 : F)
      rw [sub_eq_zero]
      simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
      by_cases hn0 : 0 ≤ n
      · by_cases hnk : n ≤ k
        · have hkn : (k + 1).toNat = k.toNat + 1 := by omega
          have hn_lt : n.toNat < (k + 1).toNat := by omega
          have hkn_lt : (k - n).toNat < (k + 1).toNat := by omega
          simp only [hn0, hnk, ↓reduceIte]
          have hL : (∑ x : Fin (k + 1).toNat, if n.toNat = x.1 then v x else 0) =
              v ⟨n.toNat, hn_lt⟩ := by
            rw [Finset.sum_eq_single ⟨n.toNat, hn_lt⟩]
            · simp
            · intro b _ hb
              have hne : n.toNat ≠ b.1 := fun h => hb (Fin.ext h.symm)
              simp [hne]
            · simp
          have hR : (∑ x : Fin (k + 1).toNat, if (k - n).toNat = k.toNat - x.1 then v x else 0) =
              v ⟨n.toNat, hn_lt⟩ := by
            rw [Finset.sum_eq_single ⟨n.toNat, hn_lt⟩]
            · have hsub : (k - n).toNat = k.toNat - n.toNat := by omega
              simp [hsub]
            · intro b _ hb
              have hbn : b.1 ≠ n.toNat := fun h => hb (Fin.ext h)
              have := b.2
              have hne : (k - n).toNat ≠ k.toNat - b.1 := by omega
              simp [hne]
            · simp
          rw [hL, hR]
        · simp only [hn0, hnk, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : n.toNat ≠ x.1 := by omega
          simp [hne]
      · by_cases hnk : n ≤ k
        · simp only [hn0, hnk, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun x _ => ?_
          have := x.2
          have hne : (k - n).toNat ≠ k.toNat - x.1 := by omega
          simp [hne]
        · simp only [hn0, hnk, ↓reduceIte]⟩
  left_inv s := by
    obtain ⟨⟨f, g⟩, hs⟩ := s
    rw [LinearMap.mem_ker] at hs
    have hcoeff : ∀ n : ℤ,
        (if 0 ≤ n then f.coeff n.toNat else 0) =
          (if n ≤ k then g.coeff (k - n).toNat else 0) := by
      intro n
      have := congrArg (fun p : F[T;T⁻¹] => p.coeff n) hs
      rw [cechDiff_coeff] at this
      exact sub_eq_zero.mp this
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext m
      simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < (k + 1).toNat
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb
          have hne : m ≠ b.1 := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · simp
      · have hgt : ¬ (m : ℤ) ≤ k := by omega
        have hc := hcoeff m
        simp only [Int.natCast_nonneg m, hgt, ↓reduceIte, Int.toNat_natCast] at hc
        rw [hc]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : m ≠ x.1 := by omega
        simp [hne]
    · ext m
      simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < (k + 1).toNat
      · have hkn : k.toNat - (k.toNat - m) = m := by omega
        have hk_nn : 0 ≤ k := by omega
        have hidx : k.toNat - m < (k + 1).toNat := by omega
        rw [Finset.sum_eq_single ⟨k.toNat - m, hidx⟩]
        · simp only [hkn, ↓reduceIte]
          have hc := hcoeff (k.toNat - m : ℕ)
          have hle : ((k.toNat - m : ℕ) : ℤ) ≤ k := by omega
          simp only [Int.natCast_nonneg _, hle, ↓reduceIte, Int.toNat_natCast] at hc
          have hsub : (k - ((k.toNat - m : ℕ) : ℤ)).toNat = m := by omega
          rw [hsub] at hc
          exact hc
        · intro b _ hb
          have hbn : b.1 ≠ k.toNat - m := fun h => hb (Fin.ext h)
          have := b.2
          have hne : m ≠ k.toNat - b.1 := by omega
          simp [hne]
        · simp
      · have hlt : ¬ (0 : ℤ) ≤ k - m := by omega
        have hc := hcoeff (k - m)
        simp only [hlt, show k - (m : ℤ) ≤ k by omega, ↓reduceIte] at hc
        have hsub : (k - (k - m)).toNat = m := by omega
        rw [hsub] at hc
        rw [← hc]
        refine Finset.sum_eq_zero fun x _ => ?_
        have := x.2
        have hne : m ≠ k.toNat - x.1 := by omega
        simp [hne]
  right_inv v := by
    ext i
    simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      have hne : i.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · simp

theorem finrank_H0 (k : ℤ) :
    Module.finrank F (H0 F k) = (k + 1).toNat := by
  rw [(H0Equiv (F := F) k).finrank_eq]
  simp

/-- Projection from `F[T;T⁻¹]` onto the negative-gap window `k < n < 0`. -/
noncomputable def h1Proj (k : ℤ) : F[T;T⁻¹] →ₗ[F] (Fin (-k - 1).toNat → F) where
  toFun p i := p.coeff (k + 1 + i.1)
  map_add' p q := by ext i; rfl
  map_smul' c p := by ext i; rfl

theorem h1Proj_surjective (k : ℤ) : Function.Surjective (h1Proj (F := F) k) := by
  intro v
  refine ⟨∑ i : Fin (-k - 1).toNat, LaurentPolynomial.C (v i) * T (k + 1 + i.1), ?_⟩
  ext i
  simp only [h1Proj, LinearMap.coe_mk, AddHom.coe_mk]
  change (∑ j : Fin (-k - 1).toNat, LaurentPolynomial.C (v j) * T (k + 1 + j.1)).coeff
      (k + 1 + i.1) = v i
  have hsum_coeff : (∑ j : Fin (-k - 1).toNat, LaurentPolynomial.C (v j) * T (k + 1 + j.1)).coeff
      (k + 1 + i.1) = ∑ j : Fin (-k - 1).toNat,
        (LaurentPolynomial.C (v j) * T (k + 1 + j.1)).coeff (k + 1 + i.1) := by
    induction (Finset.univ : Finset (Fin (-k - 1).toNat)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (LaurentPolynomial.C (v a) * T (k + 1 + a.1)).coeff (k + 1 + i.1) +
        (∑ x ∈ s, LaurentPolynomial.C (v x) * T (k + 1 + x.1)).coeff (k + 1 + i.1) = _
      rw [ih]
  rw [hsum_coeff, Finset.sum_eq_single i]
  · rw [← single_eq_C_mul_T]
    change (Finsupp.single (k + 1 + (i : ℤ)) (v i)) (k + 1 + (i : ℤ)) = v i
    simp
  · intro j _ hj
    have hne : k + 1 + (j : ℤ) ≠ k + 1 + (i : ℤ) := fun h => hj (Fin.ext (by omega))
    rw [← single_eq_C_mul_T]
    change (Finsupp.single (k + 1 + (j : ℤ)) (v j)) (k + 1 + (i : ℤ)) = 0
    simp [hne]
  · simp

theorem ker_h1Proj_eq_range_cechDiff (k : ℤ) :
    LinearMap.ker (h1Proj (F := F) k) = LinearMap.range (cechDiff (F := F) k) := by
  apply le_antisymm
  · intro p hp
    rw [LinearMap.mem_ker] at hp
    have hgap : ∀ n : ℤ, k < n → n < 0 → p.coeff n = 0 := by
      intro n hkn hn0
      have hi : (n - (k + 1)).toNat < (-k - 1).toNat := by omega
      have := congrFun hp ⟨(n - (k + 1)).toNat, hi⟩
      dsimp [h1Proj] at this
      have heq : k + 1 + ((n - (k + 1)).toNat : ℤ) = n := by omega
      rw [heq] at this
      exact this
    let pSupp : Finset ℤ := p.coeff.support
    let f : F[X] := ∑ n ∈ pSupp.filter (0 ≤ ·),
      Polynomial.C (p.coeff n) * Polynomial.X ^ n.toNat
    let g : F[X] := - ∑ n ∈ pSupp.filter (fun n => n < 0 ∧ n ≤ k),
      Polynomial.C (p.coeff n) * Polynomial.X ^ (k - n).toNat
    refine ⟨(f, g), ?_⟩
    ext n
    rw [cechDiff_coeff]
    have hf_coeff : ∀ m : ℕ, f.coeff m =
        if (m : ℤ) ∈ pSupp.filter (0 ≤ ·) then p.coeff m else 0 := by
      intro m
      dsimp [f]
      simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hm
      · rw [Finset.sum_eq_single (m : ℤ)]
        · simp
        · intro b hb hne_b
          have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
          have hne : m ≠ b.toNat := by omega
          simp [hne]
        · intro h; exact (h hm).elim
      · refine Finset.sum_eq_zero fun b hb => ?_
        have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
        have hne : m ≠ b.toNat := fun h => hm (by rw [h, Int.toNat_of_nonneg hb0]; exact hb)
        simp [hne]
    have hg_coeff : ∀ m : ℕ, g.coeff m =
        - if k - (m : ℤ) ∈ pSupp.filter (fun n => n < 0 ∧ n ≤ k) then
            p.coeff (k - m)
          else 0 := by
      intro m
      dsimp [g]
      simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
      congr 1
      split_ifs with hm
      · rw [Finset.sum_eq_single (k - m)]
        · simp
        · intro b hb hne_b
          have hbk : b ≤ k := (Finset.mem_filter.mp hb).2.2
          have hne : m ≠ (k - b).toNat := by omega
          simp [hne]
        · intro h; exact (h hm).elim
      · refine Finset.sum_eq_zero fun b hb => ?_
        have hbk : b ≤ k := (Finset.mem_filter.mp hb).2.2
        have hne : m ≠ (k - b).toNat := by
          intro h
          have : k - (m : ℤ) = b := by omega
          exact hm (this ▸ hb)
        simp [hne]
    by_cases hn0 : 0 ≤ n
    · have h1 : f.coeff n.toNat = p.coeff n := by
        rw [hf_coeff, Int.toNat_of_nonneg hn0]
        split_ifs with hm
        · rfl
        · simp only [pSupp, Finset.mem_filter, hn0, and_true, Finsupp.mem_support_iff,
            not_not] at hm
          exact hm.symm
      have h2 : (if n ≤ k then g.coeff (k - n).toNat else 0) = 0 := by
        split_ifs with hnk
        · rw [hg_coeff]
          have hnot : ¬ k - ((k - n).toNat : ℤ) ∈ pSupp.filter (fun n => n < 0 ∧ n ≤ k) := by
            intro hm
            have := (Finset.mem_filter.mp hm).2.1
            omega
          simp only [hnot, ↓reduceIte, neg_zero]
        · rfl
      simp only [hn0, ↓reduceIte, h1, h2, sub_zero]
    · have hf0 : (if 0 ≤ n then f.coeff n.toNat else 0) = 0 := by simp [hn0]
      rw [hf0, zero_sub]
      by_cases hnk : n ≤ k
      · simp only [hnk, ↓reduceIte, hg_coeff]
        have hsub : k - ((k - n).toNat : ℤ) = n := by omega
        rw [hsub]
        split_ifs with hm
        · ring
        · simp only [pSupp, Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hm
          by_cases hsup : p.coeff n = 0
          · rw [hsup, neg_zero, neg_zero]
          · exfalso; exact hm hsup (by omega) hnk
      · simp only [hnk, ↓reduceIte, neg_zero]
        exact (hgap n (by omega) (by omega)).symm
  · rintro _ ⟨fg, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    dsimp [h1Proj]
    rw [cechDiff_coeff]
    have h1 : ¬ (0 : ℤ) ≤ k + 1 + i.1 := by omega
    have h2 : ¬ k + 1 + (i.1 : ℤ) ≤ k := by omega
    simp only [h1, h2, ↓reduceIte, sub_zero]

/-- Explicit linear equivalence `H¹(ℙ¹, 𝒪(k)) ≃ₗ[F] (Fin (-k - 1).toNat → F)`. -/
noncomputable def H1Equiv (k : ℤ) : H1 F k ≃ₗ[F] (Fin (-k - 1).toNat → F) :=
  (Submodule.quotEquivOfEq _ _ (ker_h1Proj_eq_range_cechDiff (F := F) k).symm).trans
    (LinearMap.quotKerEquivOfSurjective (h1Proj (F := F) k) (h1Proj_surjective (F := F) k))

theorem finrank_H1 (k : ℤ) :
    Module.finrank F (H1 F k) = (-k - 1).toNat := by
  rw [(H1Equiv (F := F) k).finrank_eq]
  simp

/-- **Singular vanishing at `k = -1`**: `H⁰(ℙ¹, 𝒪(-1)) = 0` and `H¹(ℙ¹, 𝒪(-1)) = 0`. -/
theorem H0_neg_one_subsingleton : Subsingleton (H0 F (-1)) := by
  let e := (H0Equiv (F := F) (-1)).toEquiv
  rw [show (-1 + 1 : ℤ).toNat = 0 from rfl] at e
  exact e.subsingleton

theorem H1_neg_one_subsingleton : Subsingleton (H1 F (-1)) := by
  let e := (H1Equiv (F := F) (-1)).toEquiv
  rw [show (- -1 - 1 : ℤ).toNat = 0 from rfl] at e
  exact e.subsingleton

theorem singular_vanishing_neg_one :
    Module.finrank F (H0 F (-1)) = 0 ∧ Module.finrank F (H1 F (-1)) = 0 :=
  ⟨finrank_H0 (-1), finrank_H1 (-1)⟩

end CechCohomology

section SerreDuality

variable {F : Type*} [Field F]

/-- Residue pairing `H¹(ℙ¹, 𝒪(-k - 2)) →ₗ[F] (H⁰(ℙ¹, 𝒪(k)))*`, given by
`(p, (f, g)) ↦ coeff (-1) (p * f(t))`. -/
noncomputable def serrePairingAux (k : ℤ) : F[T;T⁻¹] →ₗ[F] Module.Dual F (H0 F k) where
  toFun p :=
    { toFun := fun s => (p * Polynomial.toLaurentAlg s.1.1).coeff (-1)
      map_add' := fun s₁ s₂ => by simp [mul_add]
      map_smul' := fun c s => by simp }
  map_add' p q := by ext s; simp [add_mul]
  map_smul' c p := by ext s; simp

theorem range_cechDiff_le_ker_serrePairingAux (k : ℤ) :
    LinearMap.range (cechDiff (F := F) (-k - 2)) ≤ LinearMap.ker (serrePairingAux (F := F) k) := by
  rintro _ ⟨⟨f₀, g₀⟩, rfl⟩
  rw [LinearMap.mem_ker]
  ext ⟨⟨f, g⟩, hs⟩
  rw [LinearMap.mem_ker] at hs
  have hfg : Polynomial.toLaurentAlg f = T k * invLaurent (Polynomial.toLaurentAlg g) := by
    have h0 : Polynomial.toLaurentAlg f - T k * invLaurent (Polynomial.toLaurentAlg g) = 0 := hs
    exact sub_eq_zero.mp h0
  dsimp [serrePairingAux, cechDiff, LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit : (Polynomial.toLaurentAlg f₀ - T (-k - 2) * invLaurent (Polynomial.toLaurentAlg g₀)) *
      Polynomial.toLaurentAlg f =
      Polynomial.toLaurentAlg (f₀ * f) -
        T (-2 : ℤ) * (invLaurent (Polynomial.toLaurentAlg g₀) * invLaurent (Polynomial.toLaurentAlg g)) := by
    rw [sub_mul, ← map_mul, hfg]
    congr 1
    calc
      T (-k - 2) * invLaurent (Polynomial.toLaurentAlg g₀) *
          (T k * invLaurent (Polynomial.toLaurentAlg g)) =
        (T (-k - 2) * T k) * (invLaurent (Polynomial.toLaurentAlg g₀) *
          invLaurent (Polynomial.toLaurentAlg g)) := by ring
      _ = T (-2 : ℤ) * (invLaurent (Polynomial.toLaurentAlg g₀) *
          invLaurent (Polynomial.toLaurentAlg g)) := by
        rw [← T_add]; congr 2; ring
  change ((cechDiff (-k - 2) (f₀, g₀)) * Polynomial.toLaurentAlg f).coeff (-1) = 0
  have hcech : cechDiff (F := F) (-k - 2) (f₀, g₀) =
      Polynomial.toLaurentAlg f₀ - T (-k - 2) * invLaurent (Polynomial.toLaurentAlg g₀) := rfl
  rw [hcech, hsplit]
  change (Polynomial.toLaurentAlg (f₀ * f)).coeff (-1) -
      (T (-2 : ℤ) * (invLaurent (Polynomial.toLaurentAlg g₀) *
        invLaurent (Polynomial.toLaurentAlg g))).coeff (-1) = (0 : F)
  have hleft : (Polynomial.toLaurentAlg (f₀ * f)).coeff (-1) = 0 := by
    have := cechDiff_coeff (F := F) 0 (f₀ * f, 0) (-1)
    dsimp [cechDiff] at this
    simpa using this
  have hright : (T (-2 : ℤ) * (invLaurent (Polynomial.toLaurentAlg g₀) *
      invLaurent (Polynomial.toLaurentAlg g))).coeff (-1) = 0 := by
    have hT : (T (-2 : ℤ) * (invLaurent (Polynomial.toLaurentAlg g₀) *
        invLaurent (Polynomial.toLaurentAlg g))).coeff (-1) =
        (invLaurent (Polynomial.toLaurentAlg g₀) *
          invLaurent (Polynomial.toLaurentAlg g)).coeff 1 := by
      rw [T_mul_coeff]
      rfl
    rw [hT]
    have hmul_inv : invLaurent (Polynomial.toLaurentAlg g₀) * invLaurent (Polynomial.toLaurentAlg g) =
        invLaurent (Polynomial.toLaurentAlg (g₀ * g)) := by
      rw [map_mul, invLaurent_mul]
    rw [hmul_inv, invLaurent_coeff]
    have := cechDiff_coeff (F := F) 0 (g₀ * g, 0) (-1)
    dsimp [cechDiff] at this
    simpa using this
  rw [hleft, hright, sub_zero]

/-- The induced residue pairing `H¹(ℙ¹, 𝒪(-k - 2)) →ₗ[F] (H⁰(ℙ¹, 𝒪(k)))*`. -/
noncomputable def serrePairing (k : ℤ) : H1 F (-k - 2) →ₗ[F] Module.Dual F (H0 F k) :=
  Submodule.liftQ _ (serrePairingAux (F := F) k) (range_cechDiff_le_ker_serrePairingAux (F := F) k)

theorem serrePairing_injective (k : ℤ) : Function.Injective (serrePairing (F := F) k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero, ← ker_h1Proj_eq_range_cechDiff, LinearMap.mem_ker]
  ext i
  have hi : (i : ℤ) < (-(-k - 2) - 1 : ℤ) := by
    have := i.2
    omega
  have hk_nn : 0 ≤ k := by omega
  have hj : k.toNat - i.1 < (k + 1).toNat := by omega
  let s : H0 F k := (H0Equiv (F := F) k).symm (Pi.single ⟨k.toNat - i.1, hj⟩ 1)
  have hs0 : serrePairing (F := F) k (Submodule.Quotient.mk p) s = 0 := by
    rw [hq]; rfl
  change (p * Polynomial.toLaurentAlg s.1.1).coeff (-1) = 0 at hs0
  have hs_poly : s.1.1 = Polynomial.X ^ (k.toNat - i.1) := by
    dsimp [s, H0Equiv]
    rw [Finset.sum_eq_single ⟨k.toNat - i.1, hj⟩]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hs_poly, Polynomial.coe_toLaurentAlg, Polynomial.toLaurent_X_pow] at hs0
  have hT : (p * T (k.toNat - i.1 : ℕ)).coeff (-1) = p.coeff (-k - 2 + 1 + i.1) := by
    rw [mul_comm, T_mul_coeff]
    congr 1
    omega
  dsimp [h1Proj]
  rw [← hT]
  exact hs0

/-- **Serre duality on `ℙ¹`**: `H¹(ℙ¹, 𝒪(-k - 2)) ≃ₗ[F] (H⁰(ℙ¹, 𝒪(k)))*`. -/
noncomputable def serreDuality (k : ℤ) : H1 F (-k - 2) ≃ₗ[F] Module.Dual F (H0 F k) := by
  refine LinearEquiv.ofBijective (serrePairing (F := F) k) ?_
  have : FiniteDimensional F (H1 F (-k - 2)) :=
    Module.Finite.equiv (H1Equiv (F := F) (-k - 2)).symm
  have : FiniteDimensional F (H0 F k) :=
    Module.Finite.equiv (H0Equiv (F := F) k).symm
  have hfin : Module.finrank F (H1 F (-k - 2)) = Module.finrank F (Module.Dual F (H0 F k)) := by
    have h1 : Module.finrank F (H1 F (-k - 2)) = (k + 1).toNat := by
      rw [finrank_H1]
      congr 1
      omega
    have h2 : Module.finrank F (Module.Dual F (H0 F k)) = (k + 1).toNat := by
      have : FiniteDimensional F (H0 F k) :=
        Module.Finite.equiv (H0Equiv (F := F) k).symm
      rw [Subspace.dual_finrank_eq, finrank_H0]
    exact h1.trans h2.symm
  exact ⟨serrePairing_injective k,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp (serrePairing_injective k)⟩

end SerreDuality

section SL2Representation

variable {F : Type*} [Field F]

/-- Truncation projection from `F[X]` into `H⁰(ℙ¹, 𝒪(k))` for `k : ℕ`. -/
noncomputable def h0OfPoly (k : ℕ) : F[X] →ₗ[F] H0 F k where
  toFun f := (H0Equiv (F := F) k).symm (fun i => f.coeff i.1)
  map_add' f g := by
    rw [← map_add]
    congr 1
  map_smul' c f := by
    rw [← map_smul]
    congr 1

theorem h0OfPoly_fst (k : ℕ) {f : F[X]} (hf : f.natDegree ≤ k) :
    (h0OfPoly (F := F) k f).1.1 = f := by
  change (∑ i : Fin (k + 1 : ℤ).toNat, Polynomial.C (f.coeff i.1) * Polynomial.X ^ i.1) = f
  ext m
  simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < (k + 1 : ℤ).toNat
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      have hne : m ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · simp
  · have hgt : f.natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : m ≠ x.1 := by omega
    simp [hne]

private theorem natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → F[X])
    (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem natDegree_fst_le (k : ℕ) (s : H0 F k) : s.1.1.natDegree ≤ k := by
  have hs : s = (H0Equiv (F := F) k).symm (H0Equiv (F := F) k s) :=
    ((H0Equiv (F := F) k).symm_apply_apply s).symm
  have hfst : s.1.1 = ∑ i : Fin (k + 1 : ℤ).toNat, Polynomial.C (s.1.1.coeff i.1) * Polynomial.X ^ i.1 := by
    conv_lhs => rw [hs]
    rfl
  rw [hfst]
  refine natDegree_sum_le_of_forall _ _ k fun i _ => ?_
  calc
    (Polynomial.C (s.1.1.coeff i.1) * Polynomial.X ^ i.1).natDegree ≤
        (Polynomial.C (s.1.1.coeff i.1)).natDegree + (Polynomial.X ^ i.1).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + i.1 := by
      gcongr
      · exact (Polynomial.natDegree_C _).le
      · exact Polynomial.natDegree_X_pow_le i.1
    _ ≤ k := by have := i.2; omega

theorem h0OfPoly_fst_self (k : ℕ) (s : H0 F k) :
    h0OfPoly (F := F) k s.1.1 = s := by
  apply (H0Equiv (F := F) k).injective
  ext i
  exact congrArg (fun p : F[X] => p.coeff i.1) (h0OfPoly_fst k (natDegree_fst_le k s))

private theorem eq_of_fst_eq (k : ℕ) {s₁ s₂ : H0 F k} (h : s₁.1.1 = s₂.1.1) : s₁ = s₂ := by
  calc
    s₁ = h0OfPoly (F := F) k s₁.1.1 := (h0OfPoly_fst_self k s₁).symm
    _ = h0OfPoly (F := F) k s₂.1.1 := by rw [h]
    _ = s₂ := h0OfPoly_fst_self k s₂

/-- Raising operator `e = d/dt` on `H⁰(ℙ¹, 𝒪(k))`. -/
noncomputable def sl2E (k : ℕ) : H0 F k →ₗ[F] H0 F k where
  toFun s := h0OfPoly k (Polynomial.derivative s.1.1)
  map_add' s₁ s₂ := by simp [map_add]
  map_smul' c s := by simp [map_smul]

/-- Lowering operator `f = -t² d/dt + k t` on `H⁰(ℙ¹, 𝒪(k))`. -/
noncomputable def sl2F (k : ℕ) : H0 F k →ₗ[F] H0 F k where
  toFun s := h0OfPoly k (-(Polynomial.X ^ 2 * Polynomial.derivative s.1.1) +
    (k : F) • (Polynomial.X * s.1.1))
  map_add' s₁ s₂ := by
    rw [Submodule.coe_add, Prod.fst_add, Polynomial.derivative_add, mul_add, mul_add, smul_add,
      ← map_add]
    congr 1
    ring
  map_smul' c s := by
    rw [SetLike.val_smul, Prod.smul_fst, Polynomial.derivative_smul, RingHom.id_apply,
      ← (h0OfPoly k).map_smul c]
    congr 1
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq]
    ring

/-- Cartan operator `h = -2 t d/dt + k` on `H⁰(ℙ¹, 𝒪(k))`. -/
noncomputable def sl2H (k : ℕ) : H0 F k →ₗ[F] H0 F k where
  toFun s := h0OfPoly k (-(2 : F) • (Polynomial.X * Polynomial.derivative s.1.1) +
    (k : F) • s.1.1)
  map_add' s₁ s₂ := by
    rw [Submodule.coe_add, Prod.fst_add, Polynomial.derivative_add, mul_add, smul_add, smul_add,
      ← map_add]
    congr 1
    ring
  map_smul' c s := by
    rw [SetLike.val_smul, Prod.smul_fst, Polynomial.derivative_smul, RingHom.id_apply,
      ← (h0OfPoly k).map_smul c]
    congr 1
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq]
    ring

private theorem sl2E_fst (k : ℕ) (s : H0 F k) :
    (sl2E (F := F) k s).1.1 = Polynomial.derivative s.1.1 := by
  dsimp [sl2E]
  refine h0OfPoly_fst k ?_
  exact le_trans (Polynomial.natDegree_derivative_le (p := s.1.1))
    (le_trans (Nat.sub_le _ _) (natDegree_fst_le k s))

private theorem sl2H_fst (k : ℕ) (s : H0 F k) :
    (sl2H (F := F) k s).1.1 =
      -(2 : F) • (Polynomial.X * Polynomial.derivative s.1.1) + (k : F) • s.1.1 := by
  dsimp [sl2H]
  refine h0OfPoly_fst k ?_
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_smul_le (-(2 : F)) _) ?_
    by_cases h0 : Polynomial.derivative s.1.1 = 0
    · simp [h0]
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have hdeg := natDegree_fst_le k s
      have hlt : (Polynomial.derivative s.1.1).natDegree < s.1.1.natDegree :=
        Polynomial.natDegree_derivative_lt (by
          intro h
          have hc := Polynomial.eq_C_of_natDegree_eq_zero h
          rw [hc, Polynomial.derivative_C] at h0
          exact h0 rfl)
      have hX : (Polynomial.X : F[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
  · exact le_trans (Polynomial.natDegree_smul_le (k : F) _) (natDegree_fst_le k s)

private theorem sl2F_fst (k : ℕ) (s : H0 F k) :
    (sl2F (F := F) k s).1.1 =
      -(Polynomial.X ^ 2 * Polynomial.derivative s.1.1) + (k : F) • (Polynomial.X * s.1.1) := by
  dsimp [sl2F]
  refine h0OfPoly_fst k ?_
  have hs : s.1.1 = ∑ i : Fin (k + 1 : ℤ).toNat, Polynomial.C (s.1.1.coeff i.1) * Polynomial.X ^ i.1 := by
    have h1 := ((H0Equiv (F := F) k).symm_apply_apply s).symm
    conv_lhs => rw [h1]
    dsimp [H0Equiv]
  rw [hs]
  simp only [map_sum, Polynomial.derivative_C_mul_X_pow,
    Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine natDegree_sum_le_of_forall _ _ k fun i _ => ?_
  have hi : i.1 ≤ k := by have := i.2; omega
  by_cases hik : i.1 = k
  · have hzero : -(Polynomial.X ^ 2 * (Polynomial.C (s.1.1.coeff i.1 * (i.1 : F)) *
        Polynomial.X ^ (i.1 - 1))) +
        (k : F) • (Polynomial.X * (Polynomial.C (s.1.1.coeff i.1) * Polynomial.X ^ i.1)) = 0 := by
      rw [hik]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_sub_one, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, map_natCast]
        have hpow : (Polynomial.X : F[X]) ^ 2 * Polynomial.X ^ k' =
            Polynomial.X * Polynomial.X ^ (k' + 1) := by ring
        rw [show Polynomial.X ^ 2 * (Polynomial.C (s.1.1.coeff (k' + 1)) *
            ((k' + 1 : ℕ) : F[X]) * Polynomial.X ^ k') =
            ((k' + 1 : ℕ) : F[X]) * (Polynomial.C (s.1.1.coeff (k' + 1)) *
              (Polynomial.X ^ 2 * Polynomial.X ^ k')) by ring,
          hpow]
        ring
    rw [hzero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have hilt : i.1 + 1 ≤ k := by omega
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      cases hi0 : i.1 with
      | zero => simp
      | succ j =>
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (Polynomial.X ^ 2 : F[X]).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
        have h2 : (Polynomial.C (s.1.1.coeff (j + 1) * ((j + 1 : ℕ) : F)) *
            Polynomial.X ^ (j + 1 - 1)).natDegree ≤ j := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add, Nat.succ_sub_one]
          exact Polynomial.natDegree_X_pow_le j
        omega
    · refine le_trans (Polynomial.natDegree_smul_le (k : F) _) ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (Polynomial.X : F[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      have h2 : (Polynomial.C (s.1.1.coeff i.1) * Polynomial.X ^ i.1).natDegree ≤ i.1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_X_pow_le i.1
      omega

theorem sl2_bracket_HE (k : ℕ) :
    sl2H (F := F) k ∘ₗ sl2E k - sl2E k ∘ₗ sl2H k = (2 : F) • sl2E k := by
  refine LinearMap.ext fun s => eq_of_fst_eq k ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Submodule.coe_sub, SetLike.val_smul, Prod.fst_sub, Prod.smul_fst,
    sl2H_fst, sl2E_fst, Polynomial.derivative_add,
    Polynomial.derivative_smul, Polynomial.derivative_mul, Polynomial.derivative_X]
  have h2 : algebraMap F F[X] (2 : F) = (2 : F[X]) := map_ofNat (algebraMap F F[X]) 2
  simp only [Algebra.smul_def, map_neg, h2]
  ring

theorem sl2_bracket_HF (k : ℕ) :
    sl2H (F := F) k ∘ₗ sl2F k - sl2F k ∘ₗ sl2H k = (-2 : F) • sl2F k := by
  refine LinearMap.ext fun s => eq_of_fst_eq k ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Submodule.coe_sub, SetLike.val_smul, Prod.fst_sub, Prod.smul_fst,
    sl2H_fst, sl2F_fst, Polynomial.derivative_add, Polynomial.derivative_neg,
    Polynomial.derivative_smul, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_X_pow]
  simp only [Algebra.smul_def, map_neg, map_ofNat, map_natCast]
  push_cast
  ring

theorem sl2_bracket_EF (k : ℕ) :
    sl2E (F := F) k ∘ₗ sl2F k - sl2F k ∘ₗ sl2E k = sl2H k := by
  refine LinearMap.ext fun s => eq_of_fst_eq k ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply,
    Submodule.coe_sub, Prod.fst_sub,
    sl2E_fst, sl2F_fst, sl2H_fst, Polynomial.derivative_add, Polynomial.derivative_neg,
    Polynomial.derivative_smul, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_X_pow]
  simp only [Algebra.smul_def, map_neg, map_ofNat, map_natCast]
  push_cast
  ring

/-- Highest-weight vector `1 ∈ H⁰(ℙ¹, 𝒪(k))`. -/
noncomputable def hwVec (k : ℕ) : H0 F k := h0OfPoly k 1

theorem hwVec_ne_zero (k : ℕ) : hwVec (F := F) k ≠ 0 := by
  intro h
  have h1 := congrArg (fun s : H0 F k => s.1.1) h
  rw [hwVec, h0OfPoly_fst k (by simp)] at h1
  exact one_ne_zero h1

theorem sl2E_hwVec (k : ℕ) : sl2E (F := F) k (hwVec k) = 0 := by
  refine eq_of_fst_eq k ?_
  rw [sl2E_fst, hwVec, h0OfPoly_fst k (by simp)]
  simp

theorem sl2H_hwVec (k : ℕ) : sl2H (F := F) k (hwVec k) = (k : F) • hwVec k := by
  refine eq_of_fst_eq k ?_
  rw [sl2H_fst, hwVec, SetLike.val_smul, Prod.smul_fst, h0OfPoly_fst k (by simp)]
  simp

/-- **Irreducibility of `H⁰(ℙ¹, 𝒪(k))` as an `sl₂`-representation** in characteristic `0`. -/
theorem sl2_irreducible [CharZero F] (k : ℕ) (W : Submodule F (H0 F k))
    (hE : ∀ s ∈ W, sl2E (F := F) k s ∈ W)
    (hF : ∀ s ∈ W, sl2F (F := F) k s ∈ W)
    (hne : W ≠ ⊥) : W = ⊤ := by
  have hhw : hwVec (F := F) k ∈ W := by
    have hdeg_step : ∀ d : ℕ, ∀ s ∈ W, s ≠ 0 → s.1.1.natDegree ≤ d → hwVec (F := F) k ∈ W := by
      intro d
      induction d with
      | zero =>
        intro s hsW hs0 hdeg
        have hfst0 : s.1.1 ≠ 0 := fun h => hs0 (eq_of_fst_eq k h)
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
        have hc0 : s.1.1.coeff 0 ≠ 0 := by
          intro h
          rw [h, map_zero] at hC
          exact hfst0 hC
        have hs_eq : s = s.1.1.coeff 0 • hwVec k := by
          refine eq_of_fst_eq k ?_
          rw [SetLike.val_smul, Prod.smul_fst, hwVec, h0OfPoly_fst k (by simp),
            Algebra.smul_def, mul_one, Polynomial.algebraMap_eq, ← hC]
        rw [hs_eq] at hsW
        simpa [hc0] using W.smul_mem (s.1.1.coeff 0)⁻¹ hsW
      | succ d ih =>
        intro s hsW hs0 hdeg
        by_cases hle : s.1.1.natDegree ≤ d
        · exact ih s hsW hs0 hle
        · have hpos : 0 < s.1.1.natDegree := by omega
          have hderiv0 : Polynomial.derivative s.1.1 ≠ 0 := by
            intro h
            have hc := Polynomial.eq_C_of_derivative_eq_zero h
            have := congrArg Polynomial.natDegree hc
            rw [Polynomial.natDegree_C] at this
            omega
          have hsE0 : sl2E (F := F) k s ≠ 0 := by
            intro h
            have h1 := congrArg (fun t : H0 F k => t.1.1) h
            rw [sl2E_fst] at h1
            exact hderiv0 h1
          have hdegE : (sl2E (F := F) k s).1.1.natDegree ≤ d := by
            rw [sl2E_fst]
            have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hpos)
            omega
          exact ih (sl2E k s) (hE s hsW) hsE0 hdegE
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨s, hsW, hs0⟩ := hne
    exact hdeg_step k s hsW hs0 (natDegree_fst_le k s)
  have hmono : ∀ m : ℕ, m ≤ k → h0OfPoly (F := F) k (Polynomial.X ^ m) ∈ W := by
    intro m hm
    induction m with
    | zero => simpa [hwVec] using hhw
    | succ m ih =>
      have hm_le : m ≤ k := by omega
      have hFm := hF (h0OfPoly k (Polynomial.X ^ m)) (ih hm_le)
      have h_eq : sl2F (F := F) k (h0OfPoly k (Polynomial.X ^ m)) =
          ((k - m : ℕ) : F) • h0OfPoly (F := F) k (Polynomial.X ^ (m + 1)) := by
        refine eq_of_fst_eq k ?_
        rw [sl2F_fst, h0OfPoly_fst k (le_trans (Polynomial.natDegree_X_pow_le m) hm_le),
          SetLike.val_smul, Prod.smul_fst,
          h0OfPoly_fst k (le_trans (Polynomial.natDegree_X_pow_le (m + 1)) hm),
          Polynomial.derivative_X_pow]
        simp only [Algebra.smul_def, map_natCast]
        rw [Nat.cast_sub hm_le]
        cases m with
        | zero => simp
        | succ m' =>
          have hpow : (Polynomial.X : F[X]) ^ 2 * Polynomial.X ^ m' = Polynomial.X ^ (m' + 2) := by
            ring
          rw [Nat.succ_sub_one, show Polynomial.X ^ 2 * (((m' + 1 : ℕ) : F[X]) * Polynomial.X ^ m') =
              ((m' + 1 : ℕ) : F[X]) * (Polynomial.X ^ 2 * Polynomial.X ^ m') by ring, hpow]
          ring
      rw [h_eq] at hFm
      have hkm0 : ((k - m : ℕ) : F) ≠ 0 := by
        exact_mod_cast (by omega : k - m ≠ 0)
      simpa [hkm0] using W.smul_mem (((k - m : ℕ) : F))⁻¹ hFm
  rw [eq_top_iff]
  intro t _
  have ht_eq : t = ∑ i : Fin (k + 1 : ℤ).toNat, t.1.1.coeff i.1 • h0OfPoly (F := F) k (Polynomial.X ^ i.1) := by
    refine eq_of_fst_eq k ?_
    have h1 := ((H0Equiv (F := F) k).symm_apply_apply t).symm
    conv_lhs => rw [h1]; dsimp [H0Equiv]
    simp only [Submodule.coe_sum, SetLike.val_smul, Prod.fst_sum, Prod.smul_fst]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h0OfPoly_fst k (le_trans (Polynomial.natDegree_X_pow_le i.1) (by have := i.2; omega)),
      Algebra.smul_def, Polynomial.algebraMap_eq]
  rw [ht_eq]
  exact W.sum_mem fun i _ => W.smul_mem _ (hmono i.1 (by have := i.2; omega))

end SL2Representation

end BorelBottWeilSL2
