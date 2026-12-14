module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Topology.Connected.Basic

/-!
# Zariski's Connectedness Theorem (Integral Stein Factorization and Idempotent Rigidity)

This file formalizes the algebraic core of Zariski's connectedness theorem for a ring
homomorphism `f : R →+* S` (or an `R`-algebra `S`):

* `ZariskiConnectedness.isIntegral_of_isIdempotentElem`: Every idempotent element `e : S` is
  integral over `R` (annihilated by the monic polynomial `X^2 - X`), hence lies in
  `integralClosure R S`.
* `ZariskiConnectedness.idempotentEquiv_integralClosure`: Bijection between idempotents of `S`
  and idempotents of the integral Stein factorization `integralClosure R S`.
* `ZariskiConnectedness.clopensEquiv_integralClosure`: Order isomorphism
  `Clopens (PrimeSpectrum S) ≃o Clopens (PrimeSpectrum (integralClosure R S))`.
* `ZariskiConnectedness.connectedSpace_primeSpectrum_iff_idempotent`: For any commutative ring `A`,
  `ConnectedSpace (PrimeSpectrum A) ↔ Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1`.
* `ZariskiConnectedness.zariski_connectedness_stein`: `PrimeSpectrum S` is connected if and only
  if `PrimeSpectrum (integralClosure R S)` is connected.
* `ZariskiConnectedness.zariski_idempotent_rigidity` and
  `ZariskiConnectedness.zariski_connectedness_of_integrallyClosed`: When `R` is integrally closed in
  `S` and `algebraMap R S` is injective, every idempotent of `S` lifts uniquely to `R`, and
  `ConnectedSpace (PrimeSpectrum S) ↔ ConnectedSpace (PrimeSpectrum R)`.
-/

@[expose] public section

namespace ZariskiConnectedness

section IdempotentsAndIntegralClosure

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Every idempotent element `e : S` is integral over `R`, as a root of `X^2 - X`. -/
theorem isIntegral_of_isIdempotentElem (e : S) (he : IsIdempotentElem e) : IsIntegral R e := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton S := Module.subsingleton R S
    rw [Subsingleton.elim e 0]
    exact isIntegral_zero
  · refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow 2).sub_of_left (by simp)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, sq, he.eq]

/-- Every idempotent element of `S` lies in `integralClosure R S`. -/
theorem isIdempotentElem_mem_integralClosure (e : S) (he : IsIdempotentElem e) :
    e ∈ integralClosure R S :=
  isIntegral_of_isIdempotentElem e he

/-- The bijection between idempotents of `S` and idempotents of `integralClosure R S`. -/
def idempotentEquivIntegralClosure :
    {e : S // IsIdempotentElem e} ≃ {e : integralClosure R S // IsIdempotentElem e} where
  toFun e := ⟨⟨e.1, isIdempotentElem_mem_integralClosure e.1 e.2⟩,
    Subtype.ext (by simpa [IsIdempotentElem] using e.2.eq)⟩
  invFun e := ⟨e.1.1, by simpa [IsIdempotentElem] using congrArg Subtype.val e.2.eq⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Equivalence of clopen sets `Clopens (PrimeSpectrum S) ≃ Clopens (PrimeSpectrum (integralClosure R S))`. -/
noncomputable def clopensEquivIntegralClosure :
    TopologicalSpace.Clopens (PrimeSpectrum S) ≃
      TopologicalSpace.Clopens (PrimeSpectrum (integralClosure R S)) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens (R := S)).toEquiv.symm.trans
    (idempotentEquivIntegralClosure.trans
      (PrimeSpectrum.isIdempotentElemEquivClopens (R := integralClosure R S)).toEquiv)

end IdempotentsAndIntegralClosure

section Connectedness

/-- A commutative ring `A` has connected prime spectrum if and only if `A` is nontrivial and
has only the trivial idempotents `0` and `1`. -/
theorem connectedSpace_primeSpectrum_iff_idempotent (A : Type*) [CommRing A] :
    ConnectedSpace (PrimeSpectrum A) ↔
      Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [connectedSpace_iff_clopen]
  constructor
  · rintro ⟨⟨p⟩, h_clopen⟩
    have h_nt : Nontrivial A := ⟨⟨0, 1, fun h =>
      p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal
        (by rw [← h]; exact p.asIdeal.zero_mem) isUnit_one)⟩⟩
    refine ⟨h_nt, fun e he => ?_⟩
    have hs : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
    rcases h_clopen _ hs with h_empty | h_univ
    · left
      refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero ?_
      rw [PrimeSpectrum.basicOpen_zero]
      exact SetLike.ext' h_empty
    · right
      refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one ?_
      rw [PrimeSpectrum.basicOpen_one]
      exact SetLike.ext' h_univ
  · rintro ⟨h_nt, h_idem⟩
    have : Nontrivial A := h_nt
    refine ⟨inferInstance, fun s hs => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h_idem e he with rfl | rfl
    · left; simp
    · right; simp

/-- **Zariski's connectedness theorem (integral Stein factorization)**: For any `R`-algebra `S`,
`PrimeSpectrum S` is connected if and only if `PrimeSpectrum (integralClosure R S)` is
connected. -/
theorem zariski_connectedness_stein (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    ConnectedSpace (PrimeSpectrum S) ↔ ConnectedSpace (PrimeSpectrum (integralClosure R S)) := by
  rw [connectedSpace_primeSpectrum_iff_idempotent, connectedSpace_primeSpectrum_iff_idempotent]
  constructor
  · rintro ⟨h_nt, h_idem⟩
    have h_nt' : Nontrivial (integralClosure R S) := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      exact zero_ne_one (congrArg Subtype.val h)
    refine ⟨h_nt', fun e he => ?_⟩
    have he' : IsIdempotentElem (e.1 : S) := by
      simpa [IsIdempotentElem] using congrArg Subtype.val he.eq
    rcases h_idem e.1 he' with h0 | h1
    · left; exact Subtype.ext h0
    · right; exact Subtype.ext h1
  · rintro ⟨h_nt, h_idem⟩
    have h_nt' : Nontrivial S := by
      obtain ⟨a, b, hab⟩ := h_nt
      exact ⟨⟨a.1, b.1, fun h => hab (Subtype.ext h)⟩⟩
    refine ⟨h_nt', fun e he => ?_⟩
    let e' : integralClosure R S := ⟨e, isIdempotentElem_mem_integralClosure e he⟩
    have he' : IsIdempotentElem e' := Subtype.ext (by simpa [IsIdempotentElem] using he.eq)
    rcases h_idem e' he' with h0 | h1
    · left; exact congrArg Subtype.val h0
    · right; exact congrArg Subtype.val h1

/-- **Idempotent rigidity**: If `R` is integrally closed in `S` (meaning
`integralClosure R S = ⊥`) and `algebraMap R S` is injective, then every idempotent `e : S`
lifts uniquely to an idempotent `e₀ : R`. -/
theorem zariski_idempotent_rigidity {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h_ic : integralClosure R S = ⊥) (h_inj : Function.Injective (algebraMap R S))
    (e : S) (he : IsIdempotentElem e) :
    ∃! e₀ : R, IsIdempotentElem e₀ ∧ algebraMap R S e₀ = e := by
  have he_mem : e ∈ integralClosure R S := isIdempotentElem_mem_integralClosure e he
  rw [h_ic, Algebra.mem_bot] at he_mem
  obtain ⟨e₀, he₀⟩ := he_mem
  refine ⟨e₀, ⟨?_, he₀⟩, fun e₁ ⟨_, he₁⟩ => h_inj (he₁.trans he₀.symm)⟩
  apply h_inj
  rw [map_mul, he₀, he.eq]

/-- **Zariski's connectedness theorem (integrally closed case)**: If `R` is integrally closed in
`S` (`integralClosure R S = ⊥`) and `algebraMap R S` is injective, then `PrimeSpectrum S` is
connected if and only if `PrimeSpectrum R` is connected. -/
theorem zariski_connectedness_of_integrallyClosed (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (h_ic : integralClosure R S = ⊥)
    (h_inj : Function.Injective (algebraMap R S)) :
    ConnectedSpace (PrimeSpectrum S) ↔ ConnectedSpace (PrimeSpectrum R) := by
  rw [connectedSpace_primeSpectrum_iff_idempotent, connectedSpace_primeSpectrum_iff_idempotent]
  constructor
  · rintro ⟨h_nt, h_idem⟩
    have h_nt' : Nontrivial R := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      apply zero_ne_one (α := S)
      simpa using congrArg (algebraMap R S) h
    refine ⟨h_nt', fun e he => ?_⟩
    have he' : IsIdempotentElem (algebraMap R S e) := by
      simpa [IsIdempotentElem, map_mul] using congrArg (algebraMap R S) he.eq
    rcases h_idem (algebraMap R S e) he' with h0 | h1
    · left; exact h_inj (by simpa using h0)
    · right; exact h_inj (by simpa using h1)
  · rintro ⟨h_nt, h_idem⟩
    have h_nt' : Nontrivial S := by
      obtain ⟨a, b, hab⟩ := h_nt
      exact ⟨⟨algebraMap R S a, algebraMap R S b, fun h => hab (h_inj h)⟩⟩
    refine ⟨h_nt', fun e he => ?_⟩
    obtain ⟨e₀, ⟨he₀_idem, he₀_eq⟩, _⟩ := zariski_idempotent_rigidity h_ic h_inj e he
    rcases h_idem e₀ he₀_idem with h0 | h1
    · left; rw [← he₀_eq, h0, map_zero]
    · right; rw [← he₀_eq, h1, map_one]

/-- Homomorphism form of Zariski's connectedness theorem via the integral Stein factorization
`integralClosure (RingHom.range f) S`. -/
theorem zariski_connectedness_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    letI : Algebra R S := f.toAlgebra
    ConnectedSpace (PrimeSpectrum S) ↔ ConnectedSpace (PrimeSpectrum (integralClosure R S)) := by
  let : Algebra R S := f.toAlgebra
  exact zariski_connectedness_stein R S

end Connectedness

end ZariskiConnectedness
