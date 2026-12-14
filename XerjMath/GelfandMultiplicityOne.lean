module

public import Mathlib

/-!
# Gelfand Pairs and the Multiplicity-One Theorem

We formalize the characterization of finite Gelfand pairs `(G, H)` and the multiplicity-one
theorem, together with Gelfand's anti-involution criterion.

## Main declarations
- `GelfandMultiplicityOne.HeckeAlgebra`: The convolution Hecke algebra of `H`-bi-invariant
  functions on a finite group `G`.
- `GelfandMultiplicityOne.permRep`: The permutation representation of `G` on `ℂ[G/H]`.
- `GelfandMultiplicityOne.hInvariants`: The subspace `V^H` of `H`-invariant vectors in a
  `G`-representation `V`.
- `GelfandMultiplicityOne.permRep_multiplicityFree_iff_invariants_le_one`:
  Frobenius reciprocity equivalence `dim Hom_G(V, ℂ[G/H]) ≤ 1 ↔ dim(V^H) ≤ 1` for every
  irreducible representation `V` of `G`.
- `GelfandMultiplicityOne.hecke_comm_iff_invariants_le_one`:
  The Hecke algebra is commutative iff `dim(V^H) ≤ 1` for every irreducible `G`-representation `V`.
- `GelfandMultiplicityOne.hecke_comm_iff_multiplicityFree`:
  The Hecke algebra is commutative iff `ℂ[G/H]` is multiplicity-free.
- `GelfandMultiplicityOne.hecke_comm_of_anti_involution`:
  Gelfand's criterion: any bijective anti-homomorphism preserving `H`-double cosets implies
  commutativity of the Hecke algebra.
-/

public section

namespace GelfandMultiplicityOne

universe u

open scoped ComplexInnerProductSpace InnerProductSpace

section HeckeAlgebraDef

variable (G : Type*) [Group G] [Fintype G] (H : Subgroup G)

/-- The Hecke algebra of `H`-bi-invariant complex-valued functions on a finite group `G`,
equipped with convolution multiplication and identity `|H|⁻¹ • 1_H`. -/
@[ext]
structure HeckeAlgebra where
  toFun : G → ℂ
  bi_invariant : ∀ (h₁ h₂ : H) (g : G), toFun (h₁.1 * g * h₂.1) = toFun g

namespace HeckeAlgebra

variable {G H}

instance : Zero (HeckeAlgebra G H) :=
  ⟨⟨0, fun _ _ _ => rfl⟩⟩

instance : Add (HeckeAlgebra G H) :=
  ⟨fun f₁ f₂ => ⟨f₁.toFun + f₂.toFun, fun h₁ h₂ g => by
    simp [f₁.bi_invariant h₁ h₂ g, f₂.bi_invariant h₁ h₂ g]⟩⟩

instance : Neg (HeckeAlgebra G H) :=
  ⟨fun f => ⟨-f.toFun, fun h₁ h₂ g => by simp [f.bi_invariant h₁ h₂ g]⟩⟩

instance : Sub (HeckeAlgebra G H) :=
  ⟨fun f₁ f₂ => ⟨f₁.toFun - f₂.toFun, fun h₁ h₂ g => by
    simp [f₁.bi_invariant h₁ h₂ g, f₂.bi_invariant h₁ h₂ g]⟩⟩

instance : SMul ℕ (HeckeAlgebra G H) :=
  ⟨fun n f => ⟨n • f.toFun, fun h₁ h₂ g => by simp [f.bi_invariant h₁ h₂ g]⟩⟩

instance : SMul ℤ (HeckeAlgebra G H) :=
  ⟨fun n f => ⟨n • f.toFun, fun h₁ h₂ g => by simp [f.bi_invariant h₁ h₂ g]⟩⟩

instance : SMul ℂ (HeckeAlgebra G H) :=
  ⟨fun c f => ⟨c • f.toFun, fun h₁ h₂ g => by simp [f.bi_invariant h₁ h₂ g]⟩⟩

instance : AddCommGroup (HeckeAlgebra G H) :=
  Function.Injective.addCommGroup HeckeAlgebra.toFun
    (fun a b h => by cases a; cases b; simp only at h; subst h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (HeckeAlgebra G H) :=
  Function.Injective.module ℂ
    { toFun := HeckeAlgebra.toFun
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun a b h => by cases a; cases b; cases h; rfl)
    (fun _ _ => rfl)

@[expose] noncomputable def oneFun (G : Type*) [Group G] (H : Subgroup G) : HeckeAlgebra G H :=
  { toFun := fun g => by
      classical
      exact if g ∈ H then (Nat.card H : ℂ)⁻¹ else 0
    bi_invariant := fun h₁ h₂ g => by
      classical
      have hiff : (h₁.1 * g * h₂.1 ∈ H) ↔ (g ∈ H) := by
        constructor
        · intro hm
          have h1 : h₁.1⁻¹ * (h₁.1 * g * h₂.1) * h₂.1⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem (H.inv_mem h₁.2) hm) (H.inv_mem h₂.2)
          simpa [mul_assoc] using h1
        · intro hm
          exact H.mul_mem (H.mul_mem h₁.2 hm) h₂.2
      simp [hiff] }

noncomputable instance : One (HeckeAlgebra G H) := ⟨oneFun G H⟩

@[expose] def mulFun (f₁ f₂ : HeckeAlgebra G H) : HeckeAlgebra G H :=
  { toFun := fun g => ∑ x : G, f₁.toFun x * f₂.toFun (x⁻¹ * g)
    bi_invariant := fun h₁ h₂ g => by
      refine (Fintype.sum_equiv (Equiv.mulLeft h₁.1) _ _ fun x => ?_).symm
      have h1 : f₁.toFun (h₁.1 * x) = f₁.toFun x := by
        simpa using f₁.bi_invariant h₁ 1 x
      have h2 : f₂.toFun ((h₁.1 * x)⁻¹ * (h₁.1 * g * h₂.1)) = f₂.toFun (x⁻¹ * g) := by
        have heq : (h₁.1 * x)⁻¹ * (h₁.1 * g * h₂.1) = (1 : H).1 * (x⁻¹ * g) * h₂.1 := by
          simp only [OneMemClass.coe_one, one_mul]
          group
        rw [heq]
        exact f₂.bi_invariant 1 h₂ (x⁻¹ * g)
      simp only [Equiv.coe_mulLeft]
      rw [h1, h2] }

instance : Mul (HeckeAlgebra G H) := ⟨mulFun⟩

omit [Fintype G] in
@[simp]
lemma zero_apply (g : G) : (0 : HeckeAlgebra G H).toFun g = 0 := rfl

omit [Fintype G] in
@[simp]
lemma add_apply (f₁ f₂ : HeckeAlgebra G H) (g : G) :
    (f₁ + f₂).toFun g = f₁.toFun g + f₂.toFun g := rfl

omit [Fintype G] in
@[simp]
lemma smul_apply (c : ℂ) (f : HeckeAlgebra G H) (g : G) :
    (c • f).toFun g = c * f.toFun g := rfl

@[simp]
lemma mul_apply (f₁ f₂ : HeckeAlgebra G H) (g : G) :
    (f₁ * f₂).toFun g = ∑ x : G, f₁.toFun x * f₂.toFun (x⁻¹ * g) := rfl

omit [Fintype G] in
lemma one_apply (g : G) [Decidable (g ∈ H)] :
    (1 : HeckeAlgebra G H).toFun g = if g ∈ H then (Nat.card H : ℂ)⁻¹ else 0 := by
  classical
  change (oneFun G H).toFun g = _
  dsimp [oneFun]
  congr 1

lemma mul_assoc_aux (f₁ f₂ f₃ : HeckeAlgebra G H) :
    mulFun (mulFun f₁ f₂) f₃ = mulFun f₁ (mulFun f₂ f₃) := by
  ext g
  change (f₁ * f₂ * f₃).toFun g = (f₁ * (f₂ * f₃)).toFun g
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y => ?_
  simp [mul_assoc]

lemma one_mul_aux (f : HeckeAlgebra G H) : mulFun (oneFun G H) f = f := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  ext g
  change ((1 : HeckeAlgebra G H) * f).toFun g = f.toFun g
  rw [mul_apply]
  have hterm : ∀ x : G, (1 : HeckeAlgebra G H).toFun x * f.toFun (x⁻¹ * g) =
      if x ∈ H then (Fintype.card H : ℂ)⁻¹ * f.toFun g else 0 := by
    intro x
    rw [one_apply]
    by_cases hx : x ∈ H
    · simp only [hx, ↓reduceIte, Nat.card_eq_fintype_card]
      congr 1
      have hinv := f.bi_invariant ⟨x⁻¹, H.inv_mem hx⟩ 1 g
      simpa using hinv
    · simp [hx]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (· ∈ H)).card = Fintype.card H := by
    rw [← Finset.card_univ (α := H)]
    exact Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]

lemma mul_one_aux (f : HeckeAlgebra G H) : mulFun f (oneFun G H) = f := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  ext g
  change (f * (1 : HeckeAlgebra G H)).toFun g = f.toFun g
  rw [mul_apply]
  have hsum1 : ∑ x : G, f.toFun x * (1 : HeckeAlgebra G H).toFun (x⁻¹ * g) =
      ∑ y : G, f.toFun (g * y) * (1 : HeckeAlgebra G H).toFun ((g * y)⁻¹ * g) :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y => by simp [Equiv.coe_mulLeft]).symm
  have hsum : ∑ x : G, f.toFun x * (1 : HeckeAlgebra G H).toFun (x⁻¹ * g) =
      ∑ h : H, f.toFun (g * h.1⁻¹) * (Fintype.card H : ℂ)⁻¹ := by
    rw [hsum1]
    have hterm : ∀ y : G, f.toFun (g * y) * (1 : HeckeAlgebra G H).toFun ((g * y)⁻¹ * g) =
        if y ∈ H then f.toFun (g * y) * (Fintype.card H : ℂ)⁻¹ else 0 := by
      intro y
      rw [one_apply]
      have hinv : (g * y)⁻¹ * g ∈ H ↔ y ∈ H := by
        have heq : (g * y)⁻¹ * g = y⁻¹ := by group
        rw [heq, H.inv_mem_iff]
      simp only [hinv, Nat.card_eq_fintype_card]
      split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter]
    have heq_sub : ∑ y ∈ Finset.univ.filter (· ∈ H), f.toFun (g * y) * (Fintype.card H : ℂ)⁻¹ =
        ∑ h : H, f.toFun (g * h.1) * (Fintype.card H : ℂ)⁻¹ := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ H))]
      refine Fintype.sum_equiv
        { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl } _ _ fun _ => rfl
    rw [heq_sub]
    exact (Fintype.sum_equiv (Equiv.inv H) _ _ fun _ => rfl).symm
  rw [hsum]
  have hconst : ∀ h : H, f.toFun (g * h.1⁻¹) * (Fintype.card H : ℂ)⁻¹ =
      f.toFun g * (Fintype.card H : ℂ)⁻¹ := fun h => by
    have := f.bi_invariant 1 ⟨h.1⁻¹, H.inv_mem h.2⟩ g
    simpa using congrArg (· * (Fintype.card H : ℂ)⁻¹) this
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (Fintype.card H : ℂ), mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), mul_one]

noncomputable instance : Ring (HeckeAlgebra G H) :=
  { (inferInstance : AddCommGroup (HeckeAlgebra G H)) with
    mul := mulFun
    one := oneFun G H
    mul_assoc := mul_assoc_aux
    one_mul := one_mul_aux
    mul_one := mul_one_aux
    left_distrib := fun f₁ f₂ f₃ => by
      ext g
      simp only [mul_apply, add_apply]
      simp_rw [mul_add, Finset.sum_add_distrib]
    right_distrib := fun f₁ f₂ f₃ => by
      ext g
      simp only [mul_apply, add_apply]
      simp_rw [add_mul, Finset.sum_add_distrib]
    zero_mul := fun f => by
      ext g
      simp [mul_apply, zero_apply]
    mul_zero := fun f => by
      ext g
      simp [mul_apply, zero_apply] }

noncomputable instance : Algebra ℂ (HeckeAlgebra G H) :=
  Algebra.ofModule
    (fun c f₁ f₂ => by
      ext g
      simp only [mul_apply, smul_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum])
    (fun c f₁ f₂ => by
      ext g
      simp only [mul_apply, smul_apply]
      simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum])

end HeckeAlgebra

end HeckeAlgebraDef

section PermRepAndInvariants

/-- The permutation representation of `G` on `ℂ[G/H]` (`(G ⧸ H) → ℂ`). -/
def permRep (G : Type*) [Group G] (H : Subgroup G) : Representation ℂ G ((G ⧸ H) → ℂ) where
  toFun g :=
    { toFun := fun φ q => φ (g⁻¹ • q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ q; simp
  map_mul' g₁ g₂ := by ext φ q; simp [mul_smul]

/-- The subspace `V^H` of `H`-invariant vectors in a `G`-representation `V`. -/
def hInvariants {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) : Submodule ℂ V where
  carrier := {v : V | ∀ h : H, ρ h.1 v = v}
  add_mem' := fun hx hy h => by simp [hx h, hy h]
  zero_mem' := fun _ => by simp
  smul_mem' := fun c x hx h => by simp [hx h]

@[simp]
lemma mem_hInvariants_iff {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (v : V) :
    v ∈ hInvariants ρ H ↔ ∀ h : H, ρ h.1 v = v :=
  Iff.rfl

/-- Frobenius reciprocity: `Hom_G(V, ℂ[G/H])` is linearly isomorphic to `(V^*)^H`. -/
def permRep_intertwining_equiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) :
    ρ.IntertwiningMap (permRep G H) ≃ₗ[ℂ] hInvariants ρ.dual H where
  toFun T :=
    { val :=
        { toFun := fun v => T v (QuotientGroup.mk (s := H) (1 : G))
          map_add' := fun u v => by simp
          map_smul' := fun c v => by simp }
      property := by
        rw [mem_hInvariants_iff]
        intro h
        ext v
        change T (ρ h.1⁻¹ v) (QuotientGroup.mk (s := H) (1 : G)) =
          T v (QuotientGroup.mk (s := H) (1 : G))
        have hT := congrArg (fun φ : (G ⧸ H) → ℂ => φ (QuotientGroup.mk (s := H) (1 : G)))
          (LinearMap.congr_fun (T.isIntertwining' h.1⁻¹) v)
        change T (ρ h.1⁻¹ v) (QuotientGroup.mk (s := H) (1 : G)) =
          T v ((h.1⁻¹)⁻¹ • QuotientGroup.mk (s := H) (1 : G)) at hT
        have h1 : (h.1⁻¹)⁻¹ • QuotientGroup.mk (s := H) (1 : G) =
            QuotientGroup.mk (s := H) (1 : G) := by
          rw [inv_inv]
          change QuotientGroup.mk (s := H) (h.1 * 1) = QuotientGroup.mk (s := H) (1 : G)
          rw [mul_one, QuotientGroup.eq]
          simp [H.inv_mem h.2]
        rw [h1] at hT
        exact hT }
  map_add' T₁ T₂ := by ext v; rfl
  map_smul' c T := by ext v; rfl
  invFun ℓ :=
    { toFun := fun v q => Quotient.liftOn' q (fun g => ℓ.1 (ρ g⁻¹ v)) (fun g₁ g₂ hrel => by
        let h : H := ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
        have hg₂ : g₂ = g₁ * h.1 := by
          show g₂ = g₁ * (g₁⁻¹ * g₂); group
        have hinv : g₂⁻¹ = h.1⁻¹ * g₁⁻¹ := by rw [hg₂, mul_inv_rev]
        rw [hinv, map_mul]
        exact (LinearMap.congr_fun (ℓ.2 h) (ρ g₁⁻¹ v)).symm)
      map_add' := fun u v => by
        ext q
        induction q using QuotientGroup.induction_on with
        | H g => simp
      map_smul' := fun c v => by
        ext q
        induction q using QuotientGroup.induction_on with
        | H g => simp
      isIntertwining' := fun g => LinearMap.ext fun v => by
        ext q
        induction q using QuotientGroup.induction_on with
        | H x =>
          dsimp [permRep]
          rw [mul_inv_rev, inv_inv, map_mul]
          rfl }
  left_inv T := by
    ext v q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change T (ρ g⁻¹ v) (QuotientGroup.mk (s := H) (1 : G)) = T v (QuotientGroup.mk (s := H) g)
      have hT := congrArg (fun φ : (G ⧸ H) → ℂ => φ (QuotientGroup.mk (s := H) (1 : G)))
        (LinearMap.congr_fun (T.isIntertwining' g⁻¹) v)
      change T (ρ g⁻¹ v) (QuotientGroup.mk (s := H) (1 : G)) =
        T v ((g⁻¹)⁻¹ • QuotientGroup.mk (s := H) (1 : G)) at hT
      have h1 : (g⁻¹)⁻¹ • QuotientGroup.mk (s := H) (1 : G) = QuotientGroup.mk (s := H) g := by
        rw [inv_inv]
        change QuotientGroup.mk (s := H) (g * 1) = QuotientGroup.mk (s := H) g
        rw [mul_one]
      rw [h1] at hT
      exact hT
  right_inv ℓ := by
    ext v
    change ℓ.1 (ρ (1 : G)⁻¹ v) = ℓ.1 v
    simp

/-- For any finite-dimensional `G`-representation `V` and finite `H`, `dim (V^*)^H = dim V^H`. -/
lemma finrank_hInvariants_dual {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) [Finite H] :
    Module.finrank ℂ (hInvariants ρ.dual H) = Module.finrank ℂ (hInvariants ρ H) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let P : V →ₗ[ℂ] V := (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ h.1
  have hP_range : LinearMap.range P = hInvariants ρ H := by
    ext v
    simp only [LinearMap.mem_range, mem_hInvariants_iff]
    constructor
    · rintro ⟨w, rfl⟩ h
      dsimp [P]
      rw [map_smul, LinearMap.sum_apply]
      congr 1
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => ?_
      change (ρ h.1) ((ρ k.1) w) = (ρ (h.1 * k.1)) w
      rw [map_mul]
      rfl
    · intro hv
      refine ⟨v, ?_⟩
      dsimp [P]
      simp only [LinearMap.sum_apply]
      have hterm : ∀ h : H, ρ h.1 v = v := hv
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) v,
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
  let P_dual : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ.dual h.1
  have hP_dual_eq : P_dual = P.dualMap := by
    ext ℓ v
    dsimp [P_dual, P, LinearMap.dualMap]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, map_smul, map_sum]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.inv H) _ _ fun h => rfl
  have hP_dual_range : LinearMap.range P_dual = hInvariants ρ.dual H := by
    ext ℓ
    simp only [LinearMap.mem_range, mem_hInvariants_iff]
    constructor
    · rintro ⟨η, rfl⟩ h
      dsimp [P_dual]
      rw [map_smul]
      congr 1
      rw [LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => ?_
      change (ρ.dual h.1) ((ρ.dual k.1) η) = (ρ.dual (h.1 * k.1)) η
      rw [map_mul]
      rfl
    · intro hℓ
      refine ⟨ℓ, ?_⟩
      change ((Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ.dual h.1) ℓ = ℓ
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      have hterm : ∀ h : H, (ρ.dual h.1) ℓ = ℓ := hℓ
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) ℓ,
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
  rw [← hP_dual_range, hP_dual_eq, ← hP_range]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range P

/-- Every irreducible representation of a finite group over `ℂ` is finite-dimensional. -/
lemma finiteDimensional_of_isIrreducible {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible) :
    FiniteDimensional ℂ V := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hbot : (⊥ : Subrepresentation ρ) = ⊤ :=
      Subrepresentation.ext (Submodule.ext fun x => by simp [Subsingleton.elim x 0])
    exact bot_ne_top hbot
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ (Set.range fun g : G => ρ g v)
      apply_mem_toSubmodule := fun g w hw => by
        refine Submodule.span_induction (fun x hx => ?_) (by simp)
          (fun x y _ _ hx hy => by simpa [map_add] using Submodule.add_mem _ hx hy)
          (fun c x _ hx => by simpa [map_smul] using Submodule.smul_mem _ c hx) hw
        obtain ⟨k, rfl⟩ := hx
        exact Submodule.subset_span ⟨g * k, by simp [map_mul]⟩ }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
    rw [hbot] at hvW
    exact hv hvW
  have hW_top : W = ⊤ := (hirr.eq_bot_or_eq_top W).resolve_left hW_ne_bot
  have hspan_top : Submodule.span ℂ (Set.range fun g : G => ρ g v) = ⊤ :=
    congrArg Subrepresentation.toSubmodule hW_top
  exact Module.finite_def.mpr (hspan_top ▸ Submodule.fg_span (Set.finite_range _))

/-- **Frobenius reciprocity multiplicity-one equivalence**:
`ℂ[G/H]` is multiplicity-free (`dim Hom_G(V, ℂ[G/H]) ≤ 1` for every irreducible `V`)
iff `dim(V^H) ≤ 1` for every irreducible `G`-representation `V`. -/
theorem permRep_multiplicityFree_iff_invariants_le_one (G : Type u) [Group G] [Finite G]
    (H : Subgroup G) :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      ρ.IsIrreducible → Module.finrank ℂ (ρ.IntertwiningMap (permRep G H)) ≤ 1) ↔
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      ρ.IsIrreducible → Module.finrank ℂ (hInvariants ρ H) ≤ 1) := by
  constructor
  · intro h V _ _ ρ hirr
    have _ : FiniteDimensional ℂ V := finiteDimensional_of_isIrreducible ρ hirr
    rw [← finrank_hInvariants_dual ρ H, ← (permRep_intertwining_equiv ρ H).finrank_eq]
    exact h V ρ hirr
  · intro h V _ _ ρ hirr
    have _ : FiniteDimensional ℂ V := finiteDimensional_of_isIrreducible ρ hirr
    rw [(permRep_intertwining_equiv ρ H).finrank_eq, finrank_hInvariants_dual ρ H]
    exact h V ρ hirr

end PermRepAndInvariants

section MultiplicityOne

private noncomputable def heckeAction {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G)
    (f : HeckeAlgebra G H) : V →ₗ[ℂ] V :=
  ∑ g : G, f.toFun g • ρ g

private lemma heckeAction_apply {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G)
    (f : HeckeAlgebra G H) (v : V) :
    heckeAction ρ H f v = ∑ g : G, f.toFun g • ρ g v := by
  dsimp [heckeAction]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

private lemma heckeAction_mul {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G)
    (f₁ f₂ : HeckeAlgebra G H) :
    heckeAction ρ H (f₁ * f₂) = (heckeAction ρ H f₁).comp (heckeAction ρ H f₂) := by
  ext v
  simp only [heckeAction_apply, HeckeAlgebra.mul_apply, LinearMap.comp_apply, map_sum, map_smul,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Fintype.sum_equiv (Equiv.mulLeft x)
    (fun y => (f₂.toFun y * f₁.toFun x) • ρ x (ρ y v))
    (fun z => (f₁.toFun x * f₂.toFun (x⁻¹ * z)) • ρ z v)
    fun y => by
      dsimp [Equiv.coe_mulLeft]
      rw [inv_mul_cancel_left, map_mul, mul_comm]
      rfl).symm

private lemma heckeAction_mem_hInvariants {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G)
    (f : HeckeAlgebra G H) (v : V) :
    heckeAction ρ H f v ∈ hInvariants ρ H := by
  rw [mem_hInvariants_iff]
  intro h
  rw [heckeAction_apply, map_sum]
  simp_rw [map_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft h.1) _ _ fun g => ?_
  have hf := f.bi_invariant h 1 g
  simp only [OneMemClass.coe_one, mul_one] at hf
  dsimp [Equiv.coe_mulLeft]
  rw [hf, map_mul]
  rfl

private lemma heckeAction_one_of_mem {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G)
    {v : V} (hv : v ∈ hInvariants ρ H) :
    heckeAction ρ H 1 v = v := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [heckeAction_apply]
  have hterm : ∀ g : G, (1 : HeckeAlgebra G H).toFun g • ρ g v =
      if g ∈ H then (Fintype.card H : ℂ)⁻¹ • v else 0 := by
    intro g
    rw [HeckeAlgebra.one_apply]
    by_cases hg : g ∈ H
    · simp [hg, (mem_hInvariants_iff ρ H v).mp hv ⟨g, hg⟩]
    · simp [hg]
  simp_rw [hterm, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter (· ∈ H)).card = Fintype.card H := by
    rw [← Finset.card_univ (α := H)]
    exact Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) _, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]

private lemma heckeAction_comp_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G)
    (f : HeckeAlgebra G H) (v : V) :
    heckeAction ρ H f (heckeAction ρ H 1 v) = heckeAction ρ H f v := by
  rw [← LinearMap.comp_apply, ← heckeAction_mul]
  have h1 : f * 1 = f := mul_one f
  rw [h1]

/-- **Multiplicity-one theorem (Hecke algebra ↔ `H`-invariants)**:
for a finite group `G` and subgroup `H ≤ G`, `HeckeAlgebra G H` is commutative iff
`dim(V^H) ≤ 1` for every irreducible `G`-representation `V`. -/
theorem hecke_comm_iff_invariants_le_one (G : Type u) [Group G] [Fintype G]
    (H : Subgroup G) :
    (∀ f₁ f₂ : HeckeAlgebra G H, f₁ * f₂ = f₂ * f₁) ↔
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      ρ.IsIrreducible → Module.finrank ℂ (hInvariants ρ H) ≤ 1) := by
  constructor
  · intro hcomm V _ _ ρ hirr
    have _ : FiniteDimensional ℂ V := finiteDimensional_of_isIrreducible ρ hirr
    by_contra hgt
    have hge2 : 2 ≤ Module.finrank ℂ (hInvariants ρ H) := by omega
    have hpos : 0 < Module.finrank ℂ (hInvariants ρ H) := by omega
    have hnt : Nontrivial (hInvariants ρ H) :=
      Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨w, hw⟩, hw_ne⟩ := exists_ne (0 : hInvariants ρ H)
    have hw_ne0 : w ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
    -- Every `heckeAction ρ H f` restricts to an endomorphism of `hInvariants ρ H`
    let act : HeckeAlgebra G H → (hInvariants ρ H →ₗ[ℂ] hInvariants ρ H) := fun f =>
      { toFun := fun x => ⟨heckeAction ρ H f x.1, heckeAction_mem_hInvariants ρ H f x.1⟩
        map_add' := fun x y => Subtype.ext (map_add _ _ _)
        map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
    have hact_mul : ∀ f₁ f₂ : HeckeAlgebra G H, act (f₁ * f₂) = (act f₁).comp (act f₂) := by
      intro f₁ f₂; ext x; exact congrArg (· x.1) (heckeAction_mul ρ H f₁ f₂)
    -- Show `ℂ • ⟨w, hw⟩` is invariant under `act f` for every `f`
    have hsub_inv : ∀ f : HeckeAlgebra G H, ∃ c : ℂ, act f ⟨w, hw⟩ = c • ⟨w, hw⟩ := by
      intro f
      have h_nt : Nontrivial (hInvariants ρ H) := hnt
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (act f)
      obtain ⟨v_eig, hv_eig⟩ := hc.exists_hasEigenvector
      let u := v_eig.1
      have hu := v_eig.2
      have hv1 : v_eig ∈ Module.End.eigenspace (act f) c := hv_eig.1
      have huK : act f ⟨u, hu⟩ = c • ⟨u, hu⟩ := Module.End.mem_eigenspace_iff.mp hv1
      have hu_ne : (⟨u, hu⟩ : hInvariants ρ H) ≠ 0 := hv_eig.2
      have hu_ne0 : u ≠ 0 := fun h0 => hu_ne (Subtype.ext h0)
      -- Since `V` is irreducible, `w ∈ span {ρ g u | g ∈ G}`
      let W : Subrepresentation ρ :=
        { toSubmodule := Submodule.span ℂ (Set.range fun g : G => ρ g u)
          apply_mem_toSubmodule := fun g z hz => by
            refine Submodule.span_induction (fun x hx => ?_) (by simp)
              (fun x y _ _ hx hy => by simpa [map_add] using Submodule.add_mem _ hx hy)
              (fun a x _ hx => by simpa [map_smul] using Submodule.smul_mem _ a hx) hz
            obtain ⟨k, rfl⟩ := hx
            exact Submodule.subset_span ⟨g * k, by simp [map_mul]⟩ }
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have huW : u ∈ W := Submodule.subset_span ⟨1, by simp⟩
        rw [hbot] at huW
        exact hu_ne0 huW
      have hW_top : W = ⊤ := (hirr.eq_bot_or_eq_top W).resolve_left hW_ne_bot
      have hwW : w ∈ W.toSubmodule := hW_top ▸ Submodule.mem_top
      -- Write `w = ∑ g, a g • ρ g u`, then `w = heckeAction ρ H 1 w = act (∑ g, a g • (1 * δ_g * 1)) u`
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hwW
      classical
      let _ : Fintype H := Fintype.ofFinite H
      let f_w : HeckeAlgebra G H :=
        { toFun := fun x => ∑ g : G, a g *
            (∑ h₁ : H, ∑ h₂ : H, if x = h₁.1 * g * h₂.1 then (Fintype.card H : ℂ)⁻¹ ^ 2 else 0)
          bi_invariant := fun h₁ h₂ x => by
            refine Finset.sum_congr rfl fun g _ => ?_
            congr 1
            refine (Fintype.sum_equiv (Equiv.mulLeft h₁) _ _ fun k₁ => ?_).symm
            refine Fintype.sum_equiv (Equiv.mulRight h₂) _ _ fun k₂ => ?_
            have hiff : h₁.1 * x * h₂.1 = (h₁.1 * k₁.1) * g * (k₂.1 * h₂.1) ↔ x = k₁.1 * g * k₂.1 := by
              constructor
              · intro h
                have := congrArg (fun z => h₁.1⁻¹ * z * h₂.1⁻¹) h
                simpa [mul_assoc] using this
              · intro h; rw [h]; group
            refine if_congr ?_ rfl rfl
            simp only [Equiv.coe_mulLeft, Equiv.coe_mulRight, Subgroup.coe_mul]
            exact hiff.symm }
      have hf_w_u : act f_w ⟨u, hu⟩ = ⟨w, hw⟩ := by
        apply Subtype.ext
        change heckeAction ρ H f_w u = w
        rw [heckeAction_apply]
        have hsum_eq : ∑ x : G, f_w.toFun x • ρ x u =
            ∑ g : G, a g • heckeAction ρ H 1 (ρ g u) := by
          simp_rw [f_w, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [heckeAction_apply, Finset.smul_sum]
          have hinner : ∑ x : G, (a g * ∑ h₁ : H, ∑ h₂ : H,
                if x = h₁.1 * g * h₂.1 then (Fintype.card H : ℂ)⁻¹ ^ 2 else 0) • ρ x u =
              ∑ h₁ : H, ∑ h₂ : H, (a g * (Fintype.card H : ℂ)⁻¹ ^ 2) • ρ (h₁.1 * g * h₂.1) u := by
            simp_rw [Finset.mul_sum, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₂ _ => ?_
            simp
          rw [hinner]
          have h1g : ∑ x : G, a g • (1 : HeckeAlgebra G H).toFun x • ρ x (ρ g u) =
              ∑ h₁ : H, (a g * (Fintype.card H : ℂ)⁻¹) • ρ (h₁.1 * g) u := by
            have hterm : ∀ x : G, a g • (1 : HeckeAlgebra G H).toFun x • ρ x (ρ g u) =
                if x ∈ H then (a g * (Fintype.card H : ℂ)⁻¹) • ρ (x * g) u else 0 := by
              intro x
              rw [HeckeAlgebra.one_apply]
              by_cases hx : x ∈ H
              · simp only [hx, ↓reduceIte, Nat.card_eq_fintype_card, smul_smul]
                rw [map_mul]
                rfl
              · simp [hx]
            simp_rw [hterm, ← Finset.sum_filter]
            rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ H))]
            refine Fintype.sum_equiv
              { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl } _ _ fun _ => rfl
          rw [h1g]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          have h2 : ∀ h₂ : H, ρ (h₁.1 * g * h₂.1) u = ρ (h₁.1 * g) u := fun h₂ => by
            rw [map_mul]
            exact congrArg (ρ (h₁.1 * g)) ((mem_hInvariants_iff ρ H u).mp hu h₂)
          simp_rw [h2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) _,
            smul_smul]
          congr 1
          have hne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          field_simp [hne]
        have hsum' : ∑ g : G, a g • heckeAction ρ H 1 (ρ g u) =
            heckeAction ρ H 1 (∑ g : G, a g • ρ g u) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_smul]
        rw [hsum_eq, hsum', ha, heckeAction_one_of_mem ρ H hw]
      have hcomm_f : act f ⟨w, hw⟩ = c • ⟨w, hw⟩ := by
        rw [← hf_w_u, ← LinearMap.comp_apply, ← hact_mul, hcomm f f_w, hact_mul,
          LinearMap.comp_apply, huK, map_smul, hf_w_u]
      exact ⟨c, hcomm_f⟩
    -- Since every `act f` preserves `ℂ • ⟨w, hw⟩`, pick `v₂ ∈ hInvariants ρ H` linearly independent of `w`
    -- Wait: `w` generates `hInvariants ρ H` under `act`! Let's show `hInvariants ρ H ≤ ℂ • ⟨w, hw⟩`!
    have hle1 : Module.finrank ℂ (hInvariants ρ H) ≤ 1 := by
      rw [finrank_le_one_iff]
      refine ⟨⟨w, hw⟩, fun ⟨v, hv⟩ => ?_⟩
      let W : Subrepresentation ρ :=
        { toSubmodule := Submodule.span ℂ (Set.range fun g : G => ρ g w)
          apply_mem_toSubmodule := fun g z hz => by
            refine Submodule.span_induction (fun x hx => ?_) (by simp)
              (fun x y _ _ hx hy => by simpa [map_add] using Submodule.add_mem _ hx hy)
              (fun a x _ hx => by simpa [map_smul] using Submodule.smul_mem _ a hx) hz
            obtain ⟨k, rfl⟩ := hx
            exact Submodule.subset_span ⟨g * k, by simp [map_mul]⟩ }
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have hwW : w ∈ W := Submodule.subset_span ⟨1, by simp⟩
        rw [hbot] at hwW
        exact hw_ne0 hwW
      have hW_top : W = ⊤ := (hirr.eq_bot_or_eq_top W).resolve_left hW_ne_bot
      have hvW : v ∈ W.toSubmodule := hW_top ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hvW
      classical
      let _ : Fintype H := Fintype.ofFinite H
      let f_v : HeckeAlgebra G H :=
        { toFun := fun x => ∑ g : G, a g *
            (∑ h₁ : H, ∑ h₂ : H, if x = h₁.1 * g * h₂.1 then (Fintype.card H : ℂ)⁻¹ ^ 2 else 0)
          bi_invariant := fun h₁ h₂ x => by
            refine Finset.sum_congr rfl fun g _ => ?_
            congr 1
            refine (Fintype.sum_equiv (Equiv.mulLeft h₁) _ _ fun k₁ => ?_).symm
            refine Fintype.sum_equiv (Equiv.mulRight h₂) _ _ fun k₂ => ?_
            have hiff : h₁.1 * x * h₂.1 = (h₁.1 * k₁.1) * g * (k₂.1 * h₂.1) ↔ x = k₁.1 * g * k₂.1 := by
              constructor
              · intro h
                have := congrArg (fun z => h₁.1⁻¹ * z * h₂.1⁻¹) h
                simpa [mul_assoc] using this
              · intro h; rw [h]; group
            refine if_congr ?_ rfl rfl
            simp only [Equiv.coe_mulLeft, Equiv.coe_mulRight, Subgroup.coe_mul]
            exact hiff.symm }
      have hf_v_w : act f_v ⟨w, hw⟩ = ⟨v, hv⟩ := by
        apply Subtype.ext
        change heckeAction ρ H f_v w = v
        rw [heckeAction_apply]
        have hsum_eq : ∑ x : G, f_v.toFun x • ρ x w =
            ∑ g : G, a g • heckeAction ρ H 1 (ρ g w) := by
          simp_rw [f_v, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [heckeAction_apply, Finset.smul_sum]
          have hinner : ∑ x : G, (a g * ∑ h₁ : H, ∑ h₂ : H,
                if x = h₁.1 * g * h₂.1 then (Fintype.card H : ℂ)⁻¹ ^ 2 else 0) • ρ x w =
              ∑ h₁ : H, ∑ h₂ : H, (a g * (Fintype.card H : ℂ)⁻¹ ^ 2) • ρ (h₁.1 * g * h₂.1) w := by
            simp_rw [Finset.mul_sum, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₂ _ => ?_
            simp
          rw [hinner]
          have h1g : ∑ x : G, a g • (1 : HeckeAlgebra G H).toFun x • ρ x (ρ g w) =
              ∑ h₁ : H, (a g * (Fintype.card H : ℂ)⁻¹) • ρ (h₁.1 * g) w := by
            have hterm : ∀ x : G, a g • (1 : HeckeAlgebra G H).toFun x • ρ x (ρ g w) =
                if x ∈ H then (a g * (Fintype.card H : ℂ)⁻¹) • ρ (x * g) w else 0 := by
              intro x
              rw [HeckeAlgebra.one_apply]
              by_cases hx : x ∈ H
              · simp only [hx, ↓reduceIte, Nat.card_eq_fintype_card, smul_smul]
                rw [map_mul]
                rfl
              · simp [hx]
            simp_rw [hterm, ← Finset.sum_filter]
            rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ H))]
            refine Fintype.sum_equiv
              { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl } _ _ fun _ => rfl
          rw [h1g]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          have h2 : ∀ h₂ : H, ρ (h₁.1 * g * h₂.1) w = ρ (h₁.1 * g) w := fun h₂ => by
            rw [map_mul]
            exact congrArg (ρ (h₁.1 * g)) ((mem_hInvariants_iff ρ H w).mp hw h₂)
          simp_rw [h2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) _,
            smul_smul]
          congr 1
          have hne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          field_simp [hne]
        have hsum' : ∑ g : G, a g • heckeAction ρ H 1 (ρ g w) =
            heckeAction ρ H 1 (∑ g : G, a g • ρ g w) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_smul]
        rw [hsum_eq, hsum', ha, heckeAction_one_of_mem ρ H hv]
      obtain ⟨c, hc⟩ := hsub_inv f_v
      exact ⟨c, hc.symm.trans hf_v_w⟩
    omega
  · intro hle1 f₁ f₂
    -- Decompose `L²(G)` into irreducible `G`-subrepresentations, show `heckeAction` commutes on each
    let L2G := EuclideanSpace ℂ G
    let ρ_reg : Representation ℂ G L2G :=
      { toFun := fun g =>
          { toFun := fun φ => WithLp.toLp 2 fun x => φ (g⁻¹ * x)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_one' := by ext φ x; simp
        map_mul' := fun g₁ g₂ => by
          ext φ x
          change φ ((g₁ * g₂)⁻¹ * x) = φ (g₂⁻¹ * (g₁⁻¹ * x))
          rw [mul_inv_rev, mul_assoc] }
    have hρ_unitary : ∀ (g : G) (u v : L2G), ⟪ρ_reg g u, ρ_reg g v⟫_ℂ = ⟪u, v⟫_ℂ := by
      intro g u v
      rw [PiLp.inner_apply, PiLp.inner_apply]
      exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
        (fun i => ⟪(ρ_reg g u).ofLp i, (ρ_reg g v).ofLp i⟫_ℂ)
        (fun i => ⟪u.ofLp i, v.ofLp i⟫_ℂ)
        fun _ => rfl
    have hcomm_on_sub : ∀ (W : Subrepresentation ρ_reg),
        (∀ g : G, ∀ x : W, heckeAction ρ_reg H (f₁ * f₂) x.1 =
          heckeAction ρ_reg H (f₂ * f₁) x.1) := by
      intro W
      -- Induct on `Module.finrank ℂ W`!
      have hW_ind : ∀ (m : ℕ) (U : Subrepresentation ρ_reg),
          Module.finrank ℂ U.toSubmodule ≤ m →
          ∀ x : U.toSubmodule,
            heckeAction ρ_reg H (f₁ * f₂) x.1 = heckeAction ρ_reg H (f₂ * f₁) x.1 := by
        intro m
        induction m with
        | zero =>
          intro U hm x
          have hU_bot : U = ⊥ := by
            have h0 : Module.finrank ℂ U.toSubmodule = 0 := Nat.eq_zero_of_le_zero hm
            have hsub : Subsingleton U.toSubmodule := Module.finrank_zero_iff.mp h0
            rw [eq_bot_iff]
            intro y hy
            have hy0 : (⟨y, hy⟩ : U.toSubmodule) = 0 := Subsingleton.elim _ _
            exact congrArg Subtype.val hy0
          have hx0 : x.1 = 0 := by
            have hx_bot : x.1 ∈ (⊥ : Subrepresentation ρ_reg).toSubmodule := by
              rw [← hU_bot]
              exact x.2
            exact hx_bot
          rw [hx0, map_zero, map_zero]
        | succ m ih =>
          intro U hm x
          by_cases hU_irr : U.toRepresentation.IsIrreducible
          · -- On an irreducible subrepresentation `U`, `dim (U^H) ≤ 1`, so `heckeAction` commutes!
            have hdim := hle1 U.toSubmodule U.toRepresentation hU_irr
            have h_act_in : ∀ (f : HeckeAlgebra G H) (y : U),
                heckeAction U.toRepresentation H f y ∈ hInvariants U.toRepresentation H :=
              fun f y => heckeAction_mem_hInvariants U.toRepresentation H f y
            have h_coe : ∀ (f : HeckeAlgebra G H) (y : U),
                (heckeAction U.toRepresentation H f y).1 = heckeAction ρ_reg H f y.1 := by
              intro f y
              rw [heckeAction_apply, heckeAction_apply, Submodule.coe_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Submodule.coe_smul]
              rfl
            have h_comm_U : ∀ y : U,
                heckeAction U.toRepresentation H (f₁ * f₂) y =
                  heckeAction U.toRepresentation H (f₂ * f₁) y := by
              intro y
              rw [heckeAction_mul, heckeAction_mul, LinearMap.comp_apply, LinearMap.comp_apply]
              by_cases hbot : hInvariants U.toRepresentation H = ⊥
              · have hy1 : heckeAction U.toRepresentation H f₂ y = 0 := by
                  have hmem := h_act_in f₂ y
                  rw [hbot] at hmem; exact hmem
                have hy2 : heckeAction U.toRepresentation H f₁ y = 0 := by
                  have hmem := h_act_in f₁ y
                  rw [hbot] at hmem; exact hmem
                simp [hy1, hy2]
              · obtain ⟨⟨v₀, hv₀⟩, hv₀_in, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
                have h_span : ∀ z ∈ hInvariants U.toRepresentation H, ∃ c : ℂ, z.1 = c • v₀ := by
                  intro z hz
                  have h1 : Module.finrank ℂ (hInvariants U.toRepresentation H) = 1 := by
                    have hpos : 0 < Module.finrank ℂ (hInvariants U.toRepresentation H) := by
                      by_contra h0
                      have h0' : Module.finrank ℂ (hInvariants U.toRepresentation H) = 0 := by omega
                      rw [Submodule.finrank_eq_zero] at h0'
                      exact hbot h0'
                    omega
                  have := finrank_le_one_iff.mp hdim
                  obtain ⟨⟨u₀, hu₀⟩, hu_span⟩ := this
                  obtain ⟨c₀, hc₀⟩ := hu_span ⟨⟨v₀, hv₀⟩, hv₀_in⟩
                  obtain ⟨c₁, hc₁⟩ := hu_span ⟨z, hz⟩
                  have hc₀_ne : c₀ ≠ 0 := by
                    intro h0; apply hv₀_ne; apply Subtype.ext
                    exact (congrArg (fun x : hInvariants U.toRepresentation H => x.1.1) hc₀).symm.trans
                      (by rw [h0, zero_smul]; rfl)
                  refine ⟨c₁ * c₀⁻¹, ?_⟩
                  have h1' : u₀.1 = c₀⁻¹ • v₀ := by
                    have := congrArg (fun x : hInvariants U.toRepresentation H =>
                      c₀⁻¹ • x.1.1) hc₀
                    simpa [smul_smul, hc₀_ne] using this
                  have h2' : z.1 = c₁ • u₀.1 :=
                    congrArg (fun x : hInvariants U.toRepresentation H => x.1.1) hc₁.symm
                  rw [h2', h1', smul_smul]
                obtain ⟨c₁, hc₁⟩ := h_span _ (h_act_in f₁ ⟨v₀, hv₀⟩)
                obtain ⟨c₂, hc₂⟩ := h_span _ (h_act_in f₂ ⟨v₀, hv₀⟩)
                obtain ⟨a₁, ha₁⟩ := h_span _ (h_act_in f₁ y)
                obtain ⟨a₂, ha₂⟩ := h_span _ (h_act_in f₂ y)
                have h12 : (heckeAction U.toRepresentation H f₁
                    (heckeAction U.toRepresentation H f₂ y) : L2G) = (a₂ * c₁) • v₀ := by
                  have h_eq : heckeAction U.toRepresentation H f₂ y = a₂ • ⟨v₀, hv₀⟩ :=
                    Subtype.ext ha₂
                  rw [h_eq, map_smul, Submodule.coe_smul, hc₁, smul_smul]
                have h21 : (heckeAction U.toRepresentation H f₂
                    (heckeAction U.toRepresentation H f₁ y) : L2G) = (a₁ * c₂) • v₀ := by
                  have h_eq : heckeAction U.toRepresentation H f₁ y = a₁ • ⟨v₀, hv₀⟩ :=
                    Subtype.ext ha₁
                  rw [h_eq, map_smul, Submodule.coe_smul, hc₂, smul_smul]
                obtain ⟨d, hd⟩ := h_span _ (h_act_in 1 y)
                have ha₁_eq : a₁ • v₀ = (d * c₁) • v₀ := by
                  have h_eq : heckeAction U.toRepresentation H 1 y = d • ⟨v₀, hv₀⟩ :=
                    Subtype.ext hd
                  rw [← ha₁, ← heckeAction_comp_one U.toRepresentation H f₁ y, h_eq, map_smul,
                    Submodule.coe_smul, hc₁, smul_smul]
                have ha₂_eq : a₂ • v₀ = (d * c₂) • v₀ := by
                  have h_eq : heckeAction U.toRepresentation H 1 y = d • ⟨v₀, hv₀⟩ :=
                    Subtype.ext hd
                  rw [← ha₂, ← heckeAction_comp_one U.toRepresentation H f₂ y, h_eq, map_smul,
                    Submodule.coe_smul, hc₂, smul_smul]
                have hv₀_ne0 : v₀ ≠ 0 := fun h0 => hv₀_ne (Subtype.ext h0)
                have ha₁' : a₁ = d * c₁ := smul_left_injective ℂ hv₀_ne0 ha₁_eq
                have ha₂' : a₂ = d * c₂ := smul_left_injective ℂ hv₀_ne0 ha₂_eq
                apply Subtype.ext
                rw [h12, h21, ha₁', ha₂']
                ring_nf
            simpa [h_coe] using congrArg Subtype.val (h_comm_U x)
          · -- `U` is not irreducible: split into `W₁ ⊕ W₁ᗮ` inside `U`
            by_cases hU_bot : U = ⊥
            · have hx0 : x.1 = 0 := by
                have hx_bot : x.1 ∈ (⊥ : Subrepresentation ρ_reg).toSubmodule := by
                  rw [← hU_bot]; exact x.2
                exact hx_bot
              rw [hx0, map_zero, map_zero]
            have hnt : Nontrivial U.toSubmodule := by
              by_contra h
              rw [not_nontrivial_iff_subsingleton] at h
              exact hU_bot (Subrepresentation.ext (eq_bot_iff.mpr fun y hy =>
                congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : U.toSubmodule) 0)))
            have hex_min : ∃ W₁ : Subrepresentation ρ_reg, W₁ ≤ U ∧ W₁ ≠ ⊥ ∧
                W₁.toRepresentation.IsIrreducible := by
              let P_fin : ℕ → Prop := fun d => ∃ W₁ : Subrepresentation ρ_reg,
                W₁ ≤ U ∧ W₁ ≠ ⊥ ∧ Module.finrank ℂ W₁.toSubmodule = d
              have hex_d : ∃ d, P_fin d := ⟨Module.finrank ℂ U.toSubmodule, U, le_rfl,
                fun hbot => by
                  obtain ⟨y, hy⟩ := exists_ne (0 : U.toSubmodule)
                  have hy' : y.1 ∈ (⊥ : Subrepresentation ρ_reg).toSubmodule := hbot ▸ y.2
                  exact hy (Subtype.ext hy'), rfl⟩
              classical
              let d₀ := @Nat.find P_fin (Classical.decPred _) hex_d
              obtain ⟨W₁, hW₁_le, hW₁_ne, hW₁_dim⟩ := @Nat.find_spec P_fin (Classical.decPred _) hex_d
              have hW₁_nt : Nontrivial W₁.toSubmodule := by
                by_contra h
                rw [not_nontrivial_iff_subsingleton] at h
                exact hW₁_ne (Subrepresentation.ext (eq_bot_iff.mpr fun y hy =>
                  congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : W₁.toSubmodule) 0)))
              have hW₁_pair : ∃ a b : Subrepresentation W₁.toRepresentation, a ≠ b := by
                obtain ⟨y, hy⟩ := exists_ne (0 : W₁.toSubmodule)
                refine ⟨⊥, ⊤, fun hbot => ?_⟩
                have hy_top : y ∈ (⊤ : Subrepresentation W₁.toRepresentation).toSubmodule :=
                  Submodule.mem_top
                rw [← hbot] at hy_top
                exact hy hy_top
              refine ⟨W₁, hW₁_le, hW₁_ne,
                { exists_pair_ne := hW₁_pair, eq_bot_or_eq_top := fun V₁ => ?_ }⟩
              by_cases hV₁_bot : V₁ = ⊥
              · left; exact hV₁_bot
              · right
                let V₁' : Subrepresentation ρ_reg :=
                  { toSubmodule := V₁.toSubmodule.map W₁.toSubmodule.subtype
                    apply_mem_toSubmodule := fun g z hz => by
                      obtain ⟨y, hy, rfl⟩ := hz
                      exact ⟨W₁.toRepresentation g y, V₁.apply_mem_toSubmodule g hy, rfl⟩ }
                have hV₁'_le : V₁' ≤ W₁ := fun z ⟨y, _, hy⟩ => hy ▸ y.2
                have hV₁'_ne : V₁' ≠ ⊥ := by
                  intro hbot
                  apply hV₁_bot
                  rw [eq_bot_iff]
                  intro y hy
                  have : (y : L2G) ∈ V₁' := ⟨y, hy, rfl⟩
                  rw [hbot] at this
                  exact Subtype.ext this
                have hdim_le : Module.finrank ℂ V₁'.toSubmodule ≤ Module.finrank ℂ W₁.toSubmodule :=
                  Submodule.finrank_mono hV₁'_le
                have hdim_ge : d₀ ≤ Module.finrank ℂ V₁'.toSubmodule :=
                  Nat.find_min' hex_d ⟨V₁', hV₁'_le.trans hW₁_le, hV₁'_ne, rfl⟩
                have hdim_eq : Module.finrank ℂ V₁'.toSubmodule = Module.finrank ℂ W₁.toSubmodule := by
                  omega
                have hV₁'_eq : V₁' = W₁ :=
                  Subrepresentation.ext (Submodule.eq_of_le_of_finrank_eq hV₁'_le hdim_eq)
                rw [eq_top_iff]
                intro y _
                have hy' : (y : L2G) ∈ V₁' := by rw [hV₁'_eq]; exact y.2
                obtain ⟨z, hz, hzy⟩ := hy'
                have : z = y := Subtype.ext hzy
                exact this ▸ hz
            obtain ⟨W₁, hW₁_le, hW₁_ne, hW₁_irr⟩ := hex_min
            let W₂ : Subrepresentation ρ_reg :=
              { toSubmodule := U.toSubmodule ⊓ W₁.toSubmoduleᗮ
                apply_mem_toSubmodule := fun g z ⟨hzU, hzW₁⟩ => by
                  refine ⟨U.apply_mem_toSubmodule g hzU, fun w hw => ?_⟩
                  have h1 : ⟪w, ρ_reg g z⟫_ℂ = ⟪ρ_reg g⁻¹ w, z⟫_ℂ := by
                    rw [← hρ_unitary g (ρ_reg g⁻¹ w) z]
                    have hinv : ρ_reg g (ρ_reg g⁻¹ w) = w := by
                      change (ρ_reg g * ρ_reg g⁻¹) w = w
                      rw [← map_mul, mul_inv_cancel, map_one]
                      rfl
                    rw [hinv]
                  rw [h1]
                  exact hzW₁ _ (W₁.apply_mem_toSubmodule g⁻¹ hw) }
            have hW₁_pos : 0 < Module.finrank ℂ W₁.toSubmodule := by
              by_contra h0
              have h0' : Module.finrank ℂ W₁.toSubmodule = 0 := by omega
              rw [Submodule.finrank_eq_zero] at h0'
              exact hW₁_ne (Subrepresentation.ext h0')
            have hW₂_le : W₂ ≤ U := fun _ h => h.1
            have hU_eq : W₁.toSubmodule ⊔ W₂.toSubmodule = U.toSubmodule := by
              change W₁.toSubmodule ⊔ (U.toSubmodule ⊓ W₁.toSubmoduleᗮ) = U.toSubmodule
              rw [inf_comm]
              exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hW₁_le
            have hW₁_dim_le : Module.finrank ℂ W₁.toSubmodule ≤ m := by
              by_contra hgt
              have hle := Submodule.finrank_mono hW₁_le
              have hge : Module.finrank ℂ W₁.toSubmodule = m + 1 := by omega
              have hW₁_eq_U : W₁ = U :=
                Subrepresentation.ext (Submodule.eq_of_le_of_finrank_eq hW₁_le (by omega))
              exact hU_irr (hW₁_eq_U ▸ hW₁_irr)
            have hW₂_dim_le : Module.finrank ℂ W₂.toSubmodule ≤ m := by
              have hrank := Submodule.finrank_sup_add_finrank_inf_eq W₁.toSubmodule W₂.toSubmodule
              have hdisj : Disjoint W₁.toSubmodule W₂.toSubmodule := by
                rw [Submodule.disjoint_def]
                intro z hz1 ⟨_, hz2⟩
                exact inner_self_eq_zero.mp (hz2 z hz1)
              rw [hdisj.eq_bot, finrank_bot, add_zero, hU_eq] at hrank
              omega
            have hx_sup : x.1 ∈ W₁.toSubmodule ⊔ W₂.toSubmodule := by rw [hU_eq]; exact x.2
            obtain ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩ := Submodule.mem_sup.mp hx_sup
            rw [← hx_eq, map_add, map_add]
            rw [ih W₁ hW₁_dim_le ⟨x₁, hx₁⟩, ih W₂ hW₂_dim_le ⟨x₂, hx₂⟩]
      exact fun g => hW_ind (Module.finrank ℂ W.toSubmodule) W le_rfl
    ext g
    classical
    let δ₁ : L2G := WithLp.toLp 2 (fun x : G => if x = 1 then (1 : ℂ) else 0)
    have hact_eq : ∀ (f : HeckeAlgebra G H), (heckeAction ρ_reg H f δ₁) g = f.toFun g := by
      intro f
      rw [heckeAction_apply]
      change (∑ x : G, f.toFun x • ρ_reg x δ₁) g = f.toFun g
      have hterm : ∀ x : G, (f.toFun x • ρ_reg x δ₁) g = if x = g then f.toFun g else 0 := by
        intro x
        change f.toFun x * (if x⁻¹ * g = 1 then 1 else 0) = _
        by_cases hxg : x = g
        · subst hxg; simp
        · have hne : x⁻¹ * g ≠ 1 := inv_mul_eq_one.not.mpr hxg
          simp [hne, hxg]
      change (WithLp.ofLp (∑ x : G, f.toFun x • ρ_reg x δ₁)) g = f.toFun g
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hact_eq (f₁ * f₂), ← hact_eq (f₂ * f₁)]
    exact congrArg (fun v : L2G => v g) (hcomm_on_sub ⊤ 1 ⟨δ₁, Submodule.mem_top⟩)

/-- **Multiplicity-one theorem (full equivalence)**:
`HeckeAlgebra G H` is commutative iff `ℂ[G/H]` is multiplicity-free. -/
theorem hecke_comm_iff_multiplicityFree (G : Type u) [Group G] [Fintype G]
    (H : Subgroup G) :
    (∀ f₁ f₂ : HeckeAlgebra G H, f₁ * f₂ = f₂ * f₁) ↔
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      ρ.IsIrreducible → Module.finrank ℂ (ρ.IntertwiningMap (permRep G H)) ≤ 1) :=
  (hecke_comm_iff_invariants_le_one G H).trans
    (permRep_multiplicityFree_iff_invariants_le_one G H).symm

end MultiplicityOne

section GelfandCriterion

/-- **Gelfand's anti-involution criterion**: if there exists a bijection `τ : G ≃ G` that is an
anti-homomorphism (`τ (a * b) = τ b * τ a`) and preserves `H`-double cosets
(`∀ g, ∃ h₁ h₂ : H, τ g = h₁ * g * h₂`), then `HeckeAlgebra G H` is commutative. -/
theorem hecke_comm_of_anti_involution (G : Type*) [Group G] [Fintype G] (H : Subgroup G)
    (τ : G ≃ G) (hanti : ∀ a b : G, τ (a * b) = τ b * τ a)
    (hcoset : ∀ g : G, ∃ h₁ h₂ : H, τ g = h₁.1 * g * h₂.1) :
    ∀ f₁ f₂ : HeckeAlgebra G H, f₁ * f₂ = f₂ * f₁ := by
  have hτ_f : ∀ (f : HeckeAlgebra G H) (g : G), f.toFun (τ g) = f.toFun g := by
    intro f g
    obtain ⟨h₁, h₂, hg⟩ := hcoset g
    rw [hg, f.bi_invariant h₁ h₂ g]
  have hτ_one : τ 1 = 1 := by
    have h1 := hanti 1 1
    rw [mul_one] at h1
    exact mul_left_cancel (a := τ 1) (by simpa using h1)
  have hτ_inv : ∀ x : G, τ x⁻¹ = (τ x)⁻¹ := by
    intro x
    have h1 : τ x * τ x⁻¹ = 1 := by rw [← hanti, inv_mul_cancel, hτ_one]
    exact eq_inv_of_mul_eq_one_right h1
  intro f₁ f₂
  ext g
  calc (f₁ * f₂).toFun g
      = (f₁ * f₂).toFun (τ g) := (hτ_f (f₁ * f₂) g).symm
    _ = ∑ x : G, f₁.toFun x * f₂.toFun (x⁻¹ * τ g) := HeckeAlgebra.mul_apply f₁ f₂ (τ g)
    _ = ∑ x : G, f₁.toFun (τ x) * f₂.toFun (τ (x⁻¹ * τ g)) := by
        refine Finset.sum_congr rfl fun x _ => by rw [hτ_f f₁ x, hτ_f f₂ (x⁻¹ * τ g)]
    _ = ∑ x : G, f₁.toFun (τ x) * f₂.toFun (τ (τ g) * (τ x)⁻¹) := by
        refine Finset.sum_congr rfl fun x _ => by rw [hanti, hτ_inv]
    _ = ∑ y : G, f₁.toFun (y⁻¹ * τ (τ g)) * f₂.toFun y := by
        let e : G ≃ G := τ.trans (Equiv.inv G) |>.trans (Equiv.mulLeft (τ (τ g)))
        refine Fintype.sum_equiv e _ _ fun x => ?_
        have he : e x = τ (τ g) * (τ x)⁻¹ := rfl
        rw [he, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, mul_comm]
    _ = (f₂ * f₁).toFun (τ (τ g)) := by
        rw [HeckeAlgebra.mul_apply]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ = (f₂ * f₁).toFun g := by rw [hτ_f (f₂ * f₁) (τ g), hτ_f (f₂ * f₁) g]

end GelfandCriterion

end GelfandMultiplicityOne

end
