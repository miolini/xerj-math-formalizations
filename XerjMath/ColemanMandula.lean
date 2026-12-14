module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Coleman-Mandula Theorem (O'Raifeartaigh Mass-Degeneracy & Lie Splitting)

Formalization of O'Raifeartaigh's algebraic no-go theorem:
1. **No mass splitting**: If a Lie algebra `𝔤` over a field `k` contains an
   abelian translation family `P : ι → 𝔤` (`⁅P μ, P ν⁆ = 0`) such that
   `ad(P μ)` acts nilpotently on `𝔤` for every `μ`, then for the mass-squared
   Casimir `M² = ∑ η μ ν • ρ (P μ) * ρ (P ν)` on any representation `V`:
   - `ad(M²)` acts nilpotently on `ρ X` in `Module.End k V` for every `X : 𝔤`.
   - Every generalized eigenspace `⋃ n, ker ((M² - m² • 1)^n)` is a
     `𝔤`-submodule of `V`.
   - On any irreducible `𝔤`-representation `V` over `k`, all states with a
     defined `M²`-mass share the same eigenvalue `m²` (no mass splitting); over
     an algebraically closed field `k` with `0 < finrank k V < ∞`, such an
     eigenvalue `m²` always exists and `genEigenspace M² m² = ⊤`.
2. **Lie algebra direct-sum splitting**: When `𝔭` and `𝔥` are commuting Lie
   ideals of `𝔤` spanning `𝔤` and `𝔥` has trivial center (`center k 𝔥 = ⊥`),
   `𝔭 ⊓ 𝔥 = ⊥`, `IsCompl 𝔭 𝔥`, and `(𝔭 × 𝔥) ≃ₗ⁅k⁆ 𝔤`.
-/

@[expose] public section

namespace ColemanMandula

section AssocNilpotent

variable {E : Type*} [Ring E]

def mulLeftEnd (A : E) : Module.End ℤ E where
  toFun X := A * X
  map_add' := mul_add A
  map_smul' n X := by simp [zsmul_eq_mul, Int.cast_comm, mul_assoc]

def mulRightEnd (A : E) : Module.End ℤ E where
  toFun X := X * A
  map_add' X Y := add_mul X Y A
  map_smul' n X := by simp [zsmul_eq_mul, mul_assoc]

def adEnd (A : E) : Module.End ℤ E where
  toFun X := A * X - X * A
  map_add' X Y := by noncomm_ring
  map_smul' n X := by
    simp only [RingHom.id_apply, zsmul_eq_mul]
    have hc : A * (n : E) = (n : E) * A := (Int.cast_comm n A).symm
    calc A * ((n : E) * X) - (n : E) * X * A
        = (A * (n : E)) * X - (n : E) * (X * A) := by noncomm_ring
      _ = ((n : E) * A) * X - (n : E) * (X * A) := by rw [hc]
      _ = (n : E) * (A * X) - (n : E) * (X * A) := by noncomm_ring
      _ = (n : E) * (A * X - X * A) := (mul_sub (n : E) (A * X) (X * A)).symm

private lemma mulLeft_commute_mulRight (A B : E) :
    Commute (mulLeftEnd A) (mulRightEnd B) := by
  ext X; simp [mulLeftEnd, mulRightEnd, mul_assoc]

private lemma mulLeft_commute_ad (A B : E) (hAB : Commute A B) :
    Commute (mulLeftEnd A) (adEnd B) := by
  ext X
  simp only [mul_apply_eq_comp, mulLeftEnd, adEnd, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : A * B = B * A := hAB.eq
  calc A * (B * X - X * B)
      = (A * B) * X - A * X * B := by noncomm_ring
    _ = (B * A) * X - A * X * B := by rw [h1]
    _ = B * (A * X) - A * X * B := by noncomm_ring

private lemma mulRight_commute_ad (A B : E) (hAB : Commute A B) :
    Commute (mulRightEnd B) (adEnd A) := by
  ext X
  simp only [mul_apply_eq_comp, mulRightEnd, adEnd, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : A * B = B * A := hAB.eq
  calc (A * X - X * A) * B
      = A * X * B - X * (A * B) := by noncomm_ring
    _ = A * X * B - X * (B * A) := by rw [h1]
    _ = A * (X * B) - X * B * A := by noncomm_ring

private lemma ad_commute_ad (A B : E) (hAB : Commute A B) :
    Commute (adEnd A) (adEnd B) := by
  ext X
  simp only [mul_apply_eq_comp, adEnd, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : A * B = B * A := hAB.eq
  calc A * (B * X - X * B) - (B * X - X * B) * A
      = (A * B) * X - A * X * B - B * X * A + X * (B * A) := by noncomm_ring
    _ = (B * A) * X - A * X * B - B * X * A + X * (A * B) := by rw [h1]
    _ = B * (A * X - X * A) - (A * X - X * A) * B := by noncomm_ring

private lemma mulLeftEnd_pow (A : E) (k : ℕ) (X : E) :
    ((mulLeftEnd A) ^ k) X = A ^ k * X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mulLeftEnd]
    simp [pow_succ', mul_assoc]

private lemma mulRightEnd_pow (A : E) (k : ℕ) (X : E) :
    ((mulRightEnd A) ^ k) X = X * A ^ k := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mulRightEnd]
    simp [pow_succ, mul_assoc]

private lemma pow_eq_zero_of_le {f : Module.End ℤ E} {n k : ℕ} {X : E}
    (hfn : (f ^ n) X = 0) (hnk : n ≤ k) : (f ^ k) X = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [add_comm, pow_add, mul_apply_eq_comp, hfn, map_zero]

/-- An element `A` of a ring `E` acts ad-nilpotently on `X ∈ E` if `(ad A)^n X = 0`
for some `n : ℕ`, where `ad A Y = A * Y - Y * A`. -/
def IsAdNilpotent (A X : E) : Prop :=
  ∃ n : ℕ, ((adEnd A) ^ n) X = 0

lemma isAdNilpotent_zero (X : E) : IsAdNilpotent (0 : E) X := by
  refine ⟨1, ?_⟩
  simp [adEnd]

private lemma end_natCast_apply (c : ℕ) (Y : E) : (c : Module.End ℤ E) Y = c • Y := by
  induction c with
  | zero => simp
  | succ c ih => simp [Nat.cast_succ, add_smul, ih]

lemma isAdNilpotent_add {A B X : E} (hAB : Commute A B)
    (hA : IsAdNilpotent A X) (hB : IsAdNilpotent B X) :
    IsAdNilpotent (A + B) X := by
  rcases hA with ⟨n, hn⟩
  rcases hB with ⟨m, hm⟩
  refine ⟨n + m, ?_⟩
  have h_eq : adEnd (A + B) = adEnd A + adEnd B := by
    ext Y; simp [adEnd]; noncomm_ring
  rw [h_eq, (ad_commute_ad A B hAB).add_pow]
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, end_natCast_apply, map_nsmul]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hkn : n ≤ k
  · have h_comm := (ad_commute_ad A B hAB).pow_pow k (n + m - k)
    have h_app : (adEnd A ^ k) ((adEnd B ^ (n + m - k)) X) =
        (adEnd B ^ (n + m - k)) ((adEnd A ^ k) X) :=
      congrArg (fun f : Module.End ℤ E => f X) h_comm.eq
    rw [h_app, pow_eq_zero_of_le hn hkn, map_zero, smul_zero]
  · have hkm : m ≤ n + m - k := by omega
    rw [pow_eq_zero_of_le hm hkm, map_zero, smul_zero]

lemma isAdNilpotent_mul {A B X : E} (hAB : Commute A B)
    (hA : IsAdNilpotent A X) (hB : IsAdNilpotent B X) :
    IsAdNilpotent (A * B) X := by
  rcases hA with ⟨n, hn⟩
  rcases hB with ⟨m, hm⟩
  refine ⟨n + m, ?_⟩
  have h_eq : adEnd (A * B) =
      mulLeftEnd A * adEnd B + mulRightEnd B * adEnd A := by
    ext Y
    simp only [LinearMap.add_apply, mul_apply_eq_comp,
      adEnd, mulLeftEnd, mulRightEnd, LinearMap.coe_mk, AddHom.coe_mk]
    noncomm_ring
  have hc_L : Commute (mulLeftEnd A) (mulRightEnd B * adEnd A) :=
    (mulLeft_commute_mulRight A B).mul_right (mulLeft_commute_ad A A (Commute.refl A))
  have hc_R : Commute (adEnd B) (mulRightEnd B * adEnd A) :=
    (mulRight_commute_ad B B (Commute.refl B)).symm.mul_right (ad_commute_ad B A hAB.symm)
  have hc1 : Commute (mulLeftEnd A * adEnd B) (mulRightEnd B * adEnd A) :=
    hc_L.mul_left hc_R
  rw [h_eq, hc1.add_pow]
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, end_natCast_apply, map_nsmul]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  have hpow1 : (mulLeftEnd A * adEnd B) ^ k =
      mulLeftEnd A ^ k * adEnd B ^ k :=
    (mulLeft_commute_ad A B hAB).mul_pow k
  have hpow2 : (mulRightEnd B * adEnd A) ^ (n + m - k) =
      mulRightEnd B ^ (n + m - k) * adEnd A ^ (n + m - k) :=
    (mulRight_commute_ad A B hAB).mul_pow (n + m - k)
  rw [hpow1, hpow2]
  by_cases hkm : m ≤ k
  · have hc_ad : Commute (adEnd B ^ k) (mulRightEnd B ^ (n + m - k)) :=
      ((mulRight_commute_ad B B (Commute.refl B)).symm).pow_pow k (n + m - k)
    have hc_ad2 : Commute (adEnd B ^ k) (adEnd A ^ (n + m - k)) :=
      (ad_commute_ad B A hAB.symm).pow_pow k (n + m - k)
    have h1 : (mulLeftEnd A ^ k) ((adEnd B ^ k)
          ((mulRightEnd B ^ (n + m - k)) ((adEnd A ^ (n + m - k)) X))) = 0 := by
      have h_swap1 : (adEnd B ^ k) ((mulRightEnd B ^ (n + m - k)) ((adEnd A ^ (n + m - k)) X)) =
          (mulRightEnd B ^ (n + m - k)) ((adEnd B ^ k) ((adEnd A ^ (n + m - k)) X)) :=
        congrArg (fun f : Module.End ℤ E => f ((adEnd A ^ (n + m - k)) X)) hc_ad.eq
      have h_swap2 : (adEnd B ^ k) ((adEnd A ^ (n + m - k)) X) =
          (adEnd A ^ (n + m - k)) ((adEnd B ^ k) X) :=
        congrArg (fun f : Module.End ℤ E => f X) hc_ad2.eq
      rw [h_swap1, h_swap2, pow_eq_zero_of_le hm hkm, map_zero, map_zero, map_zero]
    simp only [mul_apply_eq_comp]
    rw [h1, smul_zero]
  · have hkn : n ≤ n + m - k := by omega
    simp only [mul_apply_eq_comp]
    rw [pow_eq_zero_of_le hn hkn, map_zero, map_zero, map_zero, smul_zero]

lemma isAdNilpotent_smul {k : Type*} [CommRing k] [Algebra k E]
    (c : k) {A X : E} (hA : IsAdNilpotent A X) :
    IsAdNilpotent (c • A) X := by
  rcases hA with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h_pow : ∀ m : ℕ, (adEnd (c • A) ^ m) X = (c ^ m) • ((adEnd A ^ m) X) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ' (adEnd A) m, mul_apply_eq_comp,
        pow_succ' c m]
      change adEnd (c • A) (c ^ m • ((adEnd A ^ m) X)) =
        (c * c ^ m) • adEnd A ((adEnd A ^ m) X)
      simp only [adEnd, LinearMap.coe_mk, AddHom.coe_mk,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, smul_smul]
  rw [h_pow n, hn, smul_zero]

lemma isAdNilpotent_sub_algebraMap {k : Type*} [CommRing k] [Algebra k E]
    (c : k) {A X : E} (hA : IsAdNilpotent A X) :
    IsAdNilpotent (A - algebraMap k E c) X := by
  rcases hA with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h_eq : adEnd (A - algebraMap k E c) = adEnd A := by
    ext Y
    simp only [adEnd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sub_mul, mul_sub, Algebra.commutes c Y]
    abel
  rw [h_eq, hn]

/-- Binomial-Leibniz identity: `T^N * B = ∑ k, C(N, k) • ((ad T)^k B) * T^(N - k)`. -/
lemma pow_mul_eq_sum_ad_pow (T B : E) (N : ℕ) :
    T ^ N * B =
      ∑ k ∈ Finset.range (N + 1),
        (Nat.choose N k : ℤ) • (((adEnd T ^ (N - k)) B) * T ^ k) := by
  have h_eq : mulLeftEnd T = mulRightEnd T + adEnd T := by
    ext Y; simp [mulLeftEnd, mulRightEnd, adEnd]
  have h_comm : Commute (mulRightEnd T) (adEnd T) :=
    mulRight_commute_ad T T (Commute.refl T)
  have h_pow : (mulLeftEnd T ^ N) B = ((mulRightEnd T + adEnd T) ^ N) B := by
    rw [h_eq]
  rw [mulLeftEnd_pow, h_comm.add_pow] at h_pow
  rw [h_pow]
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, mulRightEnd_pow, end_natCast_apply,
    map_nsmul, Nat.cast_smul_eq_nsmul]

end AssocNilpotent

section ORaifeartaigh

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k 𝔤 V : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
variable [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- The mass-squared Casimir element `M² = ∑ μ ν, η μ ν • (ι (P μ) * ι (P ν))`
in the universal enveloping algebra `U(𝔤)`. -/
noncomputable def massSqCasimir {ι : Type*} [Fintype ι]
    (P : ι → 𝔤) (η : ι → ι → k) : UniversalEnvelopingAlgebra k 𝔤 :=
  ∑ μ : ι, ∑ ν : ι,
    η μ ν • (UniversalEnvelopingAlgebra.ι k (P μ) * UniversalEnvelopingAlgebra.ι k (P ν))

/-- The mass-squared operator `M² = ∑ μ ν, η μ ν • (ρ (P μ) * ρ (P ν))`
acting on the representation `V` via `ρ : 𝔤 →ₗ⁅k⁆ Module.End k V`. -/
def massSqOp {ι : Type*} [Fintype ι]
    (ρ : 𝔤 →ₗ⁅k⁆ Module.End k V) (P : ι → 𝔤) (η : ι → ι → k) : Module.End k V :=
  ∑ μ : ι, ∑ ν : ι, η μ ν • (ρ (P μ) * ρ (P ν))

omit [LieRingModule 𝔤 V] [LieModule k 𝔤 V] in
lemma lift_massSqCasimir {ι : Type*} [Fintype ι]
    (ρ : 𝔤 →ₗ⁅k⁆ Module.End k V) (P : ι → 𝔤) (η : ι → ι → k) :
    UniversalEnvelopingAlgebra.lift k ρ (massSqCasimir P η) = massSqOp ρ P η := by
  simp [massSqCasimir, massSqOp, map_sum, map_smul, map_mul]

omit [LieRingModule 𝔤 V] [LieModule k 𝔤 V] in
/-- If `ad(P μ)` acts nilpotently on `𝔤`, then `ad(ρ (P μ))` acts nilpotently
on `ρ X` inside `Module.End k V` for every `X : 𝔤`. -/
lemma isAdNilpotent_repr_of_isNilpotent_ad
    (ρ : 𝔤 →ₗ⁅k⁆ Module.End k V) {P X : 𝔤}
    (h_nil : IsNilpotent (LieAlgebra.ad k 𝔤 P)) :
    IsAdNilpotent (ρ P) (ρ X) := by
  rcases h_nil with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h_iter : ∀ m : ℕ, ((adEnd (ρ P)) ^ m) (ρ X) =
      ρ (((LieAlgebra.ad k 𝔤 P) ^ m) X) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      change ⁅ρ P, ρ (((LieAlgebra.ad k 𝔤 P) ^ m) X)⁆ =
        ρ ⁅P, ((LieAlgebra.ad k 𝔤 P) ^ m) X⁆
      rw [← LieHom.map_lie]
  rw [h_iter n, hn]
  simp

omit [LieRingModule 𝔤 V] [LieModule k 𝔤 V] in
/-- If `P : ι → 𝔤` is a commuting family (`⁅P μ, P ν⁆ = 0`) and each `ad(P μ)` acts
nilpotently on `𝔤`, then `ad(M²)` acts nilpotently on `ρ X` for every `X : 𝔤`. -/
theorem massSqOp_isAdNilpotent {ι : Type*} [Fintype ι]
    (ρ : 𝔤 →ₗ⁅k⁆ Module.End k V) (P : ι → 𝔤) (η : ι → ι → k)
    (h_comm : ∀ μ ν : ι, ⁅P μ, P ν⁆ = 0)
    (h_nil : ∀ μ : ι, IsNilpotent (LieAlgebra.ad k 𝔤 (P μ)))
    (X : 𝔤) :
    IsAdNilpotent (massSqOp ρ P η) (ρ X) := by
  have h_comm_op : ∀ μ ν : ι, Commute (ρ (P μ)) (ρ (P ν)) := by
    intro μ ν
    rw [commute_iff_eq]
    have h0 : ρ (P μ) * ρ (P ν) - ρ (P ν) * ρ (P μ) = 0 := by
      change ⁅ρ (P μ), ρ (P ν)⁆ = 0
      rw [← LieHom.map_lie, h_comm μ ν, map_zero]
    exact sub_eq_zero.mp h0
  have h_term : ∀ μ ν : ι,
      IsAdNilpotent (η μ ν • (ρ (P μ) * ρ (P ν))) (ρ X) := by
    intro μ ν
    exact isAdNilpotent_smul (η μ ν)
      (isAdNilpotent_mul (h_comm_op μ ν)
        (isAdNilpotent_repr_of_isNilpotent_ad ρ (h_nil μ))
        (isAdNilpotent_repr_of_isNilpotent_ad ρ (h_nil ν)))
  have h_comm_prod : ∀ μ₁ ν₁ μ₂ ν₂ : ι,
      Commute (η μ₁ ν₁ • (ρ (P μ₁) * ρ (P ν₁))) (η μ₂ ν₂ • (ρ (P μ₂) * ρ (P ν₂))) := by
    intro μ₁ ν₁ μ₂ ν₂
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    exact ((h_comm_op μ₁ μ₂).mul_left (h_comm_op ν₁ μ₂)).mul_right
      ((h_comm_op μ₁ ν₂).mul_left (h_comm_op ν₁ ν₂))
  have h_sum : ∀ s : Finset (ι × ι),
      IsAdNilpotent (∑ p ∈ s, η p.1 p.2 • (ρ (P p.1) * ρ (P p.2))) (ρ X) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [isAdNilpotent_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine isAdNilpotent_add ?_ (h_term a.1 a.2) ih
      refine Commute.sum_right _ _ _ fun b _ => h_comm_prod a.1 a.2 b.1 b.2
  have h_eq : massSqOp ρ P η =
      ∑ p ∈ (Finset.univ : Finset (ι × ι)), η p.1 p.2 • (ρ (P p.1) * ρ (P p.2)) := by
    simp [massSqOp, Fintype.sum_prod_type]
  rw [h_eq]
  exact h_sum Finset.univ

/-- The generalized eigenspace `⋃ n, ker ((M² - m² • 1)^n)` of `M²` is a
`𝔤`-submodule of `V` whenever `ad(P μ)` acts nilpotently on `𝔤`. -/
def massGenEigenspace {ι : Type*} [Fintype ι]
    (P : ι → 𝔤) (η : ι → ι → k)
    (h_comm : ∀ μ ν : ι, ⁅P μ, P ν⁆ = 0)
    (h_nil : ∀ μ : ι, IsNilpotent (LieAlgebra.ad k 𝔤 (P μ)))
    (mSq : k) : LieSubmodule k 𝔤 V where
  toSubmodule := (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq
  lie_mem {X v} hv := by
    change v ∈ (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq at hv
    change LieModule.toEnd k 𝔤 V X v ∈
      (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq
    rw [Module.End.mem_maxGenEigenspace] at hv ⊢
    rcases hv with ⟨m, hm⟩
    have h_ad := massSqOp_isAdNilpotent (LieModule.toEnd k 𝔤 V) P η h_comm h_nil X
    have h_sub := isAdNilpotent_sub_algebraMap mSq h_ad
    rcases h_sub with ⟨n, hn⟩
    refine ⟨n + m, ?_⟩
    set T : Module.End k V :=
      massSqOp (LieModule.toEnd k 𝔤 V) P η - algebraMap k (Module.End k V) mSq
    set B : Module.End k V := LieModule.toEnd k 𝔤 V X
    change (T ^ (n + m)) (B v) = 0
    have h_mul : (T ^ (n + m) * B) v = ((T ^ (n + m)) (B v)) := rfl
    rw [← h_mul, pow_mul_eq_sum_ad_pow T B (n + m)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjn : n ≤ n + m - j
    · rw [pow_eq_zero_of_le hn hjn]
      simp
    · have hjm : m ≤ j := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjm
      have hm' : (T ^ m) v = 0 := by simpa [T, Algebra.algebraMap_eq_smul_one] using hm
      rw [hr, add_comm m r, pow_add, mul_apply_eq_comp, hm', map_zero, map_zero, smul_zero]

/-- **O'Raifeartaigh No-Mass-Splitting Theorem (general field)**:
If `V` is an irreducible `𝔤`-module (no proper nontrivial `LieSubmodule k 𝔤 V`)
and `mSq` is an eigenvalue of `M²` on `V`, then every state in `V` lies in the
generalized eigenspace of `M²` for `mSq`, and in particular any `M²`-eigenvector
in `V` has eigenvalue `mSq` (no mass splitting). -/
theorem oraifeartaigh_no_mass_splitting {ι : Type*} [Fintype ι]
    (P : ι → 𝔤) (η : ι → ι → k)
    (h_comm : ∀ μ ν : ι, ⁅P μ, P ν⁆ = 0)
    (h_nil : ∀ μ : ι, IsNilpotent (LieAlgebra.ad k 𝔤 (P μ)))
    (h_irred : ∀ W : LieSubmodule k 𝔤 V, W = ⊥ ∨ W = ⊤)
    {mSq : k} (h_ev : (massSqOp (LieModule.toEnd k 𝔤 V) P η).HasEigenvalue mSq) :
    (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq = ⊤ := by
  let W := massGenEigenspace (k := k) (𝔤 := 𝔤) (V := V) P η h_comm h_nil mSq
  have hW_ne : W ≠ ⊥ := by
    intro h_bot
    have h_le : (massSqOp (LieModule.toEnd k 𝔤 V) P η).eigenspace mSq ≤
        (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq := by
      intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      simpa [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul] using sub_eq_zero.mpr hv
    have h_gen_bot : (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq = ⊥ :=
      congrArg LieSubmodule.toSubmodule h_bot
    rw [h_gen_bot, le_bot_iff] at h_le
    exact h_ev h_le
  have hW_top : W = ⊤ := (h_irred W).resolve_left hW_ne
  exact congrArg LieSubmodule.toSubmodule hW_top

/-- **O'Raifeartaigh No-Mass-Splitting Theorem (finite-dimensional over an algebraically closed field)**:
On any nontrivial finite-dimensional irreducible `𝔤`-representation `V` over an
algebraically closed field `k`, there exists a unique mass-squared eigenvalue `mSq`
such that `maxGenEigenspace M² mSq = ⊤` (every `M²`-eigenvector has eigenvalue `mSq`). -/
theorem oraifeartaigh_no_mass_splitting_algClosed [IsAlgClosed k] [FiniteDimensional k V]
    [Nontrivial V] {ι : Type*} [Fintype ι]
    (P : ι → 𝔤) (η : ι → ι → k)
    (h_comm : ∀ μ ν : ι, ⁅P μ, P ν⁆ = 0)
    (h_nil : ∀ μ : ι, IsNilpotent (LieAlgebra.ad k 𝔤 (P μ)))
    (h_irred : ∀ W : LieSubmodule k 𝔤 V, W = ⊥ ∨ W = ⊤) :
    ∃ mSq : k,
      (massSqOp (LieModule.toEnd k 𝔤 V) P η).maxGenEigenspace mSq = ⊤ ∧
      ∀ mSq' : k, (massSqOp (LieModule.toEnd k 𝔤 V) P η).HasEigenvalue mSq' → mSq' = mSq := by
  obtain ⟨mSq, hmSq⟩ := (massSqOp (LieModule.toEnd k 𝔤 V) P η).exists_eigenvalue
  refine ⟨mSq, oraifeartaigh_no_mass_splitting P η h_comm h_nil h_irred hmSq, ?_⟩
  intro mSq' hmSq'
  have h1 := oraifeartaigh_no_mass_splitting P η h_comm h_nil h_irred hmSq
  have h2 := oraifeartaigh_no_mass_splitting P η h_comm h_nil h_irred hmSq'
  by_contra hne
  have h_disj := Module.End.independent_maxGenEigenspace
    (massSqOp (LieModule.toEnd k 𝔤 V) P η)
  have h_disj' := h_disj.pairwiseDisjoint (Ne.symm hne)
  dsimp [Function.onFun] at h_disj'
  rw [h1, h2, disjoint_top] at h_disj'
  exact top_ne_bot h_disj'

end ORaifeartaigh

section LieSplitting

variable {k 𝔤 : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- If `𝔭` and `𝔥` are commuting Lie subalgebras of `𝔤` and `𝔥` has trivial center
(`center k 𝔥 = ⊥`), then `𝔭 ⊓ 𝔥 = ⊥`. -/
theorem subalgebra_disjoint_of_center_eq_bot
    (𝔭 𝔥 : LieSubalgebra k 𝔤)
    (h_comm : ∀ p ∈ 𝔭, ∀ h ∈ 𝔥, ⁅p, h⁆ = 0)
    (h_center : LieAlgebra.center k 𝔥 = ⊥) :
    Disjoint 𝔭 𝔥 := by
  rw [disjoint_iff]
  ext x
  simp only [LieSubalgebra.mem_inf, LieSubalgebra.mem_bot]
  constructor
  · rintro ⟨hx_p, hx_h⟩
    have hx_center : (⟨x, hx_h⟩ : 𝔥) ∈ LieAlgebra.center k 𝔥 := by
      simp only [LieAlgebra.center]
      intro y
      ext
      change ⁅y.1, x⁆ = 0
      rw [← neg_eq_zero, lie_skew x y.1, h_comm x hx_p y.1 y.2]
    rw [h_center, LieSubmodule.mem_bot] at hx_center
    exact congrArg Subtype.val hx_center
  · rintro rfl
    exact ⟨zero_mem 𝔭, zero_mem 𝔥⟩

/-- **Coleman-Mandula Lie Algebra Direct-Sum Splitting**:
When `𝔭` and `𝔥` are commuting Lie ideals of `𝔤` spanning `𝔤` (`𝔭 ⊔ 𝔥 = ⊤`)
and `𝔥` has trivial center (`center k 𝔥 = ⊥`, e.g. compact semisimple),
`IsCompl 𝔭 𝔥` holds and `𝔤` splits as the direct product Lie algebra `𝔭 × 𝔥`. -/
theorem lie_direct_sum_splitting
    (𝔭 𝔥 : LieIdeal k 𝔤)
    (h_comm : ∀ p ∈ 𝔭, ∀ h ∈ 𝔥, ⁅p, h⁆ = 0)
    (h_span : 𝔭 ⊔ 𝔥 = ⊤)
    (h_center : LieAlgebra.center k 𝔥 = ⊥) :
    IsCompl 𝔭 𝔥 ∧ Nonempty ((𝔭 × 𝔥) ≃ₗ⁅k⁆ 𝔤) := by
  have h_disj : Disjoint 𝔭 𝔥 := by
    have h_sub := subalgebra_disjoint_of_center_eq_bot (𝔭 : LieSubalgebra k 𝔤) (𝔥 : LieSubalgebra k 𝔤)
      h_comm h_center
    rw [disjoint_iff] at h_sub ⊢
    ext x
    have := congrArg (fun S : LieSubalgebra k 𝔤 => x ∈ S) h_sub
    simpa using this
  have h_compl : IsCompl 𝔭 𝔥 := ⟨h_disj, codisjoint_iff.mpr h_span⟩
  refine ⟨h_compl, ⟨?_⟩⟩
  let f : (𝔭 × 𝔥) →ₗ⁅k⁆ 𝔤 :=
    { toFun := fun x => x.1.1 + x.2.1
      map_add' := fun x y => by simp [add_add_add_comm]
      map_smul' := fun c x => by simp [smul_add]
      map_lie' := fun {x y} => by
        change ⁅x.1.1, y.1.1⁆ + ⁅x.2.1, y.2.1⁆ = ⁅x.1.1 + x.2.1, y.1.1 + y.2.1⁆
        symm
        rw [lie_add, add_lie, add_lie, h_comm x.1.1 x.1.2 y.2.1 y.2.2,
          ← lie_skew x.2.1 y.1.1, h_comm y.1.1 y.1.2 x.2.1 x.2.2, neg_zero, add_zero, zero_add] }
  refine LieEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨p, h⟩ h0
    have h0' : p.1 + h.1 = 0 := h0
    have hp_eq : p.1 = -h.1 := eq_neg_of_add_eq_zero_left h0'
    have hp_in_h : p.1 ∈ 𝔥 := by rw [hp_eq]; exact neg_mem h.2
    have hp0 : p.1 = 0 := by
      have h_mem : p.1 ∈ 𝔭 ⊓ 𝔥 := ⟨p.2, hp_in_h⟩
      rw [h_disj.eq_bot] at h_mem
      exact h_mem
    have hh0 : h.1 = 0 := by simpa [hp0] using h0'
    ext <;> assumption
  · intro g
    have hg : g ∈ 𝔭 ⊔ 𝔥 := by rw [h_span]; trivial
    rw [LieSubmodule.mem_sup] at hg
    rcases hg with ⟨p, hp, h, hh, rfl⟩
    exact ⟨(⟨p, hp⟩, ⟨h, hh⟩), rfl⟩

end LieSplitting

end ColemanMandula

end
