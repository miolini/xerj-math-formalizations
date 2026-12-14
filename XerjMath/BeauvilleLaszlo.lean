module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Regular.SMul
import Mathlib.Tactic

public section

namespace BeauvilleLaszlo

open TensorProduct

/-- Data of an `f`-adic completion `Rhat` of a commutative ring `R` with respect to a
regular element `f : R`: `f` is regular on both `R` and `Rhat`, and `R / fR ≃ Rhat / fRhat`. -/
structure FAdicData (R : Type*) [CommRing R] (f : R) (Rhat : Type*) [CommRing Rhat]
    [Algebra R Rhat] : Prop where
  /-- `f` is regular on `R`. -/
  reg_R : IsSMulRegular R f
  /-- `f` is regular on `Rhat`. -/
  reg_Rhat : IsSMulRegular Rhat (algebraMap R Rhat f)
  /-- `R → Rhat` is surjective modulo `f`. -/
  surj_mod_f : ∀ x : Rhat, ∃ (r : R) (y : Rhat),
    x = algebraMap R Rhat r + algebraMap R Rhat f * y
  /-- `f Rhat ∩ R = f R`. -/
  inj_mod_f : ∀ r : R, (∃ y : Rhat, algebraMap R Rhat r = algebraMap R Rhat f * y) →
    ∃ s : R, r = f * s

private lemma away_isUnit {R : Type*} [CommRing R] (f : R) (Rf : Type*) [CommRing Rf]
    [Algebra R Rf] [IsLocalization.Away f Rf] :
    IsUnit (algebraMap R Rf f) :=
  IsLocalization.map_units (S := Rf) (⟨f, Submonoid.mem_powers f⟩ : Submonoid.powers f)

lemma fAdicData_surj_mod_pow {R Rhat : Type*} [CommRing R] [CommRing Rhat] [Algebra R Rhat]
    {f : R} (h : FAdicData R f Rhat) :
    ∀ (n : ℕ) (x : Rhat), ∃ (r : R) (y : Rhat),
      x = algebraMap R Rhat r + (algebraMap R Rhat f) ^ n * y := by
  intro n
  induction n with
  | zero =>
    intro x
    exact ⟨0, x, by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨r₁, y₁, hx⟩ := ih x
    obtain ⟨r₂, y₂, hy₁⟩ := h.surj_mod_f y₁
    refine ⟨r₁ + f ^ n * r₂, y₂, ?_⟩
    rw [hx, hy₁]
    simp only [map_add, map_mul, map_pow, pow_succ]
    ring

lemma fAdicData_inj_mod_pow {R Rhat : Type*} [CommRing R] [CommRing Rhat] [Algebra R Rhat]
    {f : R} (h : FAdicData R f Rhat) :
    ∀ (n : ℕ) (r : R),
      (∃ y : Rhat, algebraMap R Rhat r = (algebraMap R Rhat f) ^ n * y) →
      ∃ s : R, r = f ^ n * s := by
  intro n
  induction n with
  | zero =>
    intro r _
    exact ⟨r, by simp⟩
  | succ n ih =>
    intro r ⟨y, hy⟩
    have hy1 : algebraMap R Rhat r =
        algebraMap R Rhat f * ((algebraMap R Rhat f) ^ n * y) := by
      rw [hy, pow_succ']
      ring
    obtain ⟨s₁, rfl⟩ := h.inj_mod_f r ⟨(algebraMap R Rhat f) ^ n * y, hy1⟩
    have hreg : algebraMap R Rhat f * algebraMap R Rhat s₁ =
        algebraMap R Rhat f * ((algebraMap R Rhat f) ^ n * y) := by
      rw [← map_mul, hy1]
    have hs₁ : algebraMap R Rhat s₁ = (algebraMap R Rhat f) ^ n * y := h.reg_Rhat hreg
    obtain ⟨s, rfl⟩ := ih s₁ ⟨y, hs₁⟩
    exact ⟨s, by rw [pow_succ']; ring⟩

/-- **Beauville-Laszlo pullback square for the base ring**: `0 → R → R[1/f] × Rhat → Rhat[1/f]`
is a pullback square. -/
theorem beauville_laszlo_ring_pullback {R Rhat : Type*} [CommRing R] [CommRing Rhat]
    [Algebra R Rhat] {f : R} (h : FAdicData R f Rhat) :
    ∀ (x : Localization.Away f) (y : Rhat),
      (Localization.awayMap (algebraMap R Rhat) f :
        Localization.Away f →+* Localization.Away (algebraMap R Rhat f)) x =
        algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) y →
      ∃! r : R, algebraMap R (Localization.Away f) r = x ∧ algebraMap R Rhat r = y := by
  intro x y hxy
  obtain ⟨k, r₀, hx⟩ := IsLocalization.Away.surj f x
  have hk_eq : algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
      ((algebraMap R Rhat f) ^ k * y - algebraMap R Rhat r₀) = 0 := by
    rw [map_sub, map_mul, map_pow, ← hxy, ← map_pow]
    have hmap : (Localization.awayMap (algebraMap R Rhat) f :
          Localization.Away f →+* Localization.Away (algebraMap R Rhat f))
        (algebraMap R (Localization.Away f) r₀) =
        algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r₀) := by
      simp [Localization.awayMap, IsLocalization.Away.map]
    have hpow : (Localization.awayMap (algebraMap R Rhat) f :
          Localization.Away f →+* Localization.Away (algebraMap R Rhat f))
        (algebraMap R (Localization.Away f) (f ^ k)) =
        algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) ((algebraMap R Rhat f) ^ k) := by
      simp [Localization.awayMap, IsLocalization.Away.map]
    calc algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) ((algebraMap R Rhat f) ^ k) *
          (Localization.awayMap (algebraMap R Rhat) f) x -
        algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r₀)
        = (Localization.awayMap (algebraMap R Rhat) f)
            (algebraMap R (Localization.Away f) (f ^ k) * x) -
          algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r₀) := by
            rw [← hpow, map_mul]
      _ = (Localization.awayMap (algebraMap R Rhat) f)
            (algebraMap R (Localization.Away f) r₀) -
          algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r₀) := by
            rw [← hx, mul_comm x, ← map_pow]
      _ = 0 := by rw [hmap, sub_self]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R Rhat f))] at hk_eq
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hk_eq
  have hpow_reg : IsSMulRegular Rhat ((algebraMap R Rhat f) ^ m) :=
    IsSMulRegular.pow m h.reg_Rhat
  have hy_eq : (algebraMap R Rhat f) ^ k * y = algebraMap R Rhat r₀ := by
    apply hpow_reg
    change (algebraMap R Rhat f) ^ m * ((algebraMap R Rhat f) ^ k * y) =
      (algebraMap R Rhat f) ^ m * algebraMap R Rhat r₀
    rw [← sub_eq_zero, ← mul_sub]
    simpa [smul_eq_mul] using hm
  obtain ⟨r, hr⟩ := fAdicData_inj_mod_pow h k r₀ ⟨y, hy_eq.symm⟩
  have hy_r : algebraMap R Rhat r = y := by
    have hpow_reg_k : IsSMulRegular Rhat ((algebraMap R Rhat f) ^ k) :=
      IsSMulRegular.pow k h.reg_Rhat
    apply hpow_reg_k
    change (algebraMap R Rhat f) ^ k * algebraMap R Rhat r = (algebraMap R Rhat f) ^ k * y
    rw [← map_pow, ← map_mul, ← hr, ← hy_eq, map_pow]
  have hx_r : algebraMap R (Localization.Away f) r = x := by
    have hunit : IsUnit (algebraMap R (Localization.Away f) (f ^ k)) := by
      rw [map_pow]
      exact IsUnit.pow k (away_isUnit f (Localization.Away f))
    apply hunit.mul_left_cancel
    rw [← map_mul, ← hr, map_pow, mul_comm, hx]
  refine ⟨r, ⟨hx_r, hy_r⟩, ?_⟩
  intro r' ⟨hr'x, _⟩
  have hsub : algebraMap R (Localization.Away f) (r' - r) = 0 := by
    rw [map_sub, hr'x, hx_r, sub_self]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hsub
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hsub
  have hpow_reg_m : IsSMulRegular R (f ^ m) := IsSMulRegular.pow m h.reg_R
  have hdiff : r' - r = 0 := hpow_reg_m (by simpa [smul_eq_mul] using hm)
  exact sub_eq_zero.mp hdiff

/-- A Beauville-Laszlo descent triple over `(R, f, Rhat)` with localization `Rf = R[1/f]`
consists of an `Rf`-module `M₁`, an `f`-regular `Rhat`-module `M₂`, and an
`Rhat[1/f]`-linear gluing isomorphism `Rhat[1/f] ⊗_{Rf} M₁ ≃ M₂[1/f]`. -/
structure DescentTriple (R : Type*) [CommRing R] (f : R) (Rhat : Type*) [CommRing Rhat]
    [Algebra R Rhat] (Rf : Type*) [CommRing Rf] [Algebra R Rf]
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))] where
  /-- Module over `Rf`. -/
  M₁ : Type*
  [addCommGroup₁ : AddCommGroup M₁]
  [module₁ : Module Rf M₁]
  [moduleR₁ : Module R M₁]
  [scalarTower₁ : IsScalarTower R Rf M₁]
  /-- Module over `Rhat`. -/
  M₂ : Type*
  [addCommGroup₂ : AddCommGroup M₂]
  [module₂ : Module Rhat M₂]
  [moduleR₂ : Module R M₂]
  [scalarTower₂ : IsScalarTower R Rhat M₂]
  /-- `f` is regular on `M₂`. -/
  reg₂ : IsSMulRegular M₂ (algebraMap R Rhat f)
  /-- Gluing isomorphism over `Rhat[1/f]`. -/
  φ : (Localization.Away (algebraMap R Rhat f) ⊗[Rf] M₁) ≃ₗ[
        Localization.Away (algebraMap R Rhat f)]
      LocalizedModule (Submonoid.powers (algebraMap R Rhat f)) M₂

attribute [instance] DescentTriple.addCommGroup₁ DescentTriple.module₁
  DescentTriple.moduleR₁ DescentTriple.scalarTower₁
  DescentTriple.addCommGroup₂ DescentTriple.module₂
  DescentTriple.moduleR₂ DescentTriple.scalarTower₂

private lemma one_tmul_smul {R Rhat Rf : Type*} [CommRing R] [CommRing Rhat]
    [Algebra R Rhat] [CommRing Rf] [Algebra R Rf] {f : R}
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rhat (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rf (Localization.Away (algebraMap R Rhat f))]
    {M₁ : Type*} [AddCommGroup M₁] [Module Rf M₁]
    [Module R M₁] [IsScalarTower R Rf M₁] (r : R) (m₁ : M₁) :
    (1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] (r • m₁) =
      algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r) •
        ((1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] m₁) := by
  have halg : algebraMap Rf (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rf r) =
      algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r) := by
    rw [← mul_one (algebraMap Rf (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rf r)),
      ← Algebra.smul_def, IsScalarTower.algebraMap_smul,
      ← IsScalarTower.algebraMap_smul Rhat r (1 : Localization.Away (algebraMap R Rhat f)),
      Algebra.smul_def, mul_one]
  calc (1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] (r • m₁)
      = (1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] (algebraMap R Rf r • m₁) := by
        rw [IsScalarTower.algebraMap_smul]
    _ = (algebraMap Rf (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rf r) * 1) ⊗ₜ[Rf]
          m₁ := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    _ = (algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r) * 1) ⊗ₜ[Rf]
          m₁ := by
        rw [halg]
    _ = algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) (algebraMap R Rhat r) •
          ((1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] m₁) := by
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul',
          IsScalarTower.algebraMap_smul (Localization.Away (algebraMap R Rhat f))]

private lemma isUnit_smul_bijective {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {c : R} (hc : IsUnit c) : Function.Bijective (fun m : M => c • m) := by
  refine ⟨fun _ _ h => hc.smul_left_cancel.mp h, fun m => ⟨(hc.unit⁻¹ : Rˣ) • m, ?_⟩⟩
  dsimp only
  have h1 : c • (hc.unit⁻¹ : Rˣ) • m = (hc.unit : Rˣ) • (hc.unit⁻¹ : Rˣ) • m :=
    congr_arg (· • ((hc.unit⁻¹ : Rˣ) • m)) hc.unit_spec.symm
  rw [h1, smul_smul, mul_inv_cancel, one_smul]

/-- The `R`-module glued from a descent triple `(M₁, M₂, φ)` as the fiber product
`{ (m₁, m₂) ∈ M₁ × M₂ | φ (1 ⊗ m₁) = m₂ / 1 }`. -/
def gluedModule {R Rhat Rf : Type*} [CommRing R] [CommRing Rhat] [Algebra R Rhat]
    [CommRing Rf] [Algebra R Rf]
    {f : R}
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rhat (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rf (Localization.Away (algebraMap R Rhat f))]
    (T : DescentTriple R f Rhat Rf) : Submodule R (T.M₁ × T.M₂) :=
  { carrier := { p | T.φ (1 ⊗ₜ[Rf] p.1) = LocalizedModule.mk p.2 1 }
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, map_add]
      rw [ha, hb, LocalizedModule.mk_add_mk]
      simp
    smul_mem' := by
      intro r p hp
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd]
      rw [one_tmul_smul, map_smul, hp, IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk,
        IsScalarTower.algebraMap_smul] }

/-- The glued `R`-module `gluedModule T` is `f`-regular. -/
theorem gluedModule_isSMulRegular {R Rhat Rf : Type*} [CommRing R] [CommRing Rhat]
    [Algebra R Rhat] [CommRing Rf] [Algebra R Rf]
    {f : R} [IsLocalization.Away f Rf]
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rhat (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rf (Localization.Away (algebraMap R Rhat f))]
    (T : DescentTriple R f Rhat Rf) :
    IsSMulRegular (gluedModule T) f := by
  intro x y hxy
  ext
  · have h1 : algebraMap R Rf f • x.1.1 = algebraMap R Rf f • y.1.1 := by
      simpa [IsScalarTower.algebraMap_smul] using congr_arg (fun z => z.1.1) hxy
    exact (away_isUnit f Rf).smul_left_cancel.mp h1
  · have h2 : algebraMap R Rhat f • x.1.2 = algebraMap R Rhat f • y.1.2 := by
      simpa [IsScalarTower.algebraMap_smul] using congr_arg (fun z => z.1.2) hxy
    exact T.reg₂ h2

private lemma unit_inv_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (u : A) (hu : IsUnit (algebraMap A (Module.End A M) u)) (m : M) :
    u • (((hu.unit⁻¹ : (Module.End A M)ˣ) : Module.End A M) m) = m := by
  calc u • (((hu.unit⁻¹ : (Module.End A M)ˣ) : Module.End A M) m)
      = ((algebraMap A (Module.End A M) u)
          (((hu.unit⁻¹ : (Module.End A M)ˣ) : Module.End A M) m)) := rfl
    _ = ((hu.unit : (Module.End A M)ˣ) : Module.End A M)
          (((hu.unit⁻¹ : (Module.End A M)ˣ) : Module.End A M) m) :=
        congr_arg (fun f : Module.End A M => f _) hu.unit_spec.symm
    _ = m := congr_arg (fun f : Module.End A M => f m) (Units.mul_inv hu.unit)

/-- The canonical map from `(gluedModule T)[1/f]` to `T.M₁` is bijective. -/
theorem gluedModule_away_bijective {R Rhat Rf : Type*} [CommRing R] [CommRing Rhat]
    [Algebra R Rhat] [CommRing Rf] [Algebra R Rf]
    {f : R} [IsLocalization.Away f Rf]
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rhat (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rf (Localization.Away (algebraMap R Rhat f))]
    (T : DescentTriple R f Rhat Rf) :
    let proj : gluedModule T →ₗ[R] T.M₁ :=
      { toFun := fun x => x.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    Function.Bijective (LocalizedModule.lift (Submonoid.powers f) proj
      (fun s => by
        rcases s with ⟨_, k, rfl⟩
        rw [Module.End.isUnit_iff]
        have hu : IsUnit (algebraMap R Rf (f ^ k)) := by
          rw [map_pow]; exact IsUnit.pow k (away_isUnit f Rf)
        have hbi := isUnit_smul_bijective (M := T.M₁) hu
        refine ⟨fun a b hab => hbi.1 (by
          simpa only [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul] using hab),
          fun m => ?_⟩
        obtain ⟨a, ha⟩ := hbi.2 m
        exact ⟨a, by
          simpa only [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul] using ha⟩)) := by
  let proj : gluedModule T →ₗ[R] T.M₁ :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hunit : ∀ s : Submonoid.powers f, IsUnit ((algebraMap R (Module.End R T.M₁)) s.1) := by
    rintro ⟨_, k, rfl⟩
    rw [Module.End.isUnit_iff]
    have hu : IsUnit (algebraMap R Rf (f ^ k)) := by
      rw [map_pow]; exact IsUnit.pow k (away_isUnit f Rf)
    have hbi := isUnit_smul_bijective (M := T.M₁) hu
    refine ⟨fun a b hab => hbi.1 (by
      simpa only [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul] using hab),
      fun m => ?_⟩
    obtain ⟨a, ha⟩ := hbi.2 m
    exact ⟨a, by
      simpa only [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul] using ha⟩
  constructor
  · intro a b hab
    induction a using LocalizedModule.induction_on with | h x sx =>
    induction b using LocalizedModule.induction_on with | h y sy =>
    rw [LocalizedModule.lift_mk, LocalizedModule.lift_mk] at hab
    rcases sx with ⟨_, kx, rfl⟩
    rcases sy with ⟨_, ky, rfl⟩
    have hlx : (f ^ kx) •
        (((hunit ⟨f ^ kx, kx, rfl⟩).unit⁻¹ : (Module.End R T.M₁)ˣ) : Module.End R T.M₁)
          (proj x) = proj x :=
      unit_inv_apply (f ^ kx) (hunit ⟨f ^ kx, kx, rfl⟩) (proj x)
    have hly : (f ^ ky) •
        (((hunit ⟨f ^ ky, ky, rfl⟩).unit⁻¹ : (Module.End R T.M₁)ˣ) : Module.End R T.M₁)
          (proj y) = proj y :=
      unit_inv_apply (f ^ ky) (hunit ⟨f ^ ky, ky, rfl⟩) (proj y)
    have hm1 : (f ^ ky) • x.1.1 = (f ^ kx) • y.1.1 := by
      have h1 := congr_arg (fun z => (f ^ kx) • (f ^ ky) • z) hab
      dsimp only at h1
      rw [smul_comm (f ^ kx) (f ^ ky) _, hlx, hly] at h1
      exact h1
    have hxy_loc : LocalizedModule.mk (S := Submonoid.powers (algebraMap R Rhat f))
          ((f ^ ky • x).1.2) 1 =
        LocalizedModule.mk (S := Submonoid.powers (algebraMap R Rhat f))
          ((f ^ kx • y).1.2) 1 := by
      rw [← (f ^ ky • x).2, ← (f ^ kx • y).2]
      change T.φ (1 ⊗ₜ[Rf] (f ^ ky • x.1.1)) = T.φ (1 ⊗ₜ[Rf] (f ^ kx • y.1.1))
      rw [hm1]
    rw [LocalizedModule.mk_eq] at hxy_loc
    obtain ⟨⟨_, ku, rfl⟩, hu⟩ := hxy_loc
    have hm2 : (f ^ ky • x).1.2 = (f ^ kx • y).1.2 := by
      have hreg_u : IsSMulRegular T.M₂ ((algebraMap R Rhat f) ^ ku) :=
        IsSMulRegular.pow ku T.reg₂
      apply hreg_u
      simpa only [Submonoid.smul_def, one_smul] using hu
    have hsmul_eq : (f ^ ky) • x = (f ^ kx) • y := by
      ext
      · exact hm1
      · exact hm2
    rw [LocalizedModule.mk_eq]
    exact ⟨1, by simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_smul] using hsmul_eq⟩
  · intro m₁
    obtain ⟨m₂, sk, hm2⟩ : ∃ m₂ sk,
        LocalizedModule.mk m₂ sk = T.φ (1 ⊗ₜ[Rf] m₁) := by
      induction (T.φ (1 ⊗ₜ[Rf] m₁)) using LocalizedModule.induction_on with
      | h m₂ sk => exact ⟨m₂, sk, rfl⟩
    rcases sk with ⟨_, k, rfl⟩
    have hmem : (f ^ k • m₁, m₂) ∈ gluedModule T := by
      change T.φ (1 ⊗ₜ[Rf] (f ^ k • m₁)) = LocalizedModule.mk m₂ 1
      rw [one_tmul_smul, map_smul, ← hm2,
        IsScalarTower.algebraMap_smul (Localization.Away (algebraMap R Rhat f)),
        LocalizedModule.smul'_mk]
      rw [LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def, map_pow]⟩
    refine ⟨LocalizedModule.mk ⟨(f ^ k • m₁, m₂), hmem⟩ ⟨f ^ k, k, rfl⟩, ?_⟩
    rw [LocalizedModule.lift_mk]
    have hfk : (f ^ k) •
        ((((hunit ⟨f ^ k, k, rfl⟩).unit⁻¹ : (Module.End R T.M₁)ˣ) : Module.End R T.M₁)
          (proj ⟨(f ^ k • m₁, m₂), hmem⟩)) = f ^ k • m₁ :=
      unit_inv_apply (f ^ k) (hunit ⟨f ^ k, k, rfl⟩) (proj ⟨(f ^ k • m₁, m₂), hmem⟩)
    have hu : IsUnit (algebraMap R Rf (f ^ k)) := by
      rw [map_pow]; exact IsUnit.pow k (away_isUnit f Rf)
    apply hu.smul_left_cancel.mp
    simpa only [proj, IsScalarTower.algebraMap_smul] using hfk

/-- **Beauville-Laszlo mod-`f^n` isomorphism (injectivity)**: `f^n T.M₂ ∩ M = f^n M`,
so the natural map `M / f^n M → T.M₂ / f^n T.M₂` is injective. -/
theorem gluedModule_mod_pow_injective {R Rhat Rf : Type*} [CommRing R] [CommRing Rhat]
    [Algebra R Rhat] [CommRing Rf] [Algebra R Rf]
    {f : R} [IsLocalization.Away f Rf]
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rhat (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rf (Localization.Away (algebraMap R Rhat f))]
    (T : DescentTriple R f Rhat Rf) (n : ℕ)
    (x : gluedModule T) (m₂ : T.M₂)
    (hx : x.1.2 = (algebraMap R Rhat f) ^ n • m₂) :
    ∃ y : gluedModule T, x = f ^ n • y := by
  have hu : IsUnit (algebraMap R Rf (f ^ n)) := by
    rw [map_pow]; exact IsUnit.pow n (away_isUnit f Rf)
  obtain ⟨y₁, hy₁⟩ := (isUnit_smul_bijective (M := T.M₁) hu).2 x.1.1
  have hy₁' : f ^ n • y₁ = x.1.1 := by
    simpa only [IsScalarTower.algebraMap_smul] using hy₁
  have hmem : (y₁, m₂) ∈ gluedModule T := by
    change T.φ (1 ⊗ₜ[Rf] y₁) = LocalizedModule.mk m₂ 1
    have hu_hat : IsUnit (algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
        ((algebraMap R Rhat f) ^ n)) := by
      rw [map_pow]
      exact IsUnit.pow n
        (away_isUnit (algebraMap R Rhat f) (Localization.Away (algebraMap R Rhat f)))
    apply hu_hat.smul_left_cancel.mp
    have hrhs : algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
        ((algebraMap R Rhat f) ^ n) •
          LocalizedModule.mk (S := Submonoid.powers (algebraMap R Rhat f)) m₂ 1 =
        LocalizedModule.mk (S := Submonoid.powers (algebraMap R Rhat f))
          ((algebraMap R Rhat f) ^ n • m₂) 1 := by
      rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk]
      simp
    have hlhs : algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
        ((algebraMap R Rhat f) ^ n) • T.φ (1 ⊗ₜ[Rf] y₁) =
        T.φ (1 ⊗ₜ[Rf] x.1.1) := by
      rw [← hy₁', one_tmul_smul, map_smul]; simp only [map_pow]
    rw [hlhs, hrhs, ← hx, x.2]
  refine ⟨⟨(y₁, m₂), hmem⟩, ?_⟩
  ext
  · exact hy₁'.symm
  · change x.1.2 = f ^ n • m₂
    rw [hx, ← IsScalarTower.algebraMap_smul (R := R) Rhat (f ^ n) m₂, map_pow]

/-- **Beauville-Laszlo mod-`f^n` isomorphism (surjectivity)**: `M → T.M₂ / f^n T.M₂`
is surjective for every `n : ℕ`. -/
theorem gluedModule_mod_pow_surjective {R Rhat Rf : Type*} [CommRing R] [CommRing Rhat]
    [Algebra R Rhat] [CommRing Rf] [Algebra R Rf]
    {f : R} [IsLocalization.Away f Rf]
    [Algebra Rf (Localization.Away (algebraMap R Rhat f))]
    [Algebra R (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rhat (Localization.Away (algebraMap R Rhat f))]
    [IsScalarTower R Rf (Localization.Away (algebraMap R Rhat f))]
    (h : FAdicData R f Rhat) (T : DescentTriple R f Rhat Rf)
    (n : ℕ) (m₂ : T.M₂) :
    ∃ (x : gluedModule T) (z : T.M₂), m₂ = x.1.2 + (algebraMap R Rhat f) ^ n • z := by
  have happrox : ∀ ξ : Localization.Away (algebraMap R Rhat f) ⊗[Rf] T.M₁,
      ∃ (m₁ : T.M₁) (z : T.M₂),
        T.φ ξ - T.φ (1 ⊗ₜ[Rf] m₁) =
          LocalizedModule.mk ((algebraMap R Rhat f) ^ n • z) 1 := by
    intro ξ
    induction ξ using TensorProduct.inductionOn with
    | tmul a m₁' =>
      obtain ⟨k, a₀, ha⟩ := IsLocalization.Away.surj (algebraMap R Rhat f) a
      obtain ⟨z₀, sL, hz₀⟩ : ∃ z₀ sL,
          LocalizedModule.mk z₀ sL = T.φ (1 ⊗ₜ[Rf] m₁') := by
        induction (T.φ (1 ⊗ₜ[Rf] m₁')) using LocalizedModule.induction_on with
        | h z₀ sL => exact ⟨z₀, sL, rfl⟩
      rcases sL with ⟨_, L, rfl⟩
      obtain ⟨r, b, ha₀⟩ := fAdicData_surj_mod_pow h (k + L + n) a₀
      have huk : IsUnit (algebraMap R Rf (f ^ k)) := by
        rw [map_pow]; exact IsUnit.pow k (away_isUnit f Rf)
      obtain ⟨m₁, hm₁⟩ := (isUnit_smul_bijective (M := T.M₁) huk).2 (r • m₁')
      have hm₁' : f ^ k • m₁ = r • m₁' := by
        simpa only [IsScalarTower.algebraMap_smul] using hm₁
      have hdiff_tensor : a ⊗ₜ[Rf] m₁' -
          (1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] m₁ =
          algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
            (b * (algebraMap R Rhat f) ^ L * (algebraMap R Rhat f) ^ n) •
            ((1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] m₁') := by
        have hfk_hat : IsUnit (algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
            ((algebraMap R Rhat f) ^ k)) := by
          rw [map_pow]
          exact IsUnit.pow k
            (away_isUnit (algebraMap R Rhat f) (Localization.Away (algebraMap R Rhat f)))
        apply hfk_hat.smul_left_cancel.mp
        rw [smul_sub]
        have hleft1 : algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
            ((algebraMap R Rhat f) ^ k) • (a ⊗ₜ[Rf] m₁') =
            algebraMap Rhat (Localization.Away (algebraMap R Rhat f)) a₀ ⊗ₜ[Rf] m₁' := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, map_pow, ha]
        have hleft2 : algebraMap Rhat (Localization.Away (algebraMap R Rhat f))
            ((algebraMap R Rhat f) ^ k) •
            ((1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] m₁) =
            (1 : Localization.Away (algebraMap R Rhat f)) ⊗ₜ[Rf] (f ^ k • m₁) := by
          rw [one_tmul_smul]; simp only [map_pow]
        rw [hleft1, hleft2, hm₁', one_tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one, ← TensorProduct.sub_tmul, ← map_sub, smul_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        congr 1
        rw [ha₀, add_sub_cancel_left]
        simp only [map_mul, map_pow, pow_add]
        ring
      refine ⟨m₁, b • z₀, ?_⟩
      rw [← map_sub, hdiff_tensor, map_smul, ← hz₀,
        IsScalarTower.algebraMap_smul (Localization.Away (algebraMap R Rhat f)),
        LocalizedModule.smul'_mk]
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, smul_smul]
      congr 1
      ring
    | add ξ₁ ξ₂ ih₁ ih₂ =>
      obtain ⟨m₁₁, z₁, h₁⟩ := ih₁
      obtain ⟨m₁₂, z₂, h₂⟩ := ih₂
      refine ⟨m₁₁ + m₁₂, z₁ + z₂, ?_⟩
      calc T.φ (ξ₁ + ξ₂) - T.φ (1 ⊗ₜ[Rf] (m₁₁ + m₁₂))
          = (T.φ ξ₁ - T.φ (1 ⊗ₜ[Rf] m₁₁)) +
            (T.φ ξ₂ - T.φ (1 ⊗ₜ[Rf] m₁₂)) := by
              rw [map_add, TensorProduct.tmul_add, map_add]
              abel
        _ = LocalizedModule.mk ((algebraMap R Rhat f) ^ n • z₁) 1 +
            LocalizedModule.mk ((algebraMap R Rhat f) ^ n • z₂) 1 := by rw [h₁, h₂]
        _ = LocalizedModule.mk ((algebraMap R Rhat f) ^ n • (z₁ + z₂)) 1 := by
            rw [LocalizedModule.mk_add_mk, smul_add]
            simp
  obtain ⟨m₁, z, hz⟩ := happrox (T.φ.symm (LocalizedModule.mk m₂ 1))
  rw [LinearEquiv.apply_symm_apply] at hz
  have hm2_loc : T.φ (1 ⊗ₜ[Rf] m₁) =
      LocalizedModule.mk (m₂ - (algebraMap R Rhat f) ^ n • z) 1 := by
    have hsub : T.φ (1 ⊗ₜ[Rf] m₁) =
        LocalizedModule.mk m₂ 1 - LocalizedModule.mk ((algebraMap R Rhat f) ^ n • z) 1 := by
      rw [← hz]; abel
    rw [hsub]
    exact ((LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R Rhat f)) T.M₂).map_sub
      m₂ ((algebraMap R Rhat f) ^ n • z)).symm
  exact ⟨⟨(m₁, m₂ - (algebraMap R Rhat f) ^ n • z), hm2_loc⟩, z, by simp⟩

end BeauvilleLaszlo

end
