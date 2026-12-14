module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Linarith

/-!
# Atiyah-Singer Index Theorem (Fredholm Index & 1D Toeplitz Index)

We formalize the Fredholm index for linear operators and the 1D Toeplitz index
theorem on `ℓ²(ℕ)`:
1. **Fredholm linear maps (`IsFredholm`, `fredholmIndex`)**:
   - `IsFredholm T`: finite-dimensional kernel and cokernel.
   - `fredholmIndex T = finrank (ker T) - finrank (W ⧸ range T)`.
   - `fredholmIndex_comp`: logarithmic additivity `ind (S ∘ T) = ind S + ind T`.
   - `fredholmIndex_add_finiteRank`: invariance under finite-rank perturbations
     `ind (T + F) = ind T`.
2. **1D Toeplitz index theorem on `ℓ²(ℕ)`**:
   - Forward shift `S` (`ind(S^k) = -k`) and backward shift `S*` (`ind((S*)^k) = k`).
   - Linear factors `S - a • 1`: `ind(S - a • 1) = -1` if `‖a‖ < 1`, and `0` if `‖a‖ > 1`.
   - `toeplitz_index_theorem`: for a factored Laurent symbol
     `f(z) = c z^m ∏_i (z - a_i)` with `c ≠ 0` and `‖a_i‖ ≠ 1`,
     `ind(T_f) = -wind(f) = -(m + #{i | ‖a_i‖ < 1})`.
-/

@[expose] public section

namespace FredholmToeplitzIndex

section AlgebraicFredholm

variable {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- A linear map `T : V →ₗ[k] W` is Fredholm if both its kernel and cokernel
`W ⧸ LinearMap.range T` are finite-dimensional. -/
def IsFredholm (T : V →ₗ[k] W) : Prop :=
  Module.Finite k (LinearMap.ker T) ∧ Module.Finite k (W ⧸ LinearMap.range T)

/-- The Fredholm index `ind T = dim (ker T) - dim (coker T)`. -/
noncomputable def fredholmIndex (T : V →ₗ[k] W) : ℤ :=
  (Module.finrank k (LinearMap.ker T) : ℤ) -
    (Module.finrank k (W ⧸ LinearMap.range T) : ℤ)

theorem isFredholm_of_bijective {T : V →ₗ[k] W} (hT : Function.Bijective T) :
    IsFredholm T := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.ker_eq_bot.mpr hT.1]
    infer_instance
  · rw [LinearMap.range_eq_top.mpr hT.2]
    infer_instance

private theorem finite_of_submodule_quotient {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (N : Submodule k M) [hN : Module.Finite k N] [hQ : Module.Finite k (M ⧸ N)] :
    Module.Finite k M := by
  refine ⟨?_⟩
  have h1 : ((⊤ : Submodule k M).map N.mkQ).FG := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective N)]
    exact hQ.fg_top
  have h2 : ((⊤ : Submodule k M) ⊓ LinearMap.ker N.mkQ).FG := by
    rw [top_inf_eq, Submodule.ker_mkQ]
    simpa [Submodule.map_top] using hN.fg_top.map N.subtype
  exact Submodule.fg_of_fg_map_of_fg_inf_ker N.mkQ h1 h2

private theorem finite_le_submodule {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {N P : Submodule k M} (h : N ≤ P) [hP : Module.Finite k P] :
    Module.Finite k N :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem fredholmIndex_of_bijective {T : V →ₗ[k] W} (hT : Function.Bijective T) :
    fredholmIndex T = 0 := by
  have h1 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hT.1
  have h2 : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hT.2
  have : Subsingleton ↥(LinearMap.ker T) := by rw [h1]; infer_instance
  have : Subsingleton (W ⧸ LinearMap.range T) := by
    rw [h2]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [fredholmIndex, Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  rfl

/-- **Logarithmic additivity of the Fredholm index**:
if `T : V →ₗ[k] W` and `S : W →ₗ[k] U` are Fredholm, then `S ∘ₗ T` is Fredholm
and `ind (S ∘ₗ T) = ind S + ind T`. -/
theorem fredholm_comp {S : W →ₗ[k] U} {T : V →ₗ[k] W}
    (hS : IsFredholm S) (hT : IsFredholm T) :
    IsFredholm (S.comp T) ∧ fredholmIndex (S.comp T) = fredholmIndex S + fredholmIndex T := by
  have : Module.Finite k (LinearMap.ker T) := hT.1
  have : Module.Finite k (W ⧸ LinearMap.range T) := hT.2
  have : Module.Finite k (LinearMap.ker S) := hS.1
  have : Module.Finite k (U ⧸ LinearMap.range S) := hS.2
  -- 1. `ker (S ∘ T) / ker T ≃ ker S ⊓ range T`
  let φ : ↥(LinearMap.ker (S.comp T)) →ₗ[k] ↥(LinearMap.ker S ⊓ LinearMap.range T) :=
    { toFun := fun x => ⟨T x.1, LinearMap.mem_ker.mp x.2, x.1, rfl⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hwS, ⟨v, rfl⟩⟩
    refine ⟨⟨v, ?_⟩, rfl⟩
    simpa [LinearMap.mem_ker] using hwS
  have hφ_ker : LinearMap.ker φ = (LinearMap.ker T).comap (LinearMap.ker (S.comp T)).subtype := by
    ext ⟨v, hv⟩
    simp [φ, LinearMap.mem_ker, Subtype.ext_iff]
  have hker_iso : (↥(LinearMap.ker (S.comp T)) ⧸ LinearMap.ker φ) ≃ₗ[k]
      ↥(LinearMap.ker S ⊓ LinearMap.range T) :=
    LinearMap.quotKerEquivOfSurjective φ hφ_surj
  have hkerT_iso : ↥(LinearMap.ker φ) ≃ₗ[k] ↥(LinearMap.ker T) := by
    rw [hφ_ker]
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, by simp [LinearMap.mem_ker]⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hfin_inf : Module.Finite k ↥(LinearMap.ker S ⊓ LinearMap.range T) :=
    finite_le_submodule (inf_le_left : LinearMap.ker S ⊓ LinearMap.range T ≤ LinearMap.ker S)
  have hfin_ker_comp : Module.Finite k ↥(LinearMap.ker (S.comp T)) := by
    have : Module.Finite k ↥(LinearMap.ker φ) := Module.Finite.equiv hkerT_iso.symm
    have : Module.Finite k (↥(LinearMap.ker (S.comp T)) ⧸ LinearMap.ker φ) :=
      Module.Finite.equiv hker_iso.symm
    exact finite_of_submodule_quotient (LinearMap.ker φ)
  have hdim_ker : Module.finrank k ↥(LinearMap.ker (S.comp T)) =
      Module.finrank k ↥(LinearMap.ker S ⊓ LinearMap.range T) +
        Module.finrank k ↥(LinearMap.ker T) := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [hker_iso.finrank_eq, hkerT_iso.finrank_eq] at h1
    exact h1.symm
  -- 2. `(ker S ⊔ range T) / range T ≃ ker S / (ker S ⊓ range T)`
  let ψ : ↥(LinearMap.ker S) →ₗ[k] (W ⧸ LinearMap.range T) :=
    (LinearMap.range T).mkQ.comp (LinearMap.ker S).subtype
  have hψ_ker : LinearMap.ker ψ = (LinearMap.ker S ⊓ LinearMap.range T).comap (LinearMap.ker S).subtype := by
    ext ⟨w, hw⟩
    simp [ψ, LinearMap.mem_ker]
  have hψ_range : LinearMap.range ψ = (LinearMap.ker S ⊔ LinearMap.range T).map (LinearMap.range T).mkQ := by
    ext q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mem_sup, ψ,
      LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply]
    constructor
    · rintro ⟨⟨x, hx⟩, hxw⟩
      exact ⟨x, ⟨x, hx, 0, ⟨0, map_zero T⟩, add_zero x⟩, hxw⟩
    · rintro ⟨z, ⟨x, hx, t, ht, rfl⟩, hzw⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      rw [← hzw, Submodule.Quotient.eq]
      have hsub : x - (x + t) = -t := by rw [sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub]
      exact Submodule.neg_mem _ ht
  have hdim_S : Module.finrank k ↥(LinearMap.range ψ) +
      Module.finrank k ↥(LinearMap.ker S ⊓ LinearMap.range T) =
      Module.finrank k ↥(LinearMap.ker S) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have hker_inf_iso : ↥(LinearMap.ker ψ) ≃ₗ[k] ↥(LinearMap.ker S ⊓ LinearMap.range T) := by
      rw [hψ_ker]
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    rw [hker_inf_iso.finrank_eq] at h1
    exact h1
  -- 3. `(W / range T) / range ψ ≃ range S / range (S ∘ T)`
  let π : (W ⧸ LinearMap.range T) →ₗ[k] (U ⧸ LinearMap.range (S.comp T)) :=
    Submodule.liftQ (LinearMap.range T) ((LinearMap.range (S.comp T)).mkQ.comp S) (by
      intro w hw
      obtain ⟨v, rfl⟩ := hw
      simp [LinearMap.mem_ker])
  have hπ_ker : LinearMap.ker π = LinearMap.range ψ := by
    ext q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, π, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
      ψ, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨⟨w - T v, ?_⟩, ?_⟩
      · simp only [LinearMap.mem_ker, map_sub, hv, sub_self]
      · rw [Submodule.Quotient.eq]
        have hsub : w - T v - w = -T v := by rw [sub_sub_cancel_left]
        rw [hsub]
        exact Submodule.neg_mem _ ⟨v, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxw⟩
      rw [Submodule.Quotient.eq] at hxw
      obtain ⟨v, hv⟩ := hxw
      refine ⟨-v, ?_⟩
      have heq : T (-v) = w - x := by
        rw [map_neg, hv]
        rw [neg_sub]
      rw [map_neg, ← map_neg T v, heq, map_sub]
      have hx0 : S x = 0 := hx
      rw [hx0, sub_zero]
  have hπ_range : LinearMap.range π = (LinearMap.range S).map (LinearMap.range (S.comp T)).mkQ := by
    ext q
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_range, Submodule.mem_map, π, Submodule.mkQ_apply]
    constructor
    · rintro ⟨q', hq'⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      exact ⟨S w, ⟨w, rfl⟩, hq'⟩
    · rintro ⟨_, ⟨w, rfl⟩, hw⟩
      exact ⟨Submodule.Quotient.mk w, hw⟩
  have hdim_W : Module.finrank k ↥(LinearMap.range π) +
      Module.finrank k ↥(LinearMap.range ψ) =
      Module.finrank k (W ⧸ LinearMap.range T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [hπ_ker] at h1
    exact h1
  -- 4. `(U / range (S ∘ T)) / range π ≃ U / range S`
  let ρ : (U ⧸ LinearMap.range (S.comp T)) →ₗ[k] (U ⧸ LinearMap.range S) :=
    Submodule.mapQ (LinearMap.range (S.comp T)) (LinearMap.range S) LinearMap.id (by
      rintro u ⟨v, rfl⟩
      exact ⟨T v, rfl⟩)
  have hρ_surj : Function.Surjective ρ := by
    intro q
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk u, rfl⟩
  have hρ_ker : LinearMap.ker ρ = LinearMap.range π := by
    ext q
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [hπ_range]
    simp only [LinearMap.mem_ker, ρ, Submodule.mapQ_apply, LinearMap.id_coe, id_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_map, LinearMap.mem_range, Submodule.mkQ_apply]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨S w, ⟨w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, hu⟩
      rw [Submodule.Quotient.eq] at hu
      obtain ⟨v, hv⟩ := hu
      refine ⟨w - T v, ?_⟩
      rw [map_sub]
      change S (T v) = S w - u at hv
      rw [hv, sub_sub_cancel]
  have hfin_range_π : Module.Finite k ↥(LinearMap.range π) :=
    Module.Finite.range π
  have hfin_coker_comp : Module.Finite k (U ⧸ LinearMap.range (S.comp T)) := by
    have : Module.Finite k ↥(LinearMap.ker ρ) := by rw [hρ_ker]; exact hfin_range_π
    have : Module.Finite k ((U ⧸ LinearMap.range (S.comp T)) ⧸ LinearMap.ker ρ) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective ρ hρ_surj).symm
    exact finite_of_submodule_quotient (LinearMap.ker ρ)
  have hdim_U : Module.finrank k (U ⧸ LinearMap.range S) +
      Module.finrank k ↥(LinearMap.range π) =
      Module.finrank k (U ⧸ LinearMap.range (S.comp T)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    rw [LinearMap.range_eq_top.mpr hρ_surj, finrank_top, hρ_ker] at h1
    exact h1
  refine ⟨⟨hfin_ker_comp, hfin_coker_comp⟩, ?_⟩
  simp only [fredholmIndex]
  omega

/-- **Invariance of the Fredholm index under finite-rank perturbations**:
if `T : V →ₗ[k] W` is Fredholm and `F : V →ₗ[k] W` has finite rank, then
`T + F` is Fredholm and `ind (T + F) = ind T`. -/
theorem fredholm_add_finiteRank {T F : V →ₗ[k] W}
    (hT : IsFredholm T) (hF : Module.Finite k (LinearMap.range F)) :
    IsFredholm (T + F) ∧ fredholmIndex (T + F) = fredholmIndex T := by
  let K := LinearMap.ker F
  let ι : ↥K →ₗ[k] V := K.subtype
  have hVK_iso : (V ⧸ K) ≃ₗ[k] ↥(LinearMap.range F) := F.quotKerEquivRange
  have hfin_VK : Module.Finite k (V ⧸ K) := Module.Finite.equiv hVK_iso.symm
  have hι_fred : IsFredholm ι := by
    refine ⟨?_, ?_⟩
    · rw [LinearMap.ker_eq_bot.mpr Subtype.coe_injective]; infer_instance
    · rw [Submodule.range_subtype]; exact hfin_VK
  have hcomp_eq : (T + F).comp ι = T.comp ι := by
    ext ⟨v, hv⟩
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ι, Submodule.coe_subtype]
    have hFv : F v = 0 := hv
    rw [hFv, add_zero]
  have hcomp_fred : IsFredholm ((T + F).comp ι) ∧
      fredholmIndex ((T + F).comp ι) = fredholmIndex T + fredholmIndex ι := by
    rw [hcomp_eq]
    exact fredholm_comp hT hι_fred
  have hTF_fred : IsFredholm (T + F) := by
    have : Module.Finite k ↥(LinearMap.ker ((T + F).comp ι)) := hcomp_fred.1.1
    have : Module.Finite k (W ⧸ LinearMap.range ((T + F).comp ι)) := hcomp_fred.1.2
    refine ⟨?_, ?_⟩
    · -- `ker (T + F) ∩ K = ker ((T + F) ∘ ι)` and `ker (T + F) / (ker (T + F) ∩ K) ↪ V / K`
      let π : ↥(LinearMap.ker (T + F)) →ₗ[k] (V ⧸ K) :=
        K.mkQ.comp (LinearMap.ker (T + F)).subtype
      have hπ_ker : ↥(LinearMap.ker π) ≃ₗ[k] ↥(LinearMap.ker ((T + F).comp ι)) :=
        { toFun := fun x => ⟨⟨x.1.1, (Submodule.Quotient.mk_eq_zero K).mp (LinearMap.mem_ker.mp x.2)⟩, by
              have hx : (T + F) x.1.1 = 0 := LinearMap.mem_ker.mp x.1.2
              rw [LinearMap.mem_ker, LinearMap.comp_apply]
              exact hx⟩
          invFun := fun x => ⟨⟨x.1.1, by
              have hx : ((T + F).comp ι) x.1 = 0 := LinearMap.mem_ker.mp x.2
              exact LinearMap.mem_ker.mpr hx⟩, by
              have hxK : x.1.1 ∈ K := x.1.2
              simp [π, LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero K).mpr hxK]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hfin_ker : Module.Finite k ↥(LinearMap.ker π) := Module.Finite.equiv hπ_ker.symm
      have hfin_range : Module.Finite k ↥(LinearMap.range π) :=
        finite_le_submodule (le_top : LinearMap.range π ≤ ⊤)
      have hfin_q : Module.Finite k (↥(LinearMap.ker (T + F)) ⧸ LinearMap.ker π) :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange π).symm
      exact finite_of_submodule_quotient (LinearMap.ker π)
    · -- `W / range (T + F)` is a quotient of `W / range ((T + F) ∘ ι)`
      let ρ : (W ⧸ LinearMap.range ((T + F).comp ι)) →ₗ[k] (W ⧸ LinearMap.range (T + F)) :=
        Submodule.mapQ _ _ LinearMap.id (by
          rintro w ⟨x, rfl⟩
          exact ⟨x.1, rfl⟩)
      have hρ_surj : Function.Surjective ρ := by
        intro q
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨Submodule.Quotient.mk w, rfl⟩
      exact Module.Finite.of_surjective ρ hρ_surj
  have hcomp_add := (fredholm_comp hTF_fred hι_fred).2
  rw [hcomp_fred.2] at hcomp_add
  exact ⟨hTF_fred, by omega⟩

end AlgebraicFredholm

section ToeplitzOnL2

/-- The Hilbert sequence space `ℓ²(ℕ)` over `ℂ`. -/
abbrev L2Seq : Type := lp (fun _ : ℕ => ℂ) 2

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num
lemma two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

def shiftFun (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

def shiftStarFun (x : ℕ → ℂ) : ℕ → ℂ :=
  fun n => x (n + 1)

theorem memℓp_shiftFun {x : L2Seq} : Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hx := (memℓp_gen_iff two_toReal_pos).mp x.2
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using hx

theorem memℓp_shiftStarFun {x : L2Seq} : Memℓp (shiftStarFun x) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hx := (memℓp_gen_iff two_toReal_pos).mp x.2
  exact (summable_nat_add_iff 1).mpr hx

/-- Forward shift `S` on `ℓ²(ℕ)`: `(S x)_0 = 0`, `(S x)_{n+1} = x_n`. -/
noncomputable def shiftL : L2Seq →L[ℂ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨shiftFun x, memℓp_shiftFun⟩
      map_add' := fun x y => by
        ext n
        change shiftFun (x + y) n = shiftFun x n + shiftFun y n
        cases n <;> simp [shiftFun]
      map_smul' := fun c x => by
        ext n
        change shiftFun (c • x) n = c • shiftFun x n
        cases n <;> simp [shiftFun] }
    1
    (fun x => by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      have hs := (memℓp_gen_iff two_toReal_pos).mp (memℓp_shiftFun (x := x))
      have htsum : ∑' n : ℕ, ‖shiftFun x n‖ ^ (2 : ENNReal).toReal =
          ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal := by
        rw [Summable.tsum_eq_zero_add hs]
        simp [shiftFun]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [htsum])

/-- Backward shift `S*` on `ℓ²(ℕ)`: `(S* x)_n = x_{n+1}`. -/
noncomputable def shiftStarL : L2Seq →L[ℂ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨shiftStarFun x, memℓp_shiftStarFun⟩
      map_add' := fun x y => by
        ext n
        change shiftStarFun (x + y) n = shiftStarFun x n + shiftStarFun y n
        simp [shiftStarFun]
      map_smul' := fun c x => by
        ext n
        change shiftStarFun (c • x) n = c • shiftStarFun x n
        simp [shiftStarFun] }
    1
    (fun x => by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      have hx := (memℓp_gen_iff two_toReal_pos).mp x.2
      have hle : ∑' n : ℕ, ‖shiftStarFun x n‖ ^ (2 : ENNReal).toReal ≤
          ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal := by
        have hsplit := Summable.tsum_eq_zero_add hx
        have h0 : 0 ≤ ‖x 0‖ ^ (2 : ENNReal).toReal := by positivity
        dsimp only [shiftStarFun]
        linarith
      exact Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hle (by positivity))

theorem norm_shiftL_le : ‖shiftL‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_shiftStarL_le : ‖shiftStarL‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem shiftStarL_comp_shiftL : shiftStarL.comp shiftL = ContinuousLinearMap.id ℂ L2Seq := by
  ext x n
  simp [shiftStarL, shiftL, shiftStarFun, shiftFun]

private def evalZeroLM : L2Seq →ₗ[ℂ] ℂ :=
  { toFun := fun x => x 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem evalZeroLM_apply (x : L2Seq) : evalZeroLM x = x 0 := rfl

/-- `shiftL` is Fredholm of index `-1`. -/
theorem fredholm_shiftL :
    IsFredholm shiftL.toLinearMap ∧ fredholmIndex shiftL.toLinearMap = -1 := by
  have hinj : Function.Injective shiftL.toLinearMap := by
    intro x y hxy
    have h := congrArg shiftStarL hxy
    have hx : shiftStarL (shiftL x) = x := congrArg (fun f : L2Seq →L[ℂ] L2Seq => f x) shiftStarL_comp_shiftL
    have hy : shiftStarL (shiftL y) = y := congrArg (fun f : L2Seq →L[ℂ] L2Seq => f y) shiftStarL_comp_shiftL
    simpa [hx, hy] using h
  have hker : LinearMap.ker shiftL.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrange : LinearMap.range shiftL.toLinearMap = LinearMap.ker evalZeroLM := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker, evalZeroLM_apply]
    constructor
    · rintro ⟨y, rfl⟩
      simp [shiftL, shiftFun]
    · intro hx0
      refine ⟨shiftStarL x, ?_⟩
      ext n
      cases n with
      | zero => simp [shiftL, shiftFun, hx0]
      | succ n => simp [shiftL, shiftStarL, shiftFun, shiftStarFun]
  have hsurj : Function.Surjective evalZeroLM := by
    intro c
    refine ⟨lp.single 2 0 c, ?_⟩
    simp [evalZeroLM_apply]
  have hcoker_iso : (L2Seq ⧸ LinearMap.range shiftL.toLinearMap) ≃ₗ[ℂ] ℂ := by
    rw [hrange]
    exact LinearMap.quotKerEquivOfSurjective evalZeroLM hsurj
  have hfin_ker : Module.Finite ℂ (LinearMap.ker shiftL.toLinearMap) := by
    rw [hker]; infer_instance
  have hfin_coker : Module.Finite ℂ (L2Seq ⧸ LinearMap.range shiftL.toLinearMap) :=
    Module.Finite.equiv hcoker_iso.symm
  refine ⟨⟨hfin_ker, hfin_coker⟩, ?_⟩
  have : Subsingleton ↥(LinearMap.ker shiftL.toLinearMap) := by
    rw [hker]; infer_instance
  rw [fredholmIndex, Module.finrank_zero_of_subsingleton, hcoker_iso.finrank_eq,
    Module.finrank_self]
  norm_num

/-- `shiftStarL` is Fredholm of index `1`. -/
theorem fredholm_shiftStarL :
    IsFredholm shiftStarL.toLinearMap ∧ fredholmIndex shiftStarL.toLinearMap = 1 := by
  have hsurj : Function.Surjective shiftStarL.toLinearMap := by
    intro y
    refine ⟨shiftL y, ?_⟩
    exact congrArg (fun f : L2Seq →L[ℂ] L2Seq => f y) shiftStarL_comp_shiftL
  have hrange : LinearMap.range shiftStarL.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hker_iso : ↥(LinearMap.ker shiftStarL.toLinearMap) ≃ₗ[ℂ] ℂ :=
    { toFun := fun x => x.1 0
      invFun := fun c => ⟨lp.single 2 0 c, by
        rw [LinearMap.mem_ker]
        ext n
        simp [shiftStarL, shiftStarFun, lp.single_apply]⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext n
        cases n with
        | zero => simp [lp.single_apply]
        | succ n =>
          have hxn := congrArg (fun z : L2Seq => z n) (LinearMap.mem_ker.mp hx)
          simpa [shiftStarL, shiftStarFun, lp.single_apply] using hxn.symm
      right_inv := fun c => by simp [lp.single_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_ker : Module.Finite ℂ (LinearMap.ker shiftStarL.toLinearMap) :=
    Module.Finite.equiv hker_iso.symm
  have hfin_coker : Module.Finite ℂ (L2Seq ⧸ LinearMap.range shiftStarL.toLinearMap) := by
    rw [hrange]; infer_instance
  refine ⟨⟨hfin_ker, hfin_coker⟩, ?_⟩
  have hsub_coker : Subsingleton (L2Seq ⧸ LinearMap.range shiftStarL.toLinearMap) := by
    rw [hrange]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  simp only [fredholmIndex, hker_iso.finrank_eq, Module.finrank_self,
    Module.finrank_zero_of_subsingleton]
  norm_num

/-- **Shift power index**: `ind(S^k) = -k` for all `k : ℕ`. -/
theorem fredholm_shiftL_pow (k : ℕ) :
    IsFredholm (shiftL ^ k).toLinearMap ∧ fredholmIndex (shiftL ^ k).toLinearMap = -(k : ℤ) := by
  induction k with
  | zero =>
    simpa [pow_zero] using ⟨isFredholm_of_bijective Function.bijective_id,
      fredholmIndex_of_bijective Function.bijective_id⟩
  | succ k ih =>
    rw [pow_succ']
    have hcomp := fredholm_comp fredholm_shiftL.1 ih.1
    change IsFredholm (shiftL.toLinearMap.comp (shiftL ^ k).toLinearMap) ∧
      fredholmIndex (shiftL.toLinearMap.comp (shiftL ^ k).toLinearMap) = -((k + 1 : ℕ) : ℤ)
    refine ⟨hcomp.1, ?_⟩
    rw [hcomp.2, fredholm_shiftL.2, ih.2]
    push_cast; ring

/-- **Backward shift power index**: `ind((S*)^k) = k` for all `k : ℕ`. -/
theorem fredholm_shiftStarL_pow (k : ℕ) :
    IsFredholm (shiftStarL ^ k).toLinearMap ∧ fredholmIndex (shiftStarL ^ k).toLinearMap = (k : ℤ) := by
  induction k with
  | zero =>
    simpa [pow_zero] using ⟨isFredholm_of_bijective Function.bijective_id,
      fredholmIndex_of_bijective Function.bijective_id⟩
  | succ k ih =>
    rw [pow_succ']
    have hcomp := fredholm_comp fredholm_shiftStarL.1 ih.1
    change IsFredholm (shiftStarL.toLinearMap.comp (shiftStarL ^ k).toLinearMap) ∧
      fredholmIndex (shiftStarL.toLinearMap.comp (shiftStarL ^ k).toLinearMap) = ((k + 1 : ℕ) : ℤ)
    refine ⟨hcomp.1, ?_⟩
    rw [hcomp.2, fredholm_shiftStarL.2, ih.2]
    push_cast; ring

/-- Fredholm index of a linear factor `S - a • 1` on `ℓ²(ℕ)`:
`-1` when `‖a‖ < 1`, and `0` when `1 < ‖a‖`. -/
theorem fredholm_shiftL_sub_smul {a : ℂ} (ha : ‖a‖ ≠ 1) :
    IsFredholm (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).toLinearMap ∧
      fredholmIndex (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).toLinearMap =
        if ‖a‖ < 1 then -1 else 0 := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hnorm : ‖a • shiftStarL‖ < 1 := by
      calc ‖a • shiftStarL‖ = ‖a‖ * ‖shiftStarL‖ := norm_smul a shiftStarL
        _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left norm_shiftStarL_le (norm_nonneg a)
        _ < 1 := by linarith
    let u := Units.oneSub (a • shiftStarL) hnorm
    have hbij : Function.Bijective (1 - a • shiftStarL : L2Seq →L[ℂ] L2Seq) := by
      have hu : (1 - a • shiftStarL : L2Seq →L[ℂ] L2Seq) = (u : L2Seq →L[ℂ] L2Seq) := rfl
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · have hx : ((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq)
            ((u : L2Seq →L[ℂ] L2Seq) x) = x := by
          change ((u⁻¹ * u : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) x = x
          simp
        have hy : ((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq)
            ((u : L2Seq →L[ℂ] L2Seq) y) = y := by
          change ((u⁻¹ * u : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) y = y
          simp
        rw [← hx, ← hy, ← hu]
        exact congrArg ((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) hxy
      · refine ⟨((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) y, ?_⟩
        change ((u * u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) y = y
        simp
    have hfac : shiftL - a • ContinuousLinearMap.id ℂ L2Seq =
        (1 - a • shiftStarL).comp shiftL := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.smul_comp, shiftStarL_comp_shiftL]
    rw [hfac]
    have h1 := isFredholm_of_bijective hbij
    have hi1 := fredholmIndex_of_bijective hbij
    have hcomp := fredholm_comp h1 fredholm_shiftL.1
    change IsFredholm ((1 - a • shiftStarL).toLinearMap.comp shiftL.toLinearMap) ∧
      fredholmIndex ((1 - a • shiftStarL).toLinearMap.comp shiftL.toLinearMap) = -1
    refine ⟨hcomp.1, ?_⟩
    rw [hcomp.2, hi1, fredholm_shiftL.2, zero_add]
  · have hnot : ¬ ‖a‖ < 1 := not_lt.mpr hgt.le
    simp only [hnot, ↓reduceIte]
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hgt; linarith
    have hnorm : ‖a⁻¹ • shiftL‖ < 1 := by
      calc ‖a⁻¹ • shiftL‖ = ‖a⁻¹‖ * ‖shiftL‖ := norm_smul a⁻¹ shiftL
        _ ≤ ‖a‖⁻¹ * 1 := by
            rw [norm_inv]
            exact mul_le_mul_of_nonneg_left norm_shiftL_le (inv_nonneg.mpr (norm_nonneg a))
        _ < 1 := by
            rw [mul_one]
            exact inv_lt_one_of_one_lt₀ hgt
    let u := Units.oneSub (a⁻¹ • shiftL) hnorm
    have hbij_u : Function.Bijective (1 - a⁻¹ • shiftL : L2Seq →L[ℂ] L2Seq) := by
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · have hx : ((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq)
            ((u : L2Seq →L[ℂ] L2Seq) x) = x := by
          change ((u⁻¹ * u : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) x = x; simp
        have hy : ((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq)
            ((u : L2Seq →L[ℂ] L2Seq) y) = y := by
          change ((u⁻¹ * u : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) y = y; simp
        rw [← hx, ← hy]
        exact congrArg ((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) hxy
      · refine ⟨((u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) y, ?_⟩
        change ((u * u⁻¹ : (L2Seq →L[ℂ] L2Seq)ˣ) : L2Seq →L[ℂ] L2Seq) y = y; simp
    have hfac : shiftL - a • ContinuousLinearMap.id ℂ L2Seq =
        (-a) • (1 - a⁻¹ • shiftL) := by
      ext x n
      change shiftL x n - a * x n = (-a) * (x n - a⁻¹ * shiftL x n)
      have ha_cancel : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
      calc shiftL x n - a * x n
          = (-a) * x n + (a * a⁻¹) * shiftL x n := by rw [ha_cancel]; ring
        _ = (-a) * (x n - a⁻¹ * shiftL x n) := by ring
    rw [hfac]
    have hbij : Function.Bijective ((-a) • (1 - a⁻¹ • shiftL) : L2Seq →L[ℂ] L2Seq) := by
      have hsmul : Function.Bijective (fun x : L2Seq => (-a) • x) :=
        ⟨fun x y h => by simpa [ha0] using congrArg ((-a)⁻¹ • ·) h,
         fun y => ⟨(-a)⁻¹ • y, by simp [smul_smul, ha0]⟩⟩
      exact hsmul.comp hbij_u
    exact ⟨isFredholm_of_bijective hbij, fredholmIndex_of_bijective hbij⟩

/-- Shift power `T_{z^m}` on `ℓ²(ℕ)`: `S^m` for `m ≥ 0` and `(S*)^{-m}` for `m < 0`. -/
noncomputable def shiftPow (m : ℤ) : L2Seq →L[ℂ] L2Seq :=
  if 0 ≤ m then shiftL ^ m.toNat else shiftStarL ^ (-m).toNat

theorem fredholm_shiftPow (m : ℤ) :
    IsFredholm (shiftPow m).toLinearMap ∧ fredholmIndex (shiftPow m).toLinearMap = -m := by
  dsimp only [shiftPow]
  split_ifs with hm
  · have h := fredholm_shiftL_pow m.toNat
    refine ⟨h.1, ?_⟩
    rw [h.2, Int.toNat_of_nonneg hm]
  · have h := fredholm_shiftStarL_pow (-m).toNat
    refine ⟨h.1, ?_⟩
    rw [h.2, Int.toNat_of_nonneg (by omega)]

/-- Factored Toeplitz operator `T_f` on `ℓ²(ℕ)` for the Laurent symbol
`f(z) = c * z^m * ∏_{i ∈ as} (z - a_i)`. -/
noncomputable def toeplitzFactored (c : ℂ) (m : ℤ) (as : List ℂ) : L2Seq →L[ℂ] L2Seq :=
  c • ((shiftPow m).comp (as.foldr (fun a T => (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).comp T)
    (ContinuousLinearMap.id ℂ L2Seq)))

/-- **1D Toeplitz Index Theorem**:
For a factored Laurent symbol `f(z) = c * z^m * ∏_{a ∈ as} (z - a)` with `c ≠ 0` and
`∀ a ∈ as, ‖a‖ ≠ 1`, the Toeplitz operator `T_f` on `ℓ²(ℕ)` is Fredholm and its
Fredholm index equals minus the winding number:
`ind(T_f) = -(m + #{a ∈ as | ‖a‖ < 1})`. -/
theorem toeplitz_index_theorem (c : ℂ) (hc : c ≠ 0) (m : ℤ) (as : List ℂ)
    (has : ∀ a ∈ as, ‖a‖ ≠ 1) :
    IsFredholm (toeplitzFactored c m as).toLinearMap ∧
      fredholmIndex (toeplitzFactored c m as).toLinearMap =
        -(m + ((as.filter (fun a => decide (‖a‖ < 1))).length : ℤ)) := by
  have hprod : ∀ (l : List ℂ), (∀ a ∈ l, ‖a‖ ≠ 1) →
      IsFredholm (l.foldr (fun a T => (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).comp T)
        (ContinuousLinearMap.id ℂ L2Seq)).toLinearMap ∧
      fredholmIndex (l.foldr (fun a T => (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).comp T)
        (ContinuousLinearMap.id ℂ L2Seq)).toLinearMap =
        -((l.filter (fun a => decide (‖a‖ < 1))).length : ℤ) := by
    intro l hl
    induction l with
    | nil =>
      simpa using ⟨isFredholm_of_bijective Function.bijective_id,
        fredholmIndex_of_bijective Function.bijective_id⟩
    | cons a l ih =>
      have ha : ‖a‖ ≠ 1 := hl a List.mem_cons_self
      have hl' : ∀ b ∈ l, ‖b‖ ≠ 1 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨hL_fred, hL_ind⟩ := fredholm_shiftL_sub_smul ha
      obtain ⟨hR_fred, hR_ind⟩ := ih hl'
      have hcomp := fredholm_comp hL_fred hR_fred
      rw [List.foldr_cons]
      change IsFredholm ((shiftL - a • ContinuousLinearMap.id ℂ L2Seq).toLinearMap.comp
          (l.foldr (fun a T => (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).comp T)
            (ContinuousLinearMap.id ℂ L2Seq)).toLinearMap) ∧
        fredholmIndex ((shiftL - a • ContinuousLinearMap.id ℂ L2Seq).toLinearMap.comp
          (l.foldr (fun a T => (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).comp T)
            (ContinuousLinearMap.id ℂ L2Seq)).toLinearMap) = _
      refine ⟨hcomp.1, ?_⟩
      rw [hcomp.2, hL_ind, hR_ind]
      by_cases hlt : ‖a‖ < 1
      · simp [hlt]
      · simp [hlt]
  obtain ⟨hP_fred, hP_ind⟩ := hprod as has
  obtain ⟨hM_fred, hM_ind⟩ := fredholm_shiftPow m
  have hMP := fredholm_comp hM_fred hP_fred
  let sc : L2Seq →ₗ[ℂ] L2Seq := c • LinearMap.id
  have hsc_bij : Function.Bijective sc :=
    ⟨fun x y h => by simpa [sc, hc] using congrArg (c⁻¹ • ·) h,
     fun y => ⟨c⁻¹ • y, by simp [sc, smul_smul, hc]⟩⟩
  have hsc_fred := isFredholm_of_bijective hsc_bij
  have hsc_ind := fredholmIndex_of_bijective hsc_bij
  have hfull : (toeplitzFactored c m as).toLinearMap =
      sc.comp ((shiftPow m).toLinearMap.comp
        (as.foldr (fun a T => (shiftL - a • ContinuousLinearMap.id ℂ L2Seq).comp T)
          (ContinuousLinearMap.id ℂ L2Seq)).toLinearMap) := by
    ext x n
    simp [toeplitzFactored, sc]
  rw [hfull]
  have hres := fredholm_comp hsc_fred hMP.1
  refine ⟨hres.1, ?_⟩
  rw [hres.2, hsc_ind, hMP.2, hM_ind, hP_ind, zero_add]
  ring

end ToeplitzOnL2

end FredholmToeplitzIndex
