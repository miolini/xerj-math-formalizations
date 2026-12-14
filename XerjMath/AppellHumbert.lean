module

public import Mathlib

/-!
# Appell-Humbert theorem

Let `V` be a finite dimensional complex vector space and `Λ ⊆ V` a lattice (a discrete subgroup
spanning `V` over `ℝ`).  An *Appell-Humbert datum* is a pair `(H, α)` where

* `H : V × V → ℂ` is a Hermitian form (linear in the first variable, conjugate linear in the
  second) with `Im H (Λ, Λ) ⊆ ℤ`;
* `α : Λ → Circle` satisfies `α (λ + μ) = α λ * α μ * exp (π i * Im H (λ, μ))`, that is
  `α (λ + μ) = α λ * α μ * (-1) ^ (Im H (λ, μ))`.

The set `AH Λ` of Appell-Humbert data is a group (a subgroup of
`Multiplicative (Sesq) × (Λ → Circle)`).  We prove:

* `automorphy_cocycle`: the factor of automorphy
  `e_λ(z) = α λ * exp (π H (z, λ) + π / 2 * H (λ, λ))` is a `1`-cocycle,
  `e_{λ + μ}(z) = e_λ(z + μ) * e_μ(z)`;
* `charToAH_injective`, `range_charToAH_eq_ker_toNS`, `toNS_surjective`: the exact sequence
  `1 → Hom(Λ, Circle) → AH(V, Λ) → NS(V, Λ) → 0`;
* `eq_of_cohomologous`: two Appell-Humbert data whose factors of automorphy differ by the
  coboundary of a nowhere vanishing holomorphic function are equal, so the cohomology class of the
  cocycle determines `(H, α)`.
-/

open scoped ComplexConjugate Real

@[expose] public section

namespace AppellHumbert

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Néron-Severi group `NS(V, Λ)`: Hermitian forms on `V` whose imaginary part is integral on
`Λ × Λ`, written multiplicatively as a subgroup of `Multiplicative` of the sesquilinear forms. -/
def NS (Λ : Submodule ℤ V) : Subgroup (Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)) where
  carrier := {H | (∀ x y, Multiplicative.toAdd H y x = conj (Multiplicative.toAdd H x y)) ∧
    ∀ l ∈ Λ, ∀ m ∈ Λ, ∃ n : ℤ, (Multiplicative.toAdd H l m).im = n}
  mul_mem' := by
    rintro H₁ H₂ ⟨h₁, i₁⟩ ⟨h₂, i₂⟩
    refine ⟨fun x y => ?_, fun l hl m hm => ?_⟩
    · simp [h₁ x y, h₂ x y]
    · obtain ⟨n₁, hn₁⟩ := i₁ l hl m hm
      obtain ⟨n₂, hn₂⟩ := i₂ l hl m hm
      exact ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
  one_mem' := by
    refine ⟨fun x y => by simp, fun l hl m hm => ⟨0, by simp⟩⟩
  inv_mem' := by
    rintro H ⟨h, i⟩
    refine ⟨fun x y => ?_, fun l hl m hm => ?_⟩
    · simp [h x y]
    · obtain ⟨n, hn⟩ := i l hl m hm
      exact ⟨-n, by simp [hn]⟩

/-- The group `AH(V, Λ)` of Appell-Humbert data `(H, α)`. -/
def AH (Λ : Submodule ℤ V) :
    Subgroup (Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) × (Λ → Circle)) where
  carrier := {g | g.1 ∈ NS Λ ∧ ∀ l m : Λ,
    g.2 (l + m) = g.2 l * g.2 m * Circle.exp (π * (Multiplicative.toAdd g.1 l m).im)}
  mul_mem' := by
    rintro ⟨H₁, a₁⟩ ⟨H₂, a₂⟩ ⟨h₁, s₁⟩ ⟨h₂, s₂⟩
    dsimp only at s₁ s₂
    refine ⟨(NS Λ).mul_mem h₁ h₂, fun l m => ?_⟩
    simp only [Prod.mk_mul_mk, Pi.mul_apply, s₁ l m, s₂ l m, toAdd_mul, LinearMap.add_apply,
      Complex.add_im, mul_add, Circle.exp_add]
    ac_rfl
  one_mem' := by
    refine ⟨(NS Λ).one_mem, fun l m => ?_⟩
    simp
  inv_mem' := by
    rintro ⟨H, a⟩ ⟨h, s⟩
    dsimp only at s
    refine ⟨(NS Λ).inv_mem h, fun l m => ?_⟩
    simp only [Prod.inv_mk, Pi.inv_apply, s l m, toAdd_inv, LinearMap.neg_apply, Complex.neg_im,
      mul_neg, Circle.exp_neg, mul_inv]

/-- The Hermitian form `H` of an Appell-Humbert datum `(H, α)`. -/
abbrev form {Λ : Submodule ℤ V} (g : AH Λ) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := Multiplicative.toAdd g.1.1

/-- The semicharacter `α : Λ → Circle` of an Appell-Humbert datum `(H, α)`. -/
abbrev semichar {Λ : Submodule ℤ V} (g : AH Λ) : Λ → Circle := g.1.2

lemma form_herm {Λ : Submodule ℤ V} (g : AH Λ) (x y : V) : form g y x = conj (form g x y) :=
  g.2.1.1 x y

lemma form_int {Λ : Submodule ℤ V} (g : AH Λ) (l m : Λ) : ∃ n : ℤ, (form g l m).im = n :=
  g.2.1.2 l l.2 m m.2

lemma semichar_add {Λ : Submodule ℤ V} (g : AH Λ) (l m : Λ) :
    semichar g (l + m) = semichar g l * semichar g m * Circle.exp (π * (form g l m).im) :=
  g.2.2 l m

/-- The factor of automorphy `e_λ(z) = α λ * exp (π H (z, λ) + π / 2 * H (λ, λ))` attached to an
Appell-Humbert datum. -/
noncomputable def automorphy {Λ : Submodule ℤ V} (g : AH Λ) (l : Λ) (z : V) : ℂ :=
  ((semichar g l : Circle) : ℂ) * Complex.exp (π * form g z l + π / 2 * form g l l)

lemma automorphy_ne_zero {Λ : Submodule ℤ V} (g : AH Λ) (l : Λ) (z : V) :
    automorphy g l z ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)

/-- The factor of automorphy of an Appell-Humbert datum is a `1`-cocycle for `Λ` acting on `V` by
translations. -/
theorem automorphy_cocycle {Λ : Submodule ℤ V} (g : AH Λ) (l m : Λ) (z : V) :
    automorphy g (l + m) z = automorphy g l (z + m) * automorphy g m z := by
  obtain ⟨n, hn⟩ := form_int g l m
  simp only [automorphy]
  have hsub : form g l m - form g m l = 2 * Complex.I * ((form g l m).im : ℂ) := by
    rw [form_herm g l m, Complex.sub_conj]
    push_cast
    ring
  have hn' : ((form g l m).im : ℂ) = n := by exact_mod_cast hn
  have key : Complex.exp (((π * (form g l m).im : ℝ) : ℂ) * Complex.I) *
      Complex.exp (π * form g z ↑(l + m) + π / 2 * form g ↑(l + m) ↑(l + m)) =
      Complex.exp (π * form g (z + ↑m) ↑l + π / 2 * form g ↑l ↑l) *
      Complex.exp (π * form g z ↑m + π / 2 * form g ↑m ↑m) := by
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    push_cast
    linear_combination (π / 2 : ℂ) * hsub + (2 * π * Complex.I : ℂ) * hn'
  rw [semichar_add g l m, Circle.coe_mul, Circle.coe_mul, Circle.coe_exp]
  linear_combination (((semichar g l : Circle) : ℂ) * ((semichar g m : Circle) : ℂ)) * key

/-- Expansion of the imaginary part of a sesquilinear form in a `ℤ`-basis of a submodule. -/
lemma im_apply_expand (Λ : Submodule ℤ V) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ Λ)
    (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (l m : Λ) :
    (h l m).im = ∑ i, ∑ j, (b.repr l i : ℝ) * b.repr m j * (h (b i) (b j)).im := by
  have hl : (l : V) = ∑ i, b.repr l i • (b i : V) :=
    calc (l : V) = ((∑ i, b.repr l i • b i : Λ) : V) := by rw [b.sum_repr]
      _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul]
  have hm : (m : V) = ∑ i, b.repr m i • (b i : V) :=
    calc (m : V) = ((∑ i, b.repr m i • b i : Λ) : V) := by rw [b.sum_repr]
      _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [hl, hm]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, Complex.im_sum]
  simp [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Existence of a semicharacter: every element of `NS(V, Λ)` is the Hermitian form of some
Appell-Humbert datum. -/
theorem exists_semicharacter (Λ : Submodule ℤ V) [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {H : Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)} (hH : H ∈ NS Λ) :
    ∃ α : Λ → Circle, (H, α) ∈ AH Λ := by
  obtain ⟨hherm, hint⟩ := hH
  set h := Multiplicative.toAdd H with hh
  let b := Module.finBasis ℤ Λ
  choose N hN using fun i j => hint (b i) (b i).2 (b j) (b j).2
  have hNanti : ∀ i j, N j i = - N i j := fun i j => by
    have := congrArg Complex.im (hherm (b i) (b j))
    rw [Complex.conj_im, hN, hN] at this
    exact_mod_cast this
  have hNdiag : ∀ i, N i i = 0 := fun i => by
    have := hNanti i i
    omega
  let c : Fin (Module.finrank ℤ Λ) → Fin (Module.finrank ℤ Λ) → ℤ :=
    fun i j => if i < j then N i j else 0
  have hc : ∀ i j, N i j = c i j - c j i := fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [c, hij, not_lt_of_gt hij]
    · simp [hNdiag]
    · simp [c, hij, not_lt_of_gt hij, hNanti i j]
  let B : Λ → Λ → ℤ := fun l m => ∑ i, ∑ j, c i j * b.repr l i * b.repr m j
  have hBadd : ∀ l m, B (l + m) (l + m) = B l l + B l m + B m l + B m m := fun l m => by
    simp only [B, map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  have hexp : ∀ l m : Λ, (h l m).im = ∑ i, ∑ j, (b.repr l i : ℝ) * b.repr m j * N i j := fun l m => by
    rw [im_apply_expand Λ b h l m]
    simp only [hN]
  have hBdiff : ∀ l m : Λ, (h l m).im = (B l m : ℝ) - B m l := fun l m => by
    rw [hexp]
    simp only [B, Int.cast_sum, Int.cast_mul]
    have hcast : ∀ i j, ((N i j : ℤ) : ℝ) = (c i j : ℝ) - c j i := fun i j => by
      rw [hc i j]; push_cast; ring
    have h2 : ∑ i, ∑ j, ((c i j : ℤ) : ℝ) * (b.repr m i : ℝ) * (b.repr l j : ℝ) =
        ∑ i, ∑ j, ((c j i : ℤ) : ℝ) * (b.repr m j : ℝ) * (b.repr l i : ℝ) := Finset.sum_comm
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcast]
    ring
  refine ⟨fun l => Circle.exp (π * (B l l : ℝ)), ⟨hherm, hint⟩, fun l m => ?_⟩
  dsimp only
  rw [show Multiplicative.toAdd H = h from rfl, hBdiff l m]
  have e1 : π * ((B (l + m) (l + m) : ℤ) : ℝ) = (π * (B l l : ℝ) + π * (B m m : ℝ) +
      π * ((B l m : ℝ) - B m l)) + (B m l : ℤ) * (2 * π) := by
    rw [hBadd]; push_cast; ring
  rw [e1, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_add, Circle.exp_add]

/-- The inclusion `Hom(Λ, Circle) → AH(V, Λ)`, `χ ↦ (0, χ)`. -/
noncomputable def charToAH (Λ : Submodule ℤ V) : AddChar Λ Circle →* AH Λ where
  toFun χ := ⟨(1, ⇑χ), (NS Λ).one_mem, fun l m => by
    simp [AddChar.map_add_eq_mul]⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext <;> rfl
  map_mul' χ ψ := by
    apply Subtype.ext
    apply Prod.ext <;> simp

/-- The projection `AH(V, Λ) → NS(V, Λ)`, `(H, α) ↦ H`. -/
noncomputable def toNS (Λ : Submodule ℤ V) : AH Λ →* NS Λ :=
  MonoidHom.codRestrict ((MonoidHom.fst _ _).comp (AH Λ).subtype) (NS Λ) fun g => g.2.1

lemma toNS_coe {Λ : Submodule ℤ V} (g : AH Λ) :
    ((toNS Λ g : NS Λ) : Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)) = g.1.1 := rfl

/-- Exactness on the left: `Hom(Λ, Circle) → AH(V, Λ)` is injective. -/
theorem charToAH_injective (Λ : Submodule ℤ V) : Function.Injective (charToAH Λ) := by
  intro χ ψ h
  have h2 := congrArg (fun g : AH Λ => g.1.2) h
  exact DFunLike.ext _ _ fun l => congrFun h2 l

/-- Exactness in the middle: the kernel of `AH(V, Λ) → NS(V, Λ)` is the image of
`Hom(Λ, Circle)`. -/
theorem ker_toNS_eq_range (Λ : Submodule ℤ V) : (toNS Λ).ker = (charToAH Λ).range := by
  ext g
  constructor
  · intro hg
    have hH : g.1.1 = 1 := by
      have := congrArg (fun x : NS Λ => (x : Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ))) hg
      simpa [toNS_coe] using this
    obtain ⟨⟨H, a⟩, hmem, hs⟩ := g
    dsimp only at hH hs
    subst hH
    have h0 : a 0 = 1 := by
      have := hs 0 0
      simp only [add_zero, toAdd_one, LinearMap.zero_apply, Complex.zero_im, mul_zero,
        Circle.exp_zero, mul_one] at this
      exact left_eq_mul.mp this
    refine ⟨⟨a, h0, fun l m => ?_⟩, ?_⟩
    · have := hs l m
      simpa using this
    · apply Subtype.ext
      apply Prod.ext <;> rfl
  · rintro ⟨χ, rfl⟩
    apply Subtype.ext
    rfl

/-- Exactness on the right: `AH(V, Λ) → NS(V, Λ)` is surjective. -/
theorem toNS_surjective (Λ : Submodule ℤ V) [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    Function.Surjective (toNS Λ) := by
  rintro ⟨H, hH⟩
  obtain ⟨α, hα⟩ := exists_semicharacter Λ hH
  exact ⟨⟨(H, α), hα⟩, Subtype.ext rfl⟩

end Algebra

/-- A nowhere vanishing entire function of one variable cannot decay like a Gaussian. -/
lemma not_decay {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∀ t, G t ≠ 0)
    {a B C : ℝ} (ha : 0 < a)
    (h : ∀ t : ℂ, Real.log ‖G t‖ ≤ -a * ‖t‖ ^ 2 + B * ‖t‖ + C) : False := by
  have hb : Bornology.IsBounded (Set.range G) := by
    refine isBounded_iff_forall_norm_le.2 ⟨Real.exp (C + B ^ 2 / (4 * a)), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := h t
    have h2 : -a * ‖t‖ ^ 2 + B * ‖t‖ + C ≤ C + B ^ 2 / (4 * a) := by
      have : -a * ‖t‖ ^ 2 + B * ‖t‖ ≤ B ^ 2 / (4 * a) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * a * ‖t‖ - B)]
      linarith
    calc ‖G t‖ = Real.exp (Real.log ‖G t‖) := (Real.exp_log (norm_pos_iff.2 (hne t))).symm
      _ ≤ _ := Real.exp_le_exp.2 (h1.trans h2)
  have hconst : ∀ t, G t = G 0 := fun t => hG.apply_eq_apply_of_bounded hb t 0
  set L := Real.log ‖G 0‖ with hL
  set s : ℝ := (|B| + |C - L| + 1) / a + 1 with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ (|B| + |C - L| + 1) / a := by positivity
    linarith
  have has : |B| + |C - L| + 1 ≤ a * s := by
    have : a * s = (|B| + |C - L| + 1) + a := by
      rw [hs]; field_simp
    linarith
  have h1 := h (s : ℂ)
  rw [hconst, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
  have : L ≤ -a * s ^ 2 + B * s + C := by simpa [hL, hconst] using h1
  have h3 : B * s ≤ |B| * s := by nlinarith [le_abs_self B]
  have h4 : C - L ≤ |C - L| * s := by nlinarith [le_abs_self (C - L), abs_nonneg (C - L)]
  nlinarith [mul_le_mul_of_nonneg_right has (by linarith : (0:ℝ) ≤ s)]

section Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]


/-- A continuous `Λ`-periodic real function is bounded. -/
lemma exists_bound_of_periodic {u : V → ℝ} (hu : Continuous u)
    (hper : ∀ (l : Λ) (z : V), u (z + l) = u z) : ∃ C, ∀ z, |u z| ≤ C := by
  have hc := IsZLattice.isCompact_range_of_periodic Λ u hu (fun z w hw => hper ⟨w, hw⟩ z)
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  exact ⟨C, fun z => by simpa using hC _ ⟨z, rfl⟩⟩

/-- An additive real valued function on a lattice extends to a real linear functional. -/
lemma exists_linear_extension (κ : Λ →+ ℝ) :
    ∃ μ : V →ₗ[ℝ] ℝ, ∀ l : Λ, μ l = κ l := by
  let b := Module.Free.chooseBasis ℤ Λ
  let bR := b.ofZLatticeBasis ℝ Λ
  refine ⟨bR.constr ℝ (fun i => κ (b i)), fun l => ?_⟩
  have hl : (l : V) = ∑ i, b.repr l i • (bR i) := by
    calc (l : V) = ((∑ i, b.repr l i • b i : Λ) : V) := by rw [b.sum_repr]
      _ = _ := by
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show bR i = (b i : V) from b.ofZLatticeBasis_apply ℝ Λ i]
  rw [hl]
  simp only [map_sum, map_zsmul, Module.Basis.constr_basis, zsmul_eq_mul]
  conv_rhs => rw [← b.sum_repr l]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

omit [FiniteDimensional ℂ V] in
/-- Liouville for bounded holomorphic functions on `V`. -/
lemma eq_of_bounded {g : V → ℂ} (hg : Differentiable ℂ g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C)
    (z w : V) : g z = g w := by
  let φ : ℂ → ℂ := fun t => g (z + t • (w - z))
  have hφ : Differentiable ℂ φ := hg.comp (by fun_prop)
  have hb : Bornology.IsBounded (Set.range φ) :=
    isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨t, rfl⟩; exact hC _⟩
  have := hφ.apply_eq_apply_of_bounded hb 0 1
  simpa [φ] using this

/-- The diagonal `z ↦ D z z` of a sesquilinear form on a finite dimensional space is continuous. -/
lemma continuous_sesq_diag (D : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Continuous fun z : V => D z z := by
  let b := Module.finBasis ℂ V
  have key : ∀ z : V, D z z = ∑ i, ∑ j, b.repr z j * conj (b.repr z i) * D (b j) (b i) := by
    intro z
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hc : ∀ i, Continuous fun z : V => b.repr z i := fun i =>
    LinearMap.continuous_of_finiteDimensional (b.coord i)
  simp only [key]
  fun_prop

/-- Two Appell-Humbert data whose factors of automorphy differ by the coboundary of a nowhere
vanishing holomorphic function `f` (that is,
`e'_λ(z) = e_λ(z) * f (z + λ) / f z`) are equal. In other words, the cohomology class of the
cocycle `λ ↦ e_λ` uniquely determines the pair `(H, α)`. -/
theorem eq_of_cohomologous (g g' : AH Λ) (f : V → ℂ) (hf : Differentiable ℂ f)
    (hne : ∀ z, f z ≠ 0)
    (h : ∀ (l : Λ) (z : V), automorphy g' l z * f z = f (z + l) * automorphy g l z) :
    g = g' := by
  -- the difference of the two Hermitian forms
  set D : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := form g' - form g with hD
  have hDherm : ∀ x y, D y x = conj (D x y) := fun x y => by
    simp only [hD, LinearMap.sub_apply, map_sub, form_herm g x y, form_herm g' x y]
  set c : Λ → ℂ := fun l => ((semichar g' l : Circle) : ℂ) / ((semichar g l : Circle) : ℂ) *
    Complex.exp (π / 2 * D l l) with hc
  have hc_ne : ∀ l, c l ≠ 0 := fun l =>
    mul_ne_zero (div_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)) (Complex.exp_ne_zero _)
  -- translation formula for `f`
  have htr : ∀ (l : Λ) (z : V), f (z + l) = c l * Complex.exp (π * D z l) * f z := by
    intro l z
    have h1 := h l z
    simp only [automorphy] at h1
    have hE : Complex.exp (π * form g' z l + π / 2 * form g' l l) =
        Complex.exp (π * D z l) * Complex.exp (π / 2 * D l l) *
          Complex.exp (π * form g z l + π / 2 * form g l l) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [hD, LinearMap.sub_apply]
      ring
    rw [hE] at h1
    have ha : ((semichar g l : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hE0 := Complex.exp_ne_zero (π * form g z l + π / 2 * form g l l)
    apply mul_right_cancel₀ (mul_ne_zero ha hE0)
    rw [← h1]
    simp only [hc]
    field_simp
  -- the logarithm of the modulus of `f`
  set u : V → ℝ := fun z => Real.log ‖f z‖ with hu
  have hnorm_pos : ∀ z, 0 < ‖f z‖ := fun z => norm_pos_iff.2 (hne z)
  have hu_cont : Continuous u :=
    hf.continuous.norm.log fun z => (hnorm_pos z).ne'
  have hu_shift : ∀ (l : Λ) (z : V), u (z + l) = u z + Real.log ‖c l‖ + π * (D z l).re := by
    intro l z
    simp only [hu]
    rw [htr l z, norm_mul, norm_mul, Complex.norm_exp,
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 (hc_ne l)) (Real.exp_pos _).ne')
        (hnorm_pos z).ne',
      Real.log_mul (norm_ne_zero_iff.2 (hc_ne l)) (Real.exp_pos _).ne', Real.log_exp,
      Complex.re_ofReal_mul]
    ring
  -- subtracting the quadratic form `π / 2 * D z z`
  set Q : V → ℝ := fun z => π / 2 * (D z z).re with hQ
  have hQ_shift : ∀ (l : Λ) (z : V), Q (z + l) = Q z + π * (D z l).re + π / 2 * (D l l).re := by
    intro l z
    simp only [hQ, map_add, LinearMap.add_apply, Complex.add_re]
    have : (D (l : V) z).re = (D z l).re := by rw [hDherm z l, Complex.conj_re]
    rw [this]
    ring
  set κ : Λ → ℝ := fun l => Real.log ‖c l‖ - π / 2 * (D l l).re with hκ
  set w : V → ℝ := fun z => u z - Q z with hw
  have hw_shift : ∀ (l : Λ) (z : V), w (z + l) = w z + κ l := by
    intro l z
    simp only [hw, hκ, hu_shift l z, hQ_shift l z]
    ring
  have hκadd : ∀ l m : Λ, κ (l + m) = κ l + κ m := by
    intro l m
    have h1 := hw_shift (l + m) 0
    have h2 := hw_shift l 0
    have h3 := hw_shift m (0 + (l : V))
    simp only [Submodule.coe_add, zero_add] at h1 h2 h3
    linarith
  obtain ⟨μ, hμ⟩ := exists_linear_extension (AddMonoidHom.mk' κ hκadd)
  have hμ_cont : Continuous μ := LinearMap.continuous_of_finiteDimensional μ
  set p : V → ℝ := fun z => w z - μ z with hp
  have hp_cont : Continuous p := by
    have : Continuous w := by
      simp only [hw]
      exact hu_cont.sub (by
        simp only [hQ]
        exact continuous_const.mul (Complex.continuous_re.comp (continuous_sesq_diag D)))
    exact this.sub hμ_cont
  have hp_per : ∀ (l : Λ) (z : V), p (z + l) = p z := by
    intro l z
    simp only [hp, hw_shift l z, map_add, hμ l]
    simp
  obtain ⟨C₀, hC₀⟩ := exists_bound_of_periodic hp_cont hp_per
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, |μ z| ≤ M * ‖z‖ :=
    ⟨‖LinearMap.toContinuousLinearMap μ‖, fun z => by
      simpa using (LinearMap.toContinuousLinearMap μ).le_opNorm z⟩
  have hu_decomp : ∀ z, u z = Q z + μ z + p z := fun z => by simp only [hp, hw]; ring
  have hQline : ∀ (e : V) (t : ℂ), Q (t • e) = π / 2 * ‖t‖ ^ 2 * (D e e).re := by
    intro e t
    simp only [hQ, map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]
    have : (starRingEnd ℂ) t * (t * D e e) = ((‖t‖ ^ 2 : ℝ) : ℂ) * D e e := by
      rw [← mul_assoc, mul_comm ((starRingEnd ℂ) t) t, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [this, Complex.re_ofReal_mul]
    ring
  have hre : ∀ e : V, (D e e).re = 0 := by
    intro e
    by_contra hne0
    have hlin : ∀ t : ℂ, |μ (t • e)| ≤ M * ‖e‖ * ‖t‖ := fun t => by
      calc |μ (t • e)| ≤ M * ‖t • e‖ := hM _
        _ = M * ‖e‖ * ‖t‖ := by rw [norm_smul]; ring
    have hbound : ∀ t : ℂ, |u (t • e) - π / 2 * ‖t‖ ^ 2 * (D e e).re| ≤ M * ‖e‖ * ‖t‖ + C₀ :=
      fun t => by
        have h1 : u (t • e) - π / 2 * ‖t‖ ^ 2 * (D e e).re = μ (t • e) + p (t • e) := by
          rw [hu_decomp, hQline]
          ring
        rw [h1]
        calc |μ (t • e) + p (t • e)| ≤ |μ (t • e)| + |p (t • e)| := abs_add_le _ _
          _ ≤ M * ‖e‖ * ‖t‖ + C₀ := add_le_add (hlin t) (hC₀ _)
    have hG0 : Differentiable ℂ fun t : ℂ => f (t • e) :=
      hf.comp (differentiable_id.smul_const e)
    have hlog : ∀ t : ℂ, Real.log ‖f (t • e)‖ = u (t • e) := fun t => rfl
    have hpi : 0 < π / 2 := by positivity
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · refine not_decay hG0 (fun t => hne _) (a := -(π / 2) * (D e e).re) (B := M * ‖e‖) (C := C₀)
        (by nlinarith) fun t => ?_
      rw [hlog]
      have := (abs_le.1 (hbound t)).2
      nlinarith
    · refine not_decay (hG0.inv fun t => hne _) (fun t => inv_ne_zero (hne _))
        (a := π / 2 * (D e e).re) (B := M * ‖e‖) (C := C₀) (by positivity) fun t => ?_
      show Real.log ‖(f (t • e))⁻¹‖ ≤ _
      rw [norm_inv, Real.log_inv, hlog]
      have := (abs_le.1 (hbound t)).1
      nlinarith
  have hDzero : ∀ e, D e e = 0 := fun e => by
    apply Complex.ext
    · simpa using hre e
    · have h2 := congrArg Complex.im (hDherm e e)
      rw [Complex.conj_im] at h2
      simp only [Complex.zero_im]
      linarith
  have hD0 : ∀ x y, D x y = 0 := fun x y => by
    have h1 := hDzero (x + y)
    simp only [map_add, LinearMap.add_apply, hDzero x, hDzero y, zero_add, add_zero] at h1
    have h2 := hDzero (x + Complex.I • y)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul, hDzero x, hDzero y, Complex.conj_I, mul_zero, add_zero, zero_add] at h2
    have h3 : (2 * Complex.I) * D x y = 0 := by linear_combination Complex.I * h1 - h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (by simp [Complex.I_ne_zero])
    · exact h4
  have hDz : D = 0 := LinearMap.ext fun x => LinearMap.ext fun y => hD0 x y
  have hform : form g' = form g := sub_eq_zero.1 (hD ▸ hDz)
  have hcnorm : ∀ l, ‖c l‖ = 1 := fun l => by
    simp [hc, hD0]
  have hu_per : ∀ (l : Λ) (z : V), u (z + l) = u z := fun l z => by
    rw [hu_shift l z, hcnorm l, Real.log_one, hD0]
    simp
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_periodic hu_cont hu_per
  have hfb : ∀ z, ‖f z‖ ≤ Real.exp C₁ := fun z => by
    calc ‖f z‖ = Real.exp (u z) := (Real.exp_log (hnorm_pos z)).symm
      _ ≤ Real.exp C₁ := Real.exp_le_exp.2 ((le_abs_self _).trans (hC₁ z))
  have hfconst : ∀ z, f z = f 0 := fun z => eq_of_bounded hf _ hfb z 0
  have hc1 : ∀ l : Λ, c l = 1 := fun l => by
    have h1 := htr l 0
    rw [hfconst (0 + (l : V)), hD0] at h1
    simp only [mul_zero, Complex.exp_zero, mul_one] at h1
    have h2 : f 0 * 1 = f 0 * c l := by rw [mul_one]; nth_rewrite 1 [h1]; ring
    exact (mul_left_cancel₀ (hne 0) h2).symm
  have hsc : ∀ l : Λ, semichar g' l = semichar g l := fun l => by
    have h1 := hc1 l
    simp only [hc, hD0, mul_zero, Complex.exp_zero, mul_one] at h1
    have ha : ((semichar g l : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    exact Subtype.ext ((div_eq_one_iff_eq ha).1 h1)
  apply Subtype.ext
  apply Prod.ext
  · exact (Multiplicative.toAdd.injective hform).symm
  · exact funext fun l => (hsc l).symm


/-- The Appell-Humbert theorem: for a lattice `Λ` in a finite dimensional complex vector space `V`,

* the factor of automorphy `e_λ(z) = α λ * exp (π H (z, λ) + π / 2 * H (λ, λ))` of an
  Appell-Humbert datum `(H, α)` is a `1`-cocycle;
* the sequence `1 → Hom(Λ, Circle) → AH(V, Λ) → NS(V, Λ) → 1` is exact;
* two Appell-Humbert data with cohomologous cocycles (differing by the coboundary of a nowhere
  vanishing holomorphic function) are equal. -/
theorem appell_humbert (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ (g : AH Λ) (l m : Λ) (z : V),
      automorphy g (l + m) z = automorphy g l (z + m) * automorphy g m z) ∧
    Function.Injective (charToAH Λ) ∧
    (toNS Λ).ker = (charToAH Λ).range ∧
    Function.Surjective (toNS Λ) ∧
    (∀ (g g' : AH Λ) (f : V → ℂ), Differentiable ℂ f → (∀ z, f z ≠ 0) →
      (∀ (l : Λ) (z : V), automorphy g' l z * f z = f (z + l) * automorphy g l z) → g = g') :=
  ⟨fun g l m z => automorphy_cocycle g l m z, charToAH_injective Λ, ker_toNS_eq_range Λ,
    toNS_surjective Λ, fun g g' f hf hne h => eq_of_cohomologous g g' f hf hne h⟩

end Analysis

end AppellHumbert
