module

public import Mathlib

/-!
# The Cayley-Salmon theorem

The smooth Fermat cubic surface `x₀³ + x₁³ + x₂³ + x₃³ = 0` in `ℙ³(ℂ)` contains exactly
`27` lines, and every line on the surface meets exactly `10` others.

A projective line in `ℙ³(ℂ)` is a `2`-dimensional subspace of `ℂ⁴`; it lies on the surface when
`∑ i, v i ^ 3 = 0` for every vector `v` of the subspace.

The `27` lines are parametrized by a perfect matching of `{0, 1, 2, 3}` (three choices) and two
cube roots of `-1` (three choices each): for the matching `{i, k}, {j, l}` and roots `ε, η` the
line is `{v | v i = ε * v k ∧ v j = η * v l}`.
-/

@[expose] public section

namespace CayleySalmon

open Module

/-! ### Cube roots of `-1` -/

/-- A primitive cube root of unity. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma isPrimitiveRoot_ω : IsPrimitiveRoot ω 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The `a`-th power of `ω`, for `a ∈ ZMod 3`. -/
noncomputable def g (a : ZMod 3) : ℂ := ω ^ a.val

lemma g_add (a b : ZMod 3) : g (a + b) = g a * g b := by
  unfold g
  rw [← pow_add, ZMod.val_add]
  have h3 : ω ^ 3 = 1 := isPrimitiveRoot_ω.pow_eq_one
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 3, pow_add, pow_mul, h3, one_pow, mul_one]

lemma g_inj : Function.Injective g := by
  intro a b h
  have ha : a.val < 3 := ZMod.val_lt a
  have hb : b.val < 3 := ZMod.val_lt b
  exact ZMod.val_injective 3 (isPrimitiveRoot_ω.pow_inj ha hb h)

lemma g_cube (a : ZMod 3) : g a ^ 3 = 1 := by
  unfold g
  rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_ω.pow_eq_one, one_pow]

lemma g_ne_zero (a : ZMod 3) : g a ≠ 0 := by
  intro h
  have := g_cube a
  rw [h] at this
  norm_num at this

lemma g_zero : g 0 = 1 := by simp [g]

/-- The three cube roots of `-1`, indexed by `ZMod 3`. -/
noncomputable def rt (a : ZMod 3) : ℂ := - g a

lemma rt_cube (a : ZMod 3) : rt a ^ 3 = -1 := by
  unfold rt
  rw [neg_pow, g_cube]
  norm_num

lemma rt_ne_zero (a : ZMod 3) : rt a ≠ 0 := neg_ne_zero.2 (g_ne_zero a)

lemma rt_inj : Function.Injective rt := fun _ _ h => g_inj (neg_injective h)

lemma rt_mul (a b : ZMod 3) : rt a * rt b = g (a + b) := by
  unfold rt
  rw [g_add, neg_mul_neg]

lemma rt_neg (a : ZMod 3) : (rt a)⁻¹ = rt (-a) := by
  have h : rt a * rt (-a) = 1 := by
    rw [rt_mul, add_neg_cancel, g_zero]
  exact (inv_eq_of_mul_eq_one_right h)

lemma exists_rt {z : ℂ} (hz : z ^ 3 = -1) : ∃ a : ZMod 3, z = rt a := by
  have h1 : (-z) ^ 3 = 1 := by rw [neg_pow, hz]; norm_num
  obtain ⟨i, hi, hiz⟩ := isPrimitiveRoot_ω.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod 3), ?_⟩
  have : g (i : ZMod 3) = ω ^ i := by
    unfold g
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  unfold rt
  rw [this, hiz, neg_neg]

/-! ### The candidate lines -/

/-- The subspace `{v | v i = ε * v k ∧ v j = η * v l}` of `ℂ⁴`. -/
def sol (i k j l : Fin 4) (ε η : ℂ) : Submodule ℂ (Fin 4 → ℂ) :=
  LinearMap.ker (LinearMap.prod
    (LinearMap.proj i - ε • LinearMap.proj k : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    (LinearMap.proj j - η • LinearMap.proj l : (Fin 4 → ℂ) →ₗ[ℂ] ℂ))

lemma mem_sol {i k j l : Fin 4} {ε η : ℂ} {v : Fin 4 → ℂ} :
    v ∈ sol i k j l ε η ↔ v i = ε * v k ∧ v j = η * v l := by
  simp [sol, LinearMap.mem_ker, sub_eq_zero]

lemma finrank_sol {i k j l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (ε η : ℂ) : finrank ℂ (sol i k j l ε η) = 2 := by
  let f : (Fin 4 → ℂ) →ₗ[ℂ] ℂ × ℂ := LinearMap.prod
    (LinearMap.proj i - ε • LinearMap.proj k : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    (LinearMap.proj j - η • LinearMap.proj l : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨Pi.single i x + Pi.single j y, ?_⟩
    simp [f, hij, hij.symm, hik.symm, hjk.symm, hil.symm, hjl.symm]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
  simp only [finrank_prod, finrank_self, Module.finrank_fin_fun] at h
  change finrank ℂ (LinearMap.ker f) = 2
  omega

lemma sol_flip₁ {i k j l : Fin 4} {ε η : ℂ} (hε : ε ≠ 0) :
    sol i k j l ε η = sol k i j l ε⁻¹ η := by
  ext v
  simp only [mem_sol]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; field_simp, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; field_simp, h2⟩

lemma sol_flip₂ {i k j l : Fin 4} {ε η : ℂ} (hη : η ≠ 0) :
    sol i k j l ε η = sol i k l j ε η⁻¹ := by
  ext v
  simp only [mem_sol]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; field_simp⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; field_simp⟩

lemma sol_swap {i k j l : Fin 4} {ε η : ℂ} : sol i k j l ε η = sol j l i k η ε := by
  ext v
  simp only [mem_sol]
  exact and_comm

/-! ### Classification of the lines: the graph case -/

/-- The algebraic core: the four equations expressing that a line which is a graph over two
coordinates lies on the Fermat cubic have only the expected solutions. -/
lemma graph_solve {u₀ u₁ v₀ v₁ : ℂ} (e1 : u₀ ^ 3 + u₁ ^ 3 = -1) (e2 : v₀ ^ 3 + v₁ ^ 3 = -1)
    (e3 : u₀ ^ 2 * v₀ + u₁ ^ 2 * v₁ = 0) (e4 : u₀ * v₀ ^ 2 + u₁ * v₁ ^ 2 = 0) :
    (v₀ = 0 ∧ u₁ = 0 ∧ u₀ ^ 3 = -1 ∧ v₁ ^ 3 = -1) ∨
      (u₀ = 0 ∧ v₁ = 0 ∧ u₁ ^ 3 = -1 ∧ v₀ ^ 3 = -1) := by
  have key : u₀ * v₀ * u₁ * v₁ * (u₀ * v₁ - u₁ * v₀) = 0 := by
    linear_combination (u₁ * v₁ ^ 2) * e3 - (u₁ ^ 2 * v₁) * e4
  have h0 : u₀ * v₀ = 0 := by
    by_contra hne
    have hu0 : u₀ ≠ 0 := left_ne_zero_of_mul hne
    have hv0 : v₀ ≠ 0 := right_ne_zero_of_mul hne
    have h1 : u₁ ^ 2 * v₁ ≠ 0 := by
      intro h
      have : u₀ ^ 2 * v₀ = 0 := by linear_combination e3 - h
      exact hne (by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h) hu0
        · exact absurd h hv0)
    have hu1 : u₁ ≠ 0 := fun h => h1 (by simp [h])
    have hv1 : v₁ ≠ 0 := fun h => h1 (by simp [h])
    have hd : u₀ * v₁ - u₁ * v₀ = 0 := by
      have : u₀ * v₀ * u₁ * v₁ ≠ 0 := by positivity
      exact (mul_eq_zero.1 key).resolve_left this
    have h2 : u₁ ^ 2 * (v₀ ^ 3 + v₁ ^ 3) = 0 := by
      linear_combination v₁ ^ 2 * e3 - v₀ * (u₀ * v₁ + u₁ * v₀) * hd
    rw [e2] at h2
    exact hu1 (by simpa using h2)
  have h1 : u₁ ^ 2 * v₁ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h] at e3; linear_combination e3
    · rw [h] at e3; linear_combination e3
  have h1' : u₁ * v₁ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact by simp [pow_eq_zero_iff two_ne_zero |>.1 h]
    · simp [h]
  rcases mul_eq_zero.1 h0 with ha | ha <;> rcases mul_eq_zero.1 h1' with hb | hb
  · -- u₀ = 0, u₁ = 0
    rw [ha, hb] at e1
    norm_num at e1
  · -- u₀ = 0, v₁ = 0
    right
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [ha] at e1; simpa using e1
    · rw [hb] at e2; simpa using e2
  · -- v₀ = 0, u₁ = 0
    left
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [hb] at e1; simpa using e1
    · rw [ha] at e2; simpa using e2
  · -- v₀ = 0, v₁ = 0
    rw [ha, hb] at e2
    norm_num at e2

lemma graph_case {i j k l : Fin 4} (hsum : ∀ f : Fin 4 → ℂ, ∑ m, f m = f i + f j + f k + f l)
    {a b : Fin 4 → ℂ} (hF : ∀ s t : ℂ, ∑ m, (s * a m + t * b m) ^ 3 = 0)
    (hak : a k = 1) (hal : a l = 0) (hbk : b k = 0) (hbl : b l = 1) :
    (b i = 0 ∧ a j = 0 ∧ a i ^ 3 = -1 ∧ b j ^ 3 = -1) ∨
      (a i = 0 ∧ b j = 0 ∧ a j ^ 3 = -1 ∧ b i ^ 3 = -1) := by
  have h10 := hF 1 0
  have h01 := hF 0 1
  have h11 := hF 1 1
  have h1m := hF 1 (-1)
  rw [hsum] at h10 h01 h11 h1m
  simp only [hak, hal, hbk, hbl] at h10 h01 h11 h1m
  have e1 : a i ^ 3 + a j ^ 3 = -1 := by linear_combination h10
  have e2 : b i ^ 3 + b j ^ 3 = -1 := by linear_combination h01
  have e4 : a i * b i ^ 2 + a j * b j ^ 2 = 0 := by
    linear_combination (1 / 6 : ℂ) * (h11 + h1m) - (1 / 3 : ℂ) * h10
  have e3 : a i ^ 2 * b i + a j ^ 2 * b j = 0 := by
    linear_combination (1 / 6 : ℂ) * (h11 - h1m) - (1 / 3 : ℂ) * h01
  exact graph_solve e1 e2 e3 e4

/-! ### Classification of the lines -/

/-- A `2`-dimensional subspace spanned by two independent vectors. -/
lemma span_pair_eq {W : Submodule ℂ (Fin 4 → ℂ)} (hW : finrank ℂ W = 2) {a b : Fin 4 → ℂ}
    (ha : a ∈ W) (hb : b ∈ W) (hli : LinearIndependent ℂ ![a, b]) :
    Submodule.span ℂ {a, b} = W := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact ha
    · exact hb
  · rw [hW]
    have := finrank_span_eq_card hli
    have hr : Set.range ![a, b] = {a, b} := by
      ext z
      simp [or_comm]
    rw [hr] at this
    simpa using this

lemma exists_pair {W : Submodule ℂ (Fin 4 → ℂ)} (hW : finrank ℂ W = 2) :
    ∃ x y : Fin 4 → ℂ, x ∈ W ∧ y ∈ W ∧ LinearIndependent ℂ ![x, y] ∧
      W = Submodule.span ℂ {x, y} := by
  let b := finBasisOfFinrankEq ℂ W hW
  have hli : LinearIndependent ℂ (fun i => ((b i : W) : Fin 4 → ℂ)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hli2 : LinearIndependent ℂ ![((b 0 : W) : Fin 4 → ℂ), ((b 1 : W) : Fin 4 → ℂ)] := by
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨b 0, b 1, (b 0).2, (b 1).2, hli2, (span_pair_eq hW (b 0).2 (b 1).2 hli2).symm⟩

lemma exists_minor {x y : Fin 4 → ℂ} (hli : LinearIndependent ℂ ![x, y]) :
    ∃ k l : Fin 4, k < l ∧ x k * y l - x l * y k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ k l : Fin 4, x k * y l - x l * y k = 0 := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · exact hcon k l h
    · subst h; ring
    · have := hcon l k h
      linear_combination -this
  rw [LinearIndependent.pair_iff] at hli
  have hx : x ≠ 0 := fun h => by
    have := hli 1 0 (by simp [h])
    exact one_ne_zero this.1
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hx (funext hne)
  have := hli (y k) (-(x k)) (by
    ext m
    have := hall k m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this)
  exact hk (by simpa using this.2)

/-- The parametrization of the `27` lines: a matching `p` and two elements of `ZMod 3`. -/
noncomputable def Φ : Fin 3 → ZMod 3 → ZMod 3 → Submodule ℂ (Fin 4 → ℂ)
  | 0, a, b => sol 0 1 2 3 (rt a) (rt b)
  | 1, a, b => sol 0 2 1 3 (rt a) (rt b)
  | 2, a, b => sol 0 3 1 2 (rt a) (rt b)

/-- A subspace is in the parametrized family. -/
def IsParam (W : Submodule ℂ (Fin 4 → ℂ)) : Prop := ∃ p a b, W = Φ p a b

section IsParam

variable {ε η : ℂ}

lemma isParam_0123 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 0 1 2 3 ε η) := by
  obtain ⟨a, rfl⟩ := exists_rt hε
  obtain ⟨b, rfl⟩ := exists_rt hη
  exact ⟨0, a, b, rfl⟩

lemma isParam_0213 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 0 2 1 3 ε η) := by
  obtain ⟨a, rfl⟩ := exists_rt hε
  obtain ⟨b, rfl⟩ := exists_rt hη
  exact ⟨1, a, b, rfl⟩

lemma isParam_0312 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 0 3 1 2 ε η) := by
  obtain ⟨a, rfl⟩ := exists_rt hε
  obtain ⟨b, rfl⟩ := exists_rt hη
  exact ⟨2, a, b, rfl⟩

lemma inv_cube (hε : ε ^ 3 = -1) : ε⁻¹ ^ 3 = -1 := by
  rw [inv_pow, hε]; norm_num

lemma ne_zero_of_cube (hε : ε ^ 3 = -1) : ε ≠ 0 := by
  rintro rfl
  norm_num at hε

lemma isParam_2031 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 2 0 3 1 ε η) := by
  rw [sol_flip₁ (ne_zero_of_cube hε), sol_flip₂ (ne_zero_of_cube hη)]
  exact isParam_0213 (inv_cube hε) (inv_cube hη)

lemma isParam_2130 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 2 1 3 0 ε η) := by
  rw [sol_swap, sol_flip₁ (ne_zero_of_cube hη), sol_flip₂ (ne_zero_of_cube hε)]
  exact isParam_0312 (inv_cube hη) (inv_cube hε)

lemma isParam_1032 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 1 0 3 2 ε η) := by
  rw [sol_flip₁ (ne_zero_of_cube hε), sol_flip₂ (ne_zero_of_cube hη)]
  exact isParam_0123 (inv_cube hε) (inv_cube hη)

lemma isParam_1230 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 1 2 3 0 ε η) := by
  rw [sol_swap, sol_flip₁ (ne_zero_of_cube hη)]
  exact isParam_0312 (inv_cube hη) hε

lemma isParam_1023 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 1 0 2 3 ε η) := by
  rw [sol_flip₁ (ne_zero_of_cube hε)]
  exact isParam_0123 (inv_cube hε) hη

lemma isParam_1320 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 1 3 2 0 ε η) := by
  rw [sol_swap, sol_flip₁ (ne_zero_of_cube hη)]
  exact isParam_0213 (inv_cube hη) hε

lemma isParam_0132 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 0 1 3 2 ε η) := by
  rw [sol_flip₂ (ne_zero_of_cube hη)]
  exact isParam_0123 hε (inv_cube hη)

lemma isParam_0231 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 0 2 3 1 ε η) := by
  rw [sol_flip₂ (ne_zero_of_cube hη)]
  exact isParam_0213 hε (inv_cube hη)

lemma isParam_0321 (hε : ε ^ 3 = -1) (hη : η ^ 3 = -1) : IsParam (sol 0 3 2 1 ε η) := by
  rw [sol_flip₂ (ne_zero_of_cube hη)]
  exact isParam_0312 hε (inv_cube hη)

end IsParam

lemma classify_aux {W : Submodule ℂ (Fin 4 → ℂ)} (hW : finrank ℂ W = 2)
    (hF : ∀ v ∈ W, ∑ m, v m ^ 3 = 0) {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hsum : ∀ f : Fin 4 → ℂ, ∑ m, f m = f i + f j + f k + f l) {a b : Fin 4 → ℂ}
    (ha : a ∈ W) (hb : b ∈ W) (hak : a k = 1) (hal : a l = 0) (hbk : b k = 0) (hbl : b l = 1) :
    (∃ ε η : ℂ, ε ^ 3 = -1 ∧ η ^ 3 = -1 ∧ W = sol i k j l ε η) ∨
      (∃ ε η : ℂ, ε ^ 3 = -1 ∧ η ^ 3 = -1 ∧ W = sol i l j k ε η) := by
  have hli : LinearIndependent ℂ ![a, b] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrFun h k
    have h2 := congrFun h l
    simp [hak, hal, hbk, hbl] at h1 h2
    exact ⟨h1, h2⟩
  have hspan := span_pair_eq hW ha hb hli
  have hfin : finrank ℂ (Submodule.span ℂ {a, b}) = 2 := by rw [hspan]; exact hW
  have hF' : ∀ s t : ℂ, ∑ m, (s * a m + t * b m) ^ 3 = 0 := fun s t => by
    have := hF (s • a + t • b) (W.add_mem (W.smul_mem s ha) (W.smul_mem t hb))
    simpa using this
  rcases graph_case hsum hF' hak hal hbk hbl with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨a i, b j, h3, h4, ?_⟩
    have hle : Submodule.span ℂ {a, b} ≤ sol i k j l (a i) (b j) := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, mem_sol]; simp [hak, hal, h2]
      · rw [SetLike.mem_coe, mem_sol]; simp [hbk, hbl, h1]
    have := Submodule.eq_of_le_of_finrank_eq hle
      (hfin.trans (finrank_sol hij hik hil hjk hjl _ _).symm)
    rw [← hspan, this]
  · right
    refine ⟨b i, a j, h4, h3, ?_⟩
    have hle : Submodule.span ℂ {a, b} ≤ sol i l j k (b i) (a j) := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, mem_sol]; simp [hak, hal, h1]
      · rw [SetLike.mem_coe, mem_sol]; simp [hbk, hbl, h2]
    have := Submodule.eq_of_le_of_finrank_eq hle
      (hfin.trans (finrank_sol hij hil hik hjl hjk _ _).symm)
    rw [← hspan, this]

lemma exists_normalized {W : Submodule ℂ (Fin 4 → ℂ)} (hW : finrank ℂ W = 2) :
    ∃ k l : Fin 4, k < l ∧ ∃ a ∈ W, ∃ b ∈ W, a k = 1 ∧ a l = 0 ∧ b k = 0 ∧ b l = 1 := by
  obtain ⟨x, y, hx, hy, hli, -⟩ := exists_pair hW
  obtain ⟨k, l, hkl, hm⟩ := exists_minor hli
  refine ⟨k, l, hkl, (x k * y l - x l * y k)⁻¹ • (y l • x - x l • y), ?_,
    (x k * y l - x l * y k)⁻¹ • (x k • y - y k • x), ?_, ?_, ?_, ?_, ?_⟩
  · exact W.smul_mem _ (W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ hy))
  · exact W.smul_mem _ (W.sub_mem (W.smul_mem _ hy) (W.smul_mem _ hx))
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp

/-- Every line on the Fermat cubic surface belongs to the family of `27` lines. -/
theorem classify {W : Submodule ℂ (Fin 4 → ℂ)} (hW : finrank ℂ W = 2)
    (hF : ∀ v ∈ W, ∑ m, v m ^ 3 = 0) : IsParam W := by
  obtain ⟨k, l, hkl, a, ha, b, hb, hak, hal, hbk, hbl⟩ := exists_normalized hW
  have hcases : ∀ k l : Fin 4, k < l → (k = 0 ∧ l = 1) ∨ (k = 0 ∧ l = 2) ∨ (k = 0 ∧ l = 3) ∨
      (k = 1 ∧ l = 2) ∨ (k = 1 ∧ l = 3) ∨ (k = 2 ∧ l = 3) := by decide
  rcases hcases k l hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · rcases classify_aux hW hF (i := 2) (j := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun f => by simp [Fin.sum_univ_four]; ring) ha hb hak hal hbk hbl with
      ⟨ε, η, hε, hη, h⟩ | ⟨ε, η, hε, hη, h⟩
    · rw [h]; exact isParam_2031 hε hη
    · rw [h]; exact isParam_2130 hε hη
  · rcases classify_aux hW hF (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun f => by simp [Fin.sum_univ_four]; ring) ha hb hak hal hbk hbl with
      ⟨ε, η, hε, hη, h⟩ | ⟨ε, η, hε, hη, h⟩
    · rw [h]; exact isParam_1032 hε hη
    · rw [h]; exact isParam_1230 hε hη
  · rcases classify_aux hW hF (i := 1) (j := 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun f => by simp [Fin.sum_univ_four]; ring) ha hb hak hal hbk hbl with
      ⟨ε, η, hε, hη, h⟩ | ⟨ε, η, hε, hη, h⟩
    · rw [h]; exact isParam_1023 hε hη
    · rw [h]; exact isParam_1320 hε hη
  · rcases classify_aux hW hF (i := 0) (j := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun f => by simp [Fin.sum_univ_four]; ring) ha hb hak hal hbk hbl with
      ⟨ε, η, hε, hη, h⟩ | ⟨ε, η, hε, hη, h⟩
    · rw [h]; exact isParam_0132 hε hη
    · rw [h]; exact isParam_0231 hε hη
  · rcases classify_aux hW hF (i := 0) (j := 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun f => by simp [Fin.sum_univ_four]; ring) ha hb hak hal hbk hbl with
      ⟨ε, η, hε, hη, h⟩ | ⟨ε, η, hε, hη, h⟩
    · rw [h]; exact isParam_0123 hε hη
    · rw [h]; exact isParam_0321 hε hη
  · rcases classify_aux hW hF (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun f => by simp [Fin.sum_univ_four]) ha hb hak hal hbk hbl with
      ⟨ε, η, hε, hη, h⟩ | ⟨ε, η, hε, hη, h⟩
    · rw [h]; exact isParam_0213 hε hη
    · rw [h]; exact isParam_0312 hε hη

/-! ### Intersections of lines -/

/-- Index data: `i, j, k, l` are pairwise distinct and exhaust `Fin 4`. -/
structure Idx (i j k l : Fin 4) : Prop where
  perm : ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

lemma Idx.eq_zero {i j k l : Fin 4} (h : Idx i j k l) {v : Fin 4 → ℂ} (hi : v i = 0) (hj : v j = 0)
    (hk : v k = 0) (hl : v l = 0) : v = 0 := by
  funext m
  rcases h.perm m with rfl | rfl | rfl | rfl <;> assumption


/-- A vector with prescribed coordinates at four distinct indices. -/
def vec (i j k l : Fin 4) (xi xj xk xl : ℂ) : Fin 4 → ℂ :=
  fun m => if m = i then xi else if m = j then xj else if m = k then xk else
    if m = l then xl else 0

section vec

variable {i j k l : Fin 4} (h : Idx i j k l) (xi xj xk xl : ℂ)

include h

omit h in
lemma vec_i : vec i j k l xi xj xk xl i = xi := by simp [vec]

lemma vec_j : vec i j k l xi xj xk xl j = xj := by simp [vec, h.ij.symm]

lemma vec_k : vec i j k l xi xj xk xl k = xk := by simp [vec, h.ik.symm, h.jk.symm]

lemma vec_l : vec i j k l xi xj xk xl l = xl := by
  simp [vec, h.il.symm, h.jl.symm, h.kl.symm]

end vec

lemma meet_same {i j k l : Fin 4} (h : Idx i j k l) (ε η ε' η' : ℂ) :
    sol i k j l ε η ⊓ sol i k j l ε' η' ≠ ⊥ ↔ ε = ε' ∨ η = η' := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩
    rw [Submodule.mem_inf, mem_sol, mem_sol] at hv
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
    by_contra hcon
    push Not at hcon
    obtain ⟨hε, hη⟩ := hcon
    have hk : v k = 0 := by
      have : (ε - ε') * v k = 0 := by linear_combination h3 - h1
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hε)
    have hl : v l = 0 := by
      have : (η - η') * v l = 0 := by linear_combination h4 - h2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hη)
    exact hv0 (h.eq_zero (by rw [h1, hk]; ring) (by rw [h2, hl]; ring) hk hl)
  · rintro (rfl | rfl)
    · refine ⟨vec i j k l ε 0 1 0, ?_, ?_⟩
      · rw [Submodule.mem_inf, mem_sol, mem_sol]
        simp [vec_i, vec_j h, vec_k h, vec_l h]
      · intro h0
        have := congrFun h0 k
        rw [vec_k h] at this
        simp at this
    · refine ⟨vec i j k l 0 η 0 1, ?_, ?_⟩
      · rw [Submodule.mem_inf, mem_sol, mem_sol]
        simp [vec_i, vec_j h, vec_k h, vec_l h]
      · intro h0
        have := congrFun h0 l
        rw [vec_l h] at this
        simp at this

lemma meet_cross₁ {i j k l : Fin 4} (h : Idx i j k l) (ε η ε' η' : ℂ) :
    sol i k j l ε η ⊓ sol i j k l ε' η' ≠ ⊥ ↔ ε * η' = ε' * η := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩
    rw [Submodule.mem_inf, mem_sol, mem_sol] at hv
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
    have hl : v l ≠ 0 := fun hl => hv0 (h.eq_zero (by rw [h1, h4, hl]; ring)
      (by rw [h2, hl]; ring) (by rw [h4, hl]; ring) hl)
    have : (ε * η' - ε' * η) * v l = 0 := by
      linear_combination (-ε) * h4 - h1 + h3 + ε' * h2
    have := (mul_eq_zero.1 this).resolve_right hl
    linear_combination this
  · intro hc
    refine ⟨vec i j k l (ε * η') η η' 1, ?_, ?_⟩
    · rw [Submodule.mem_inf, mem_sol, mem_sol]
      simp [vec_i, vec_j h, vec_k h, vec_l h, hc]
    · intro h0
      have := congrFun h0 l
      rw [vec_l h] at this
      simp at this

lemma meet_cross₂ {i j k l : Fin 4} (h : Idx i j k l) (ε η ε' η' : ℂ) :
    sol i k j l ε η ⊓ sol i l k j ε' η' ≠ ⊥ ↔ ε' = ε * η * η' := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩
    rw [Submodule.mem_inf, mem_sol, mem_sol] at hv
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
    have hl : v l ≠ 0 := fun hl => hv0 (h.eq_zero (by rw [h3, hl]; ring) (by rw [h2, hl]; ring)
      (by rw [h4, h2, hl]; ring) hl)
    have : (ε' - ε * η * η') * v l = 0 := by
      linear_combination (-1) * h3 + h1 + ε * h4 + (ε * η') * h2
    have := (mul_eq_zero.1 this).resolve_right hl
    linear_combination this
  · intro hc
    refine ⟨vec i j k l ε' η (η' * η) 1, ?_, ?_⟩
    · rw [Submodule.mem_inf, mem_sol, mem_sol]
      simp [vec_i, vec_j h, vec_k h, vec_l h, hc]
      ring
    · intro h0
      have := congrFun h0 l
      rw [vec_l h] at this
      simp at this

lemma meet_cross₃ {i j k l : Fin 4} (h : Idx i j k l) (ε η ε' η' : ℂ) (hη : η ≠ 0) :
    sol i k j l ε η ⊓ sol i l j k ε' η' ≠ ⊥ ↔ ε * η = ε' * η' := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩
    rw [Submodule.mem_inf, mem_sol, mem_sol] at hv
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
    have hk : v k ≠ 0 := fun hk => by
      have hi : v i = 0 := by rw [h1, hk]; ring
      have hj : v j = 0 := by rw [h4, hk]; ring
      have hl : v l = 0 := by
        have : η * v l = 0 := by rw [← h2, hj]
        exact (mul_eq_zero.1 this).resolve_left hη
      exact hv0 (h.eq_zero hi hj hk hl)
    have : (ε * η - ε' * η') * v k = 0 := by
      linear_combination (-η) * h1 + η * h3 - ε' * h2 + ε' * h4
    have := (mul_eq_zero.1 this).resolve_right hk
    linear_combination this
  · intro hc
    refine ⟨vec i j k l (ε * η) (η' * η) η η', ?_, ?_⟩
    · rw [Submodule.mem_inf, mem_sol, mem_sol]
      simp [vec_i, vec_j h, vec_k h, vec_l h, hc]
      ring
    · intro h0
      have := congrFun h0 k
      rw [vec_k h] at this
      exact hη this


/-! ### The parametrized lines are lines on the surface -/

lemma Idx.sum {i j k l : Fin 4} (h : Idx i j k l) (f : Fin 4 → ℂ) :
    ∑ m, f m = f i + f j + f k + f l := by
  have hu : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    ext m
    simpa using h.perm m
  rw [hu, Finset.sum_insert (by simp [h.ij, h.ik, h.il]), Finset.sum_insert
    (by simp [h.jk, h.jl]), Finset.sum_insert (by simp [h.kl]), Finset.sum_singleton]
  ring

/-- A line on the Fermat cubic surface. -/
def IsLine (W : Submodule ℂ (Fin 4 → ℂ)) : Prop :=
  finrank ℂ W = 2 ∧ ∀ v ∈ W, ∑ m, v m ^ 3 = 0

lemma isLine_sol {i j k l : Fin 4} (h : Idx i j k l) {ε η : ℂ} (hε : ε ^ 3 = -1)
    (hη : η ^ 3 = -1) : IsLine (sol i k j l ε η) := by
  refine ⟨finrank_sol h.ij h.ik h.il h.jk h.jl _ _, fun v hv => ?_⟩
  rw [mem_sol] at hv
  obtain ⟨h1, h2⟩ := hv
  rw [h.sum, h1, h2]
  linear_combination (v k ^ 3) * hε + (v l ^ 3) * hη

lemma idx0 : Idx 0 2 1 3 := ⟨by decide, by decide, by decide, by decide, by decide, by decide,
  by decide⟩

lemma idx1 : Idx 0 1 2 3 := ⟨by decide, by decide, by decide, by decide, by decide, by decide,
  by decide⟩

lemma idx2 : Idx 0 1 3 2 := ⟨by decide, by decide, by decide, by decide, by decide, by decide,
  by decide⟩

lemma isLine_Φ (p : Fin 3) (a b : ZMod 3) : IsLine (Φ p a b) := by
  fin_cases p
  · exact isLine_sol idx0 (rt_cube a) (rt_cube b)
  · exact isLine_sol idx1 (rt_cube a) (rt_cube b)
  · exact isLine_sol idx2 (rt_cube a) (rt_cube b)

/-! ### Injectivity of the parametrization -/

lemma sol_inj {i j k l : Fin 4} (h : Idx i j k l) {ε η ε' η' : ℂ}
    (he : sol i k j l ε η = sol i k j l ε' η') : ε = ε' ∧ η = η' := by
  constructor
  · have hv : vec i j k l ε 0 1 0 ∈ sol i k j l ε η := by
      rw [mem_sol]; simp [vec_i, vec_j h, vec_k h, vec_l h]
    rw [he, mem_sol] at hv
    simpa [vec_i, vec_j h, vec_k h, vec_l h] using hv.1
  · have hv : vec i j k l 0 η 0 1 ∈ sol i k j l ε η := by
      rw [mem_sol]; simp [vec_i, vec_j h, vec_k h, vec_l h]
    rw [he, mem_sol] at hv
    simpa [vec_i, vec_j h, vec_k h, vec_l h] using hv.2

lemma sol_ne {i j k l k' j' l' : Fin 4} (h : Idx i j k l) (hk' : k' = j ∨ k' = l)
    {ε η ε' η' : ℂ} (hε : ε ≠ 0) : sol i k j l ε η ≠ sol i k' j' l' ε' η' := by
  intro he
  have hv : vec i j k l ε 0 1 0 ∈ sol i k j l ε η := by
    rw [mem_sol]; simp [vec_i, vec_j h, vec_k h, vec_l h]
  rw [he, mem_sol] at hv
  have h1 := hv.1
  rw [vec_i] at h1
  rcases hk' with rfl | rfl
  · rw [vec_j h] at h1; simp at h1; exact hε h1
  · rw [vec_l h] at h1; simp at h1; exact hε h1

lemma Φ_inj : Function.Injective (fun x : Fin 3 × ZMod 3 × ZMod 3 => Φ x.1 x.2.1 x.2.2) := by
  rintro ⟨p, a, b⟩ ⟨p', a', b'⟩ h
  simp only at h
  fin_cases p <;> fin_cases p'
  · obtain ⟨h1, h2⟩ := sol_inj idx0 h
    simp [rt_inj h1, rt_inj h2]
  · exact absurd h (sol_ne idx0 (Or.inl rfl) (rt_ne_zero a))
  · exact absurd h (sol_ne idx0 (Or.inr rfl) (rt_ne_zero a))
  · exact absurd h.symm (sol_ne idx0 (Or.inl rfl) (rt_ne_zero a'))
  · obtain ⟨h1, h2⟩ := sol_inj idx1 h
    simp [rt_inj h1, rt_inj h2]
  · exact absurd h (sol_ne idx1 (Or.inr rfl) (rt_ne_zero a))
  · exact absurd h.symm (sol_ne idx0 (Or.inr rfl) (rt_ne_zero a'))
  · exact absurd h.symm (sol_ne idx1 (Or.inr rfl) (rt_ne_zero a'))
  · obtain ⟨h1, h2⟩ := sol_inj idx2 h
    simp [rt_inj h1, rt_inj h2]

/-! ### Counting the lines -/

lemma isLine_iff {W : Submodule ℂ (Fin 4 → ℂ)} :
    IsLine W ↔ ∃ x : Fin 3 × ZMod 3 × ZMod 3, Φ x.1 x.2.1 x.2.2 = W := by
  constructor
  · intro h
    obtain ⟨p, a, b, hW⟩ := classify h.1 h.2
    exact ⟨(p, a, b), hW.symm⟩
  · rintro ⟨⟨p, a, b⟩, rfl⟩
    exact isLine_Φ p a b

/-- The Fermat cubic surface contains exactly `27` lines. -/
theorem cayley_salmon_card :
    {W : Submodule ℂ (Fin 4 → ℂ) | finrank ℂ W = 2 ∧ ∀ v ∈ W, ∑ i, v i ^ 3 = 0}.ncard = 27 := by
  have h : {W : Submodule ℂ (Fin 4 → ℂ) | finrank ℂ W = 2 ∧ ∀ v ∈ W, ∑ i, v i ^ 3 = 0} =
      Set.range (fun x : Fin 3 × ZMod 3 × ZMod 3 => Φ x.1 x.2.1 x.2.2) := by
    ext W
    exact isLine_iff
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ Φ_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, ZMod.card]

/-! ### Intersection numbers -/

lemma rt_cond₁ (a b a' b' : ZMod 3) :
    rt a * rt b' = rt a' * rt b ↔ a + b' = a' + b := by
  rw [rt_mul, rt_mul]
  exact g_inj.eq_iff

lemma rt_cond₂ (a b a' b' : ZMod 3) : rt a' = rt a * rt b * rt b' ↔ a' = a + b + b' := by
  have h : rt a * rt b * rt b' = rt (a + b + b') := by
    rw [rt_mul]
    unfold rt
    rw [g_add (a + b) b']
    ring
  rw [h]
  exact rt_inj.eq_iff

/-- Whether the lines `Φ x` and `Φ y` meet, in terms of the parameters. -/
def meetB (x y : Fin 3 × ZMod 3 × ZMod 3) : Bool :=
  match x.1.val, y.1.val with
  | 0, 0 => decide (x.2.1 = y.2.1 ∨ x.2.2 = y.2.2)
  | 1, 1 => decide (x.2.1 = y.2.1 ∨ x.2.2 = y.2.2)
  | 2, 2 => decide (x.2.1 = y.2.1 ∨ x.2.2 = y.2.2)
  | 0, 1 => decide (x.2.1 + y.2.2 = y.2.1 + x.2.2)
  | 0, 2 => decide (y.2.1 = x.2.1 + x.2.2 + y.2.2)
  | 1, 2 => decide (x.2.1 + x.2.2 = y.2.1 + y.2.2)
  | 1, 0 => decide (y.2.1 + x.2.2 = x.2.1 + y.2.2)
  | 2, 0 => decide (x.2.1 = y.2.1 + y.2.2 + x.2.2)
  | 2, 1 => decide (y.2.1 + y.2.2 = x.2.1 + x.2.2)
  | _, _ => false

lemma meet_iff (x y : Fin 3 × ZMod 3 × ZMod 3) :
    Φ x.1 x.2.1 x.2.2 ⊓ Φ y.1 y.2.1 y.2.2 ≠ ⊥ ↔ meetB x y = true := by
  obtain ⟨p, a, b⟩ := x
  obtain ⟨p', a', b'⟩ := y
  fin_cases p <;> fin_cases p'
  · simp only [Φ, meetB]
    rw [meet_same idx0]
    simp [rt_inj.eq_iff]
  · simp only [Φ, meetB]
    rw [meet_cross₁ idx0, rt_cond₁]
    simp
  · simp only [Φ, meetB]
    rw [meet_cross₂ idx0, rt_cond₂]
    simp
  · simp only [Φ, meetB]
    rw [inf_comm, meet_cross₁ idx0, rt_cond₁]
    simp
  · simp only [Φ, meetB]
    rw [meet_same idx1]
    simp [rt_inj.eq_iff]
  · simp only [Φ, meetB]
    rw [meet_cross₃ idx1 _ _ _ _ (rt_ne_zero b), rt_mul, rt_mul, g_inj.eq_iff]
    simp
  · simp only [Φ, meetB]
    rw [inf_comm, meet_cross₂ idx0, rt_cond₂]
    simp
  · simp only [Φ, meetB]
    rw [inf_comm, meet_cross₃ idx1 _ _ _ _ (rt_ne_zero b'), rt_mul, rt_mul, g_inj.eq_iff]
    simp
  · simp only [Φ, meetB]
    rw [meet_same idx2]
    simp [rt_inj.eq_iff]

lemma meetB_count (x : Fin 3 × ZMod 3 × ZMod 3) :
    (Finset.univ.filter (fun y : Fin 3 × ZMod 3 × ZMod 3 => y ≠ x ∧ meetB x y = true)).card =
      10 := by
  revert x
  decide

/-- Every line on the Fermat cubic surface meets exactly `10` other lines on the surface. -/
theorem cayley_salmon_meet {W : Submodule ℂ (Fin 4 → ℂ)} (hW : finrank ℂ W = 2)
    (hF : ∀ v ∈ W, ∑ i, v i ^ 3 = 0) :
    {W' : Submodule ℂ (Fin 4 → ℂ) | (finrank ℂ W' = 2 ∧ ∀ v ∈ W', ∑ i, v i ^ 3 = 0) ∧
      W' ≠ W ∧ W ⊓ W' ≠ ⊥}.ncard = 10 := by
  obtain ⟨x, rfl⟩ := isLine_iff.1 ⟨hW, hF⟩
  have h : {W' : Submodule ℂ (Fin 4 → ℂ) | (finrank ℂ W' = 2 ∧ ∀ v ∈ W', ∑ i, v i ^ 3 = 0) ∧
      W' ≠ Φ x.1 x.2.1 x.2.2 ∧ Φ x.1 x.2.1 x.2.2 ⊓ W' ≠ ⊥} =
      (fun y : Fin 3 × ZMod 3 × ZMod 3 => Φ y.1 y.2.1 y.2.2) ''
        ↑(Finset.univ.filter (fun y : Fin 3 × ZMod 3 × ZMod 3 => y ≠ x ∧ meetB x y = true)) := by
    ext W'
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, hne, hmeet⟩
      obtain ⟨y, rfl⟩ := isLine_iff.1 hl
      refine ⟨y, ⟨fun hy => hne (by rw [hy]), (meet_iff x y).1 hmeet⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hmeet⟩, rfl⟩
      refine ⟨isLine_Φ y.1 y.2.1 y.2.2, fun h => hy (Φ_inj h), (meet_iff x y).2 hmeet⟩
  rw [h, Set.ncard_image_of_injective _ Φ_inj, Set.ncard_coe_finset]
  exact meetB_count x

/-- The Cayley-Salmon theorem: the smooth Fermat cubic surface `x₀³ + x₁³ + x₂³ + x₃³ = 0` in
`ℙ³(ℂ)` contains exactly `27` lines (projective lines are the `2`-dimensional subspaces of
`ℂ⁴`), and each of them meets exactly `10` of the others. -/
theorem cayley_salmon :
    {W : Submodule ℂ (Fin 4 → ℂ) | finrank ℂ W = 2 ∧ ∀ v ∈ W, ∑ i, v i ^ 3 = 0}.ncard = 27 ∧
    ∀ W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ W = 2 → (∀ v ∈ W, ∑ i, v i ^ 3 = 0) →
      {W' : Submodule ℂ (Fin 4 → ℂ) | (finrank ℂ W' = 2 ∧ ∀ v ∈ W', ∑ i, v i ^ 3 = 0) ∧
        W' ≠ W ∧ W ⊓ W' ≠ ⊥}.ncard = 10 :=
  ⟨cayley_salmon_card, fun _ hW hF => cayley_salmon_meet hW hF⟩

end CayleySalmon
