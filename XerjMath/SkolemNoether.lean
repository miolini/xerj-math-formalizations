module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

namespace SkolemNoether

open Matrix

/-- **Skolem-Noether theorem for matrix algebras**: every `K`-algebra automorphism
`φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K` over a field `K` is inner,
i.e. there exists an invertible matrix `u : (Matrix (Fin n) (Fin n) K)ˣ` such that
`φ M = u * M * u⁻¹` for all `M`. -/
theorem skolem_noether_matrix_aut {K : Type*} [Field K] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ u : (Matrix (Fin n) (Fin n) K)ˣ, ∀ M, φ M = (u : Matrix (Fin n) (Fin n) K) * M * u⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, fun M => ?_⟩
    exact Subsingleton.elim _ _
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) K := fun i j => Matrix.single i j 1
  have hE_ne : E i₀ i₀ ≠ 0 := by
    intro h0
    have h0' := congrFun (congrFun h0 i₀) i₀
    simp [E] at h0'
  have hφE_ne : φ (E i₀ i₀) ≠ 0 := by
    intro h0
    apply hE_ne
    exact φ.injective (by simpa using h0)
  have h_exists : ∃ r s : Fin n, φ (E i₀ i₀) r s ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hφE_ne
    ext r s
    exact h_all r s
  obtain ⟨r, s, hrs⟩ := h_exists
  let U : Matrix (Fin n) (Fin n) K := ∑ i : Fin n, φ (E i i₀) * E s i
  let V : Matrix (Fin n) (Fin n) K := ∑ j : Fin n, E j r * φ (E i₀ j)
  have hE_mul : ∀ i j k l : Fin n, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    ext x y
    simp only [E, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single j (fun t _ ht => by simp [ht.symm]) (by simp)]
      by_cases hix : i = x <;> by_cases hly : l = y <;> simp [hix, hly]
    · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hjt : j = t
      · subst hjt; simp [Ne.symm hjk]
      · simp [hjt]
  have h_comm_E : ∀ j k : Fin n, φ (E j k) * U = U * E j k := by
    intro j k
    have h_lhs : φ (E j k) * U = φ (E j i₀) * E s k := by
      dsimp only [U]
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, φ (E j k) * (φ (E i i₀) * E s i)
          = ∑ i : Fin n, φ (E j k * E i i₀) * E s i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_assoc, ← map_mul]
        _ = ∑ i : Fin n, (if k = i then φ (E j i₀) * E s i else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hE_mul]
              split_ifs <;> simp
        _ = φ (E j i₀) * E s k := by simp
    have h_rhs : U * E j k = φ (E j i₀) * E s k := by
      dsimp only [U]
      rw [Finset.sum_mul]
      calc ∑ i : Fin n, (φ (E i i₀) * E s i) * E j k
          = ∑ i : Fin n, φ (E i i₀) * (E s i * E j k) := by
              refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        _ = ∑ i : Fin n, (if i = j then φ (E i i₀) * E s k else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hE_mul]
              split_ifs <;> simp
        _ = φ (E j i₀) * E s k := by simp
    rw [h_lhs, h_rhs]
  have h_comm : ∀ M : Matrix (Fin n) (Fin n) K, φ M * U = U * M := by
    intro M
    have hM : M = ∑ j : Fin n, ∑ k : Fin n, M j k • E j k := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single,
        Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b] <;> simp
      · intro x _ hx; simp [hx]
      · simp
    conv_lhs => rw [hM]
    conv_rhs => rw [hM]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h_comm_E j k]
  let c : K := φ (E i₀ i₀) r s
  have hc : c ≠ 0 := hrs
  have hVU : (c⁻¹ • V) * U = 1 := by
    have h_prod : V * U = c • (1 : Matrix (Fin n) (Fin n) K) := by
      dsimp only [V, U]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      calc ∑ j : Fin n, ∑ i : Fin n, (E j r * φ (E i₀ j)) * (φ (E i i₀) * E s i)
          = ∑ j : Fin n, ∑ i : Fin n, E j r * φ (E i₀ j * E i i₀) * E s i := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [mul_assoc (E j r), ← mul_assoc (φ (E i₀ j)), ← map_mul, ← mul_assoc]
        _ = ∑ j : Fin n, ∑ i : Fin n,
              (if j = i then E j r * φ (E i₀ i₀) * E s i else 0) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hE_mul]
              split_ifs <;> simp
        _ = ∑ i : Fin n, E i r * φ (E i₀ i₀) * E s i := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ i : Fin n, c • E i i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ext a b
              have h_sand : (E i r * φ (E i₀ i₀) * E s i) a b =
                  if i = a ∧ i = b then φ (E i₀ i₀) r s else 0 := by
                simp only [E, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
                rw [Finset.sum_eq_single s]
                · rw [Finset.sum_eq_single r]
                  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
                  · intro x _ hx; simp [hx.symm]
                  · simp
                · intro x _ hx; simp [hx.symm]
                · simp
              rw [h_sand]
              by_cases ha : i = a <;> by_cases hb : i = b
              · subst ha hb; simp [E, c, Matrix.single, Matrix.of_apply]
              · simp [E, c, Matrix.single, Matrix.of_apply, ha]
              · simp [E, c, Matrix.single, Matrix.of_apply, hb]
              · simp [E, c, Matrix.single, Matrix.of_apply, ha, hb]
        _ = c • (1 : Matrix (Fin n) (Fin n) K) := by
              ext a b
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single,
                Matrix.of_apply, Matrix.one_apply]
              by_cases hab : a = b
              · simp [hab]
              · simp only [hab, ↓reduceIte, mul_zero]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxa : x = a <;> simp [hxa, hab]
    rw [smul_mul_assoc, h_prod, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hUV : U * (c⁻¹ • V) = 1 := mul_eq_one_comm.mp hVU
  let u : (Matrix (Fin n) (Fin n) K)ˣ := ⟨U, c⁻¹ • V, hUV, hVU⟩
  refine ⟨u, fun M => ?_⟩
  have h_eq : φ M * (u : Matrix (Fin n) (Fin n) K) = (u : Matrix (Fin n) (Fin n) K) * M :=
    h_comm M
  calc φ M = φ M * (u : Matrix (Fin n) (Fin n) K) * u⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (u : Matrix (Fin n) (Fin n) K) * M * u⁻¹ := by rw [h_eq]

private def VecMod {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (_f : A →ₐ[K] Matrix (Fin n) (Fin n) K) : Type _ :=
  Fin n → K

section VecMod

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
  (f : A →ₐ[K] Matrix (Fin n) (Fin n) K)

private instance : AddCommGroup (VecMod f) := inferInstanceAs (AddCommGroup (Fin n → K))

private instance : Module A (VecMod f) where
  smul a v := (f a).mulVec (v : Fin n → K)
  one_smul v := by
    let v' : Fin n → K := v
    change (f 1).mulVec v' = v'
    rw [map_one, Matrix.one_mulVec]
  mul_smul a b v := by
    let v' : Fin n → K := v
    change (f (a * b)).mulVec v' = (f a).mulVec ((f b).mulVec v')
    rw [map_mul, Matrix.mulVec_mulVec]
  smul_zero a := Matrix.mulVec_zero (f a)
  smul_add a u v := Matrix.mulVec_add (f a) u v
  add_smul a b v := by
    let v' : Fin n → K := v
    change (f (a + b)).mulVec v' = (f a).mulVec v' + (f b).mulVec v'
    rw [map_add, Matrix.add_mulVec]
  zero_smul v := by
    let v' : Fin n → K := v
    change (f 0).mulVec v' = 0
    rw [map_zero, Matrix.zero_mulVec]

private instance : Module K (VecMod f) := inferInstanceAs (Module K (Fin n → K))

private instance : IsScalarTower K A (VecMod f) where
  smul_assoc c a v := by
    let v' : Fin n → K := v
    change (f (c • a)).mulVec v' = c • ((f a).mulVec v')
    rw [map_smul, Matrix.smul_mulVec]

end VecMod

/-- **Skolem-Noether theorem (general simple algebra homomorphism form)**: for any
finite-dimensional simple `K`-algebra `A` over a field `K`, any two `K`-algebra homomorphisms
`f, g : A →ₐ[K] Matrix (Fin n) (Fin n) K` are conjugate by an invertible matrix `u`. -/
theorem skolem_noether_simple_algebra {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [Module.Finite K A] {n : ℕ}
    (f g : A →ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ u : (Matrix (Fin n) (Fin n) K)ˣ,
      ∀ a : A, g a = (u : Matrix (Fin n) (Fin n) K) * f a * u⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, fun a => ?_⟩
    exact Subsingleton.elim _ _
  have : IsArtinian K A := inferInstance
  have : IsArtinianRing A := isArtinian_of_tower K (M := A) inferInstance
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have : Nontrivial (VecMod f) := inferInstanceAs (Nontrivial (Fin n → K))
  have : Nontrivial (VecMod g) := inferInstanceAs (Nontrivial (Fin n → K))
  have : Module.Finite K (VecMod f) := inferInstanceAs (Module.Finite K (Fin n → K))
  have : Module.Finite K (VecMod g) := inferInstanceAs (Module.Finite K (Fin n → K))
  have : Module.Finite A (VecMod f) := Module.Finite.of_restrictScalars_finite K A (VecMod f)
  have : Module.Finite A (VecMod g) := Module.Finite.of_restrictScalars_finite K A (VecMod g)
  obtain ⟨kf, hkf, Sf, hSf, ⟨ef⟩⟩ := (IsSimpleRing.isIsotypic A (VecMod f)).linearEquiv_fun
  obtain ⟨kg, hkg, Sg, hSg, ⟨eg⟩⟩ := (IsSimpleRing.isIsotypic A (VecMod g)).linearEquiv_fun
  obtain ⟨eS⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule A Sf Sg
  have : Module.Finite K Sf := by
    have : Module.Finite K (Fin kf → Sf) := (ef.restrictScalars K).finiteDimensional
    exact Module.Finite.of_injective (LinearMap.pi fun _ : Fin kf => LinearMap.id)
      (fun x y h => congrFun h ⟨0, hkf.pos⟩)
  have : Module.Finite K Sg := (eS.restrictScalars K).finiteDimensional
  have h_dim_S : Module.finrank K Sf = Module.finrank K Sg :=
    (eS.restrictScalars K).finrank_eq
  have h_dim_f : Module.finrank K (VecMod f) = kf * Module.finrank K Sf := by
    rw [(ef.restrictScalars K).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  have h_dim_g : Module.finrank K (VecMod g) = kg * Module.finrank K Sg := by
    rw [(eg.restrictScalars K).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  have h_dim_n_f : Module.finrank K (VecMod f) = n := Module.finrank_fin_fun K
  have h_dim_n_g : Module.finrank K (VecMod g) = n := Module.finrank_fin_fun K
  have h_S_pos : 0 < Module.finrank K Sf := by
    have : Nontrivial Sf := IsSimpleModule.nontrivial A Sf
    exact Module.finrank_pos
  have hk_eq : kf = kg := by
    have h_mul : kf * Module.finrank K Sf = kg * Module.finrank K Sf := by
      calc kf * Module.finrank K Sf = Module.finrank K (VecMod f) := h_dim_f.symm
        _ = n := h_dim_n_f
        _ = Module.finrank K (VecMod g) := h_dim_n_g.symm
        _ = kg * Module.finrank K Sg := h_dim_g
        _ = kg * Module.finrank K Sf := by rw [h_dim_S]
    exact Nat.eq_of_mul_eq_mul_right h_S_pos h_mul
  subst hk_eq
  let e_fg : VecMod f ≃ₗ[A] VecMod g :=
    ef.trans ((LinearEquiv.piCongrRight fun _ => eS).trans eg.symm)
  let T : (Fin n → K) ≃ₗ[K] (Fin n → K) := e_fg.restrictScalars K
  let u_mat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' T.toLinearMap
  let v_mat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' T.symm.toLinearMap
  have huv : u_mat * v_mat = 1 := by
    rw [← LinearMap.toMatrix'_mul,
      show T.toLinearMap * T.symm.toLinearMap = 1 from
        LinearMap.ext fun w => T.apply_symm_apply w,
      LinearMap.toMatrix'_one]
  have hvu : v_mat * u_mat = 1 := by
    rw [← LinearMap.toMatrix'_mul,
      show T.symm.toLinearMap * T.toLinearMap = 1 from
        LinearMap.ext fun w => T.symm_apply_apply w,
      LinearMap.toMatrix'_one]
  let u : (Matrix (Fin n) (Fin n) K)ˣ := ⟨u_mat, v_mat, huv, hvu⟩
  refine ⟨u, fun a => ?_⟩
  have h_comm : (u : Matrix (Fin n) (Fin n) K) * f a = g a * u := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun w => ?_
    change (u_mat * f a).mulVec w = (g a * u_mat).mulVec w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hu_lin : Matrix.mulVecLin u_mat = T.toLinearMap :=
      LinearMap.mulVecLin_toMatrix' T.toLinearMap
    have h1 : u_mat.mulVec ((f a).mulVec w) = T ((f a).mulVec w) := by
      rw [← Matrix.mulVecLin_apply]
      exact congrFun (congrArg DFunLike.coe hu_lin) ((f a).mulVec w)
    have h2 : u_mat.mulVec w = T w := by
      rw [← Matrix.mulVecLin_apply]
      exact congrFun (congrArg DFunLike.coe hu_lin) w
    rw [h1, h2]
    exact e_fg.map_smul a w
  calc g a = g a * (u : Matrix (Fin n) (Fin n) K) * u⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (u : Matrix (Fin n) (Fin n) K) * f a * u⁻¹ := by rw [← h_comm]

end SkolemNoether
