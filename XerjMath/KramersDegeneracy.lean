module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace KramersDegeneracy

open scoped InnerProductSpace ComplexConjugate

/-- An antiunitary operator `T : H → H` on a complex inner product space `H`. -/
structure Antiunitary (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toFun : H → H
  map_add' : ∀ x y : H, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : ℂ) (x : H), toFun (c • x) = conj c • toFun x
  inner_map' : ∀ x y : H, ⟪toFun x, toFun y⟫_ℂ = ⟪y, x⟫_ℂ

instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    CoeFun (Antiunitary H) (fun _ => H → H) where
  coe := Antiunitary.toFun

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma antiunitary_map_neg (T : Antiunitary H) (x : H) : T (-x) = -T x := by
  have h := T.map_smul' (-1) x
  simpa using h

lemma antiunitary_norm_sq (T : Antiunitary H) (x : H) :
    ⟪T x, T x⟫_ℂ = ⟪x, x⟫_ℂ :=
  T.inner_map' x x

/-- **Kramers' orthogonality**:
For any antiunitary operator `T` with `T (T x) = -x` (half-integer spin time-reversal),
`⟪x, T x⟫_ℂ = 0` for all `x : H`. -/
theorem kramers_orthogonality (T : Antiunitary H) (hT2 : ∀ x : H, T (T x) = -x) (x : H) :
    ⟪x, T x⟫_ℂ = 0 := by
  have h1 : ⟪x, T x⟫_ℂ = ⟪T (T x), T x⟫_ℂ := (T.inner_map' (T x) x).symm
  rw [hT2 x, inner_neg_left] at h1
  have h2 : (2 : ℂ) * ⟪x, T x⟫_ℂ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For a linear operator `A` commuting with `T` and any real eigenvalue `λ : ℝ`,
the eigenspace `Module.End.eigenspace A (λ : ℂ)` is `T`-invariant. -/
theorem eigenspace_invariant (T : Antiunitary H) (A : H →ₗ[ℂ] H)
    (hcomm : ∀ x : H, A (T x) = T (A x)) (lam : ℝ)
    {v : H} (hv : v ∈ Module.End.eigenspace A (lam : ℂ)) :
    T v ∈ Module.End.eigenspace A (lam : ℂ) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [hcomm v, hv, T.map_smul', Complex.conj_ofReal]

/-- Orthogonal complement of `{v, T v}` inside a `T`-invariant subspace `W` is `T`-invariant. -/
private def perpInSubspace (W : Submodule ℂ H) (u₁ u₂ : H) : Submodule ℂ H where
  carrier := {w : H | w ∈ W ∧ ⟪u₁, w⟫_ℂ = 0 ∧ ⟪u₂, w⟫_ℂ = 0}
  add_mem' {x y} hx hy := ⟨W.add_mem hx.1 hy.1,
    by rw [inner_add_right, hx.2.1, hy.2.1, add_zero],
    by rw [inner_add_right, hx.2.2, hy.2.2, add_zero]⟩
  zero_mem' := ⟨W.zero_mem, inner_zero_right _, inner_zero_right _⟩
  smul_mem' c {x} hx := ⟨W.smul_mem c hx.1,
    by rw [inner_smul_right, hx.2.1, mul_zero],
    by rw [inner_smul_right, hx.2.2, mul_zero]⟩

/-- Any finite-dimensional `T`-invariant subspace `W` (with `T² = -I`) has even complex dimension. -/
theorem even_finrank_of_invariant (T : Antiunitary H) (hT2 : ∀ x : H, T (T x) = -x)
    (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW : ∀ v ∈ W, T v ∈ W) :
    Even (Module.finrank ℂ W) := by
  suffices h : ∀ n : ℕ, ∀ W : Submodule ℂ H, [FiniteDimensional ℂ W] →
      (∀ v ∈ W, T v ∈ W) → Module.finrank ℂ W = n → Even n by
    exact h (Module.finrank ℂ W) W hW rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hW_inv hn
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, rfl⟩
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hn
      exact hn0 hn.symm
    obtain ⟨v, hv_W, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
    have hTv_W : T v ∈ W := hW_inv v hv_W
    have h_orth : ⟪v, T v⟫_ℂ = 0 := kramers_orthogonality T hT2 v
    have h_norm_v : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv_ne
    have h_norm_Tv : ⟪T v, T v⟫_ℂ = ⟪v, v⟫_ℂ := T.inner_map' v v
    have hTv_ne : T v ≠ 0 := fun h => h_norm_v (by rw [← h_norm_Tv, h, inner_zero_left])
    have hTv_v : ⟪T v, v⟫_ℂ = 0 := by
      rw [← inner_conj_symm (T v) v, h_orth, map_zero]
    let P : Submodule ℂ H := Submodule.span ℂ ({v, T v} : Set H)
    let W' : Submodule ℂ H := perpInSubspace W v (T v)
    have hP_le : P ≤ W := Submodule.span_le.mpr (Set.pair_subset hv_W hTv_W)
    have hW'_le : W' ≤ W := fun w hw => hw.1
    have hW'_inv : ∀ w ∈ W', T w ∈ W' := by
      intro w hw
      refine ⟨hW_inv w hw.1, ?_, ?_⟩
      · have h1 : ⟪v, T w⟫_ℂ = ⟪T (T w), T v⟫_ℂ := (T.inner_map' (T w) v).symm
        rw [hT2 w, inner_neg_left, ← inner_conj_symm w (T v), hw.2.2, map_zero, neg_zero] at h1
        exact h1
      · have h1 : ⟪T v, T w⟫_ℂ = ⟪w, v⟫_ℂ := T.inner_map' v w
        rw [← inner_conj_symm w v, hw.2.1, map_zero] at h1
        exact h1
    have h_disj : P ⊓ W' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxP, hxW'⟩
      change x ∈ P at hxP
      dsimp only [P] at hxP
      rw [Submodule.mem_span_pair] at hxP
      rcases hxP with ⟨a, b, rfl⟩
      have h1 : ⟪v, a • v + b • T v⟫_ℂ = 0 := hxW'.2.1
      rw [inner_add_right, inner_smul_right, inner_smul_right, h_orth, mul_zero, add_zero] at h1
      have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right h_norm_v
      have h2 : ⟪T v, a • v + b • T v⟫_ℂ = 0 := hxW'.2.2
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        hTv_v, mul_zero, zero_add, h_norm_Tv] at h2
      have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right h_norm_v
      simp [ha, hb]
    have h_sup : P ⊔ W' = W := by
      refine le_antisymm (sup_le hP_le hW'_le) ?_
      intro w hw
      let a : ℂ := ⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ
      let b : ℂ := ⟪T v, w⟫_ℂ / ⟪v, v⟫_ℂ
      let r : H := w - (a • v + b • T v)
      have hr_W : r ∈ W := W.sub_mem hw (hP_le (Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩))
      have hr_1 : ⟪v, r⟫_ℂ = 0 := by
        simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h_orth, mul_zero, add_zero]
        simp only [a, div_mul_cancel₀ _ h_norm_v, sub_self]
      have hr_2 : ⟪T v, r⟫_ℂ = 0 := by
        simp only [r, inner_sub_right, inner_add_right, inner_smul_right,
          hTv_v, mul_zero, zero_add, h_norm_Tv]
        simp only [b, div_mul_cancel₀ _ h_norm_v, sub_self]
      have hr_W' : r ∈ W' := ⟨hr_W, hr_1, hr_2⟩
      have hp_P : a • v + b • T v ∈ P := Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
      have hw_eq : w = (a • v + b • T v) + r := by
        simp only [r]
        abel
      rw [hw_eq]
      exact Submodule.add_mem_sup hp_P hr_W'
    have h_lin_indep : LinearIndependent ℂ ![v, T v] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h_eq : c 0 • v + c 1 • T v = 0 := by
        simpa [Fin.sum_univ_two] using hc
      have h1 : ⟪v, c 0 • v + c 1 • T v⟫_ℂ = 0 := by rw [h_eq, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, h_orth, mul_zero, add_zero] at h1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right h_norm_v
      have h2 : ⟪T v, c 0 • v + c 1 • T v⟫_ℂ = 0 := by rw [h_eq, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        hTv_v, mul_zero, zero_add, h_norm_Tv] at h2
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h2).resolve_right h_norm_v
      fin_cases i <;> assumption
    have hP_finrank : Module.finrank ℂ P = 2 := by
      have h_range : ({v, T v} : Set H) = Set.range ![v, T v] := by
        ext y
        simp [or_comm]
      have h_eq : P = Submodule.span ℂ (Set.range ![v, T v]) := by
        dsimp only [P]
        rw [h_range]
      rw [h_eq, finrank_span_eq_card h_lin_indep, Fintype.card_fin]
    have : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le hP_le
    have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hW'_le
    have h_dim_sum := Submodule.finrank_sup_add_finrank_inf_eq P W'
    rw [h_sup, h_disj, finrank_bot, add_zero, hP_finrank, hn] at h_dim_sum
    have hm_lt : Module.finrank ℂ W' < n := by omega
    have hm_even : Even (Module.finrank ℂ W') := ih (Module.finrank ℂ W') hm_lt W' hW'_inv rfl
    rcases hm_even with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    omega

/-- **Kramers' degeneracy theorem**:
If `A : H →ₗ[ℂ] H` commutes with an antiunitary operator `T` satisfying `T² = -I`,
then for any real eigenvalue `λ : ℝ` whose eigenspace `V_λ` is finite-dimensional,
`Module.finrank ℂ V_λ` is even. -/
theorem kramers_degeneracy (T : Antiunitary H) (hT2 : ∀ x : H, T (T x) = -x)
    (A : H →ₗ[ℂ] H) (hcomm : ∀ x : H, A (T x) = T (A x)) (lam : ℝ)
    [FiniteDimensional ℂ (Module.End.eigenspace A (lam : ℂ))] :
    Even (Module.finrank ℂ (Module.End.eigenspace A (lam : ℂ))) :=
  even_finrank_of_invariant T hT2 (Module.End.eigenspace A (lam : ℂ))
    fun _ hv => eigenspace_invariant T A hcomm lam hv

/-- **Kramers' double degeneracy corollary**:
Every non-trivial finite-dimensional eigenspace of a `T`-symmetric Hamiltonian at a real
eigenvalue `λ` has dimension at least `2`. -/
theorem kramers_degeneracy_at_least_two (T : Antiunitary H) (hT2 : ∀ x : H, T (T x) = -x)
    (A : H →ₗ[ℂ] H) (hcomm : ∀ x : H, A (T x) = T (A x)) (lam : ℝ)
    [FiniteDimensional ℂ (Module.End.eigenspace A (lam : ℂ))]
    (hne : Module.End.eigenspace A (lam : ℂ) ≠ ⊥) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace A (lam : ℂ)) := by
  have h_even := kramers_degeneracy T hT2 A hcomm lam
  have h_pos : 0 < Module.finrank ℂ (Module.End.eigenspace A (lam : ℂ)) :=
    Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  rcases h_even with ⟨m, hm⟩
  omega

end

end KramersDegeneracy
