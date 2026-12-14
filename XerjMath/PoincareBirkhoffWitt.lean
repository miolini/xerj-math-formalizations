module

public import Mathlib

/-!
# Poincaré-Birkhoff-Witt Theorem

This file formalizes the Poincaré-Birkhoff-Witt (PBW) theorem for the universal enveloping
algebra `UniversalEnvelopingAlgebra R L` of a Lie algebra `L` over a commutative ring `R`
(assuming `L` is a free `R`-module with an ordered basis `b : Module.Basis I R L`, `[LinearOrder I]`):

1. **PBW filtration** (`pbwFiltration R L n`): the ascending `R`-module filtration on
   `UniversalEnvelopingAlgebra R L` by word length in `ι R '' Set.univ`.
2. **Associated graded algebra** (`GrU R L`, `gr_mul_comm`, `grSymMap_surjective`):
   the associated graded algebra `⨁ n, F_n / F_{n-1}` is commutative, and the canonical
   homomorphism `MvPolynomial I R →ₐ[R] GrU R L` from the symmetric algebra is surjective.
3. **PBW basis theorem** (`pbwMonomial`, `pbwMonomial_span`, `pbwMonomial_linearIndependent`,
   `pbw_basis`): the ordered monomials `∏ i ∈ sort(supp α), (ι R (b i))^(α i)` form an
   `R`-module basis of `UniversalEnvelopingAlgebra R L`.
-/

public section

namespace PoincareBirkhoffWitt

section Filtration

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `n`-th filtered piece `F_n` of the PBW filtration on `UniversalEnvelopingAlgebra R L`,
spanned by products of at most `n` elements of `ι R '' Set.univ`. -/
def pbwFiltration : ∀ _n : ℕ, Submodule R (UniversalEnvelopingAlgebra R L)
  | 0 => Submodule.span R {1}
  | n + 1 =>
    pbwFiltration n ⊔
      Submodule.span R { a | ∃ x : L, ∃ y ∈ pbwFiltration n, a = UniversalEnvelopingAlgebra.ι R x * y }

lemma pbwFiltration_mono {m n : ℕ} (h : m ≤ n) :
    pbwFiltration R L m ≤ pbwFiltration R L n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih le_sup_left

lemma one_mem_pbwFiltration (n : ℕ) : (1 : UniversalEnvelopingAlgebra R L) ∈ pbwFiltration R L n :=
  pbwFiltration_mono R L (Nat.zero_le n) (Submodule.subset_span rfl)

lemma ι_mul_mem_pbwFiltration {n : ℕ} (x : L) {y : UniversalEnvelopingAlgebra R L}
    (hy : y ∈ pbwFiltration R L n) :
    UniversalEnvelopingAlgebra.ι R x * y ∈ pbwFiltration R L (n + 1) :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨x, y, hy, rfl⟩)

lemma ι_mem_pbwFiltration_one (x : L) :
    UniversalEnvelopingAlgebra.ι R x ∈ pbwFiltration R L 1 := by
  simpa only [mul_one] using ι_mul_mem_pbwFiltration R L x (one_mem_pbwFiltration R L 0)

lemma mul_mem_pbwFiltration {m n : ℕ} {a b : UniversalEnvelopingAlgebra R L}
    (ha : a ∈ pbwFiltration R L m) (hb : b ∈ pbwFiltration R L n) :
    a * b ∈ pbwFiltration R L (m + n) := by
  induction m generalizing a with
  | zero =>
    rw [pbwFiltration, Submodule.mem_span_singleton] at ha
    rcases ha with ⟨r, rfl⟩
    rw [Algebra.smul_mul_assoc, one_mul, zero_add]
    exact Submodule.smul_mem _ r hb
  | succ m ih =>
    rw [pbwFiltration, Submodule.mem_sup] at ha
    rcases ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rw [add_mul]
    refine Submodule.add_mem _ (pbwFiltration_mono R L (by omega) (ih ha₁)) ?_
    induction ha₂ using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨x, y, hy, rfl⟩
      rw [mul_assoc, Nat.succ_add]
      exact ι_mul_mem_pbwFiltration R L x (ih hy)
    | zero =>
      rw [zero_mul]
      exact Submodule.zero_mem _
    | add u v _ _ ihu ihv =>
      rw [add_mul]
      exact Submodule.add_mem _ ihu ihv
    | smul r u _ ihu =>
      rw [Algebra.smul_mul_assoc]
      exact Submodule.smul_mem _ r ihu

lemma iSup_pbwFiltration : ⨆ n : ℕ, pbwFiltration R L n = ⊤ := by
  rw [eq_top_iff]
  intro a _
  let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
    { carrier := { x | ∃ n, x ∈ pbwFiltration R L n }
      mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, mul_mem_pbwFiltration R L hm hn⟩
      one_mem' := ⟨0, one_mem_pbwFiltration R L 0⟩
      add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ =>
        ⟨max m n, Submodule.add_mem _
          (pbwFiltration_mono R L (le_max_left m n) hm)
          (pbwFiltration_mono R L (le_max_right m n) hn)⟩
      zero_mem' := ⟨0, Submodule.zero_mem _⟩
      algebraMap_mem' := fun r => ⟨0, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (one_mem_pbwFiltration R L 0)⟩ }
  have hS : ∀ x : UniversalEnvelopingAlgebra R L, x ∈ S := by
    intro x
    induction x using Quotient.inductionOn with
    | h t =>
      change (UniversalEnvelopingAlgebra.mkAlgHom R L) t ∈ S
      induction t using TensorAlgebra.induction with
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact S.algebraMap_mem r
      | ι x =>
        exact ⟨1, ι_mem_pbwFiltration_one R L x⟩
      | mul a b iha ihb =>
        rw [map_mul]
        exact S.mul_mem iha ihb
      | add a b iha ihb =>
        rw [map_add]
        exact S.add_mem iha ihb
  obtain ⟨n, hn⟩ := hS a
  exact Submodule.mem_iSup_of_mem n hn

lemma commutator_ι_mem_pbwFiltration_one (x y : L) :
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
      UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x ∈ pbwFiltration R L 1 := by
  let : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  have h : UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
        UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x := by
    rw [LieHom.map_lie]
    rfl
  rw [← h]
  exact ι_mem_pbwFiltration_one R L ⁅x, y⁆

lemma commutator_mem_pbwFiltration {m n : ℕ} {a b : UniversalEnvelopingAlgebra R L}
    (ha : a ∈ pbwFiltration R L m) (hb : b ∈ pbwFiltration R L n) :
    a * b - b * a ∈ pbwFiltration R L (m + n - 1) := by
  induction m generalizing a b n with
  | zero =>
    rw [pbwFiltration, Submodule.mem_span_singleton] at ha
    rcases ha with ⟨r, rfl⟩
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
    exact Submodule.zero_mem _
  | succ m ihm =>
    rw [pbwFiltration, Submodule.mem_sup] at ha
    rcases ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    have h1 : a₁ * b - b * a₁ ∈ pbwFiltration R L (m + 1 + n - 1) :=
      pbwFiltration_mono R L (by omega) (ihm ha₁ hb)
    have h2 : a₂ * b - b * a₂ ∈ pbwFiltration R L (m + 1 + n - 1) := by
      induction ha₂ using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨x, y, hy, rfl⟩
        have h_id : UniversalEnvelopingAlgebra.ι R x * y * b -
            b * (UniversalEnvelopingAlgebra.ι R x * y) =
            UniversalEnvelopingAlgebra.ι R x * (y * b - b * y) +
            (UniversalEnvelopingAlgebra.ι R x * b - b * UniversalEnvelopingAlgebra.ι R x) * y := by
          noncomm_ring
        rw [h_id]
        refine Submodule.add_mem _ ?_ ?_
        · have hyb : y * b - b * y ∈ pbwFiltration R L (m + n - 1) := ihm hy hb
          by_cases hmn : m + n = 0
          · have hm0 : m = 0 := by omega
            have hn0 : n = 0 := by omega
            subst hm0 hn0
            rw [pbwFiltration, Submodule.mem_span_singleton] at hy hb
            rcases hy with ⟨r₁, rfl⟩
            rcases hb with ⟨r₂, rfl⟩
            have h0 : r₁ • (1 : UniversalEnvelopingAlgebra R L) * (r₂ • 1) -
                (r₂ • 1) * (r₁ • 1) = 0 := by
              simp [Algebra.mul_smul_comm, smul_smul, mul_comm]
            rw [h0, mul_zero]
            exact Submodule.zero_mem _
          · have h_step := ι_mul_mem_pbwFiltration R L x hyb
            exact pbwFiltration_mono R L (by omega) h_step
        · have hxb : UniversalEnvelopingAlgebra.ι R x * b -
              b * UniversalEnvelopingAlgebra.ι R x ∈ pbwFiltration R L n := by
            clear h1 h_id hy y
            induction n generalizing b with
            | zero =>
              rw [pbwFiltration, Submodule.mem_span_singleton] at hb
              rcases hb with ⟨r, rfl⟩
              simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            | succ k ihk =>
              rw [pbwFiltration, Submodule.mem_sup] at hb
              rcases hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
              have hb1 : UniversalEnvelopingAlgebra.ι R x * b₁ -
                  b₁ * UniversalEnvelopingAlgebra.ι R x ∈ pbwFiltration R L (k + 1) :=
                pbwFiltration_mono R L (Nat.le_succ k) (ihk hb₁)
              have hb2 : UniversalEnvelopingAlgebra.ι R x * b₂ -
                  b₂ * UniversalEnvelopingAlgebra.ι R x ∈ pbwFiltration R L (k + 1) := by
                induction hb₂ using Submodule.span_induction with
                | mem v hv =>
                  rcases hv with ⟨z, w, hw, rfl⟩
                  have h_id2 : UniversalEnvelopingAlgebra.ι R x *
                      (UniversalEnvelopingAlgebra.ι R z * w) -
                      UniversalEnvelopingAlgebra.ι R z * w *
                      UniversalEnvelopingAlgebra.ι R x =
                      (UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R z -
                        UniversalEnvelopingAlgebra.ι R z * UniversalEnvelopingAlgebra.ι R x) * w +
                      UniversalEnvelopingAlgebra.ι R z *
                        (UniversalEnvelopingAlgebra.ι R x * w -
                          w * UniversalEnvelopingAlgebra.ι R x) := by
                    noncomm_ring
                  rw [h_id2]
                  refine Submodule.add_mem _ ?_ ?_
                  · have hc1 := commutator_ι_mem_pbwFiltration_one R L x z
                    have hm := mul_mem_pbwFiltration R L hc1 hw
                    exact pbwFiltration_mono R L (by omega) hm
                  · exact ι_mul_mem_pbwFiltration R L z (ihk hw)
                | zero => simp
                | add u v _ _ ihu ihv =>
                  have : UniversalEnvelopingAlgebra.ι R x * (u + v) -
                      (u + v) * UniversalEnvelopingAlgebra.ι R x =
                      (UniversalEnvelopingAlgebra.ι R x * u - u * UniversalEnvelopingAlgebra.ι R x) +
                      (UniversalEnvelopingAlgebra.ι R x * v - v * UniversalEnvelopingAlgebra.ι R x) := by
                    noncomm_ring
                  rw [this]
                  exact Submodule.add_mem _ ihu ihv
                | smul r u _ ihu =>
                  have : UniversalEnvelopingAlgebra.ι R x * (r • u) -
                      (r • u) * UniversalEnvelopingAlgebra.ι R x =
                      r • (UniversalEnvelopingAlgebra.ι R x * u -
                        u * UniversalEnvelopingAlgebra.ι R x) := by
                    simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
                  rw [this]
                  exact Submodule.smul_mem _ r ihu
              have : UniversalEnvelopingAlgebra.ι R x * (b₁ + b₂) -
                  (b₁ + b₂) * UniversalEnvelopingAlgebra.ι R x =
                  (UniversalEnvelopingAlgebra.ι R x * b₁ - b₁ * UniversalEnvelopingAlgebra.ι R x) +
                  (UniversalEnvelopingAlgebra.ι R x * b₂ - b₂ * UniversalEnvelopingAlgebra.ι R x) := by
                noncomm_ring
              rw [this]
              exact Submodule.add_mem _ hb1 hb2
          have hm := mul_mem_pbwFiltration R L hxb hy
          exact pbwFiltration_mono R L (by omega) hm
      | zero => simp
      | add u v _ _ ihu ihv =>
        have : (u + v) * b - b * (u + v) = (u * b - b * u) + (v * b - b * v) := by noncomm_ring
        rw [this]
        exact Submodule.add_mem _ ihu ihv
      | smul r u _ ihu =>
        have : (r • u) * b - b * (r • u) = r • (u * b - b * u) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
        rw [this]
        exact Submodule.smul_mem _ r ihu
    have : (a₁ + a₂) * b - b * (a₁ + a₂) = (a₁ * b - b * a₁) + (a₂ * b - b * a₂) := by noncomm_ring
    rw [this]
    exact Submodule.add_mem _ h1 h2

end Filtration

section GradedAlgebra

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Previous filtration piece `F_{n-1}` (with `F_{-1} = ⊥`). -/
def pbwPrevFiltration : ∀ _n : ℕ, Submodule R (UniversalEnvelopingAlgebra R L)
  | 0 => ⊥
  | n + 1 => pbwFiltration R L n

lemma pbwPrevFiltration_le (n : ℕ) :
    pbwPrevFiltration R L n ≤ pbwFiltration R L n := by
  cases n with
  | zero => exact bot_le
  | succ n => exact pbwFiltration_mono R L (Nat.le_succ n)

/-- The `n`-th graded piece `F_n / F_{n-1}` of the associated graded algebra `gr U(L)`. -/
abbrev GrPiece (n : ℕ) : Type _ :=
  ↥(pbwFiltration R L n) ⧸ (pbwPrevFiltration R L n).comap (pbwFiltration R L n).subtype

/-- Quotient map `F_n →ₗ[R] GrPiece R L n`. -/
noncomputable def grMk (n : ℕ) : pbwFiltration R L n →ₗ[R] GrPiece R L n :=
  ((pbwPrevFiltration R L n).comap (pbwFiltration R L n).subtype).mkQ

lemma grMk_surjective (n : ℕ) : Function.Surjective (grMk R L n) :=
  Submodule.mkQ_surjective _

lemma grMk_eq_zero_iff (n : ℕ) (x : pbwFiltration R L n) :
    grMk R L n x = 0 ↔ (x : UniversalEnvelopingAlgebra R L) ∈ pbwPrevFiltration R L n := by
  simp only [grMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype]

/-- The associated graded `R`-module `gr U(L) = ⨁ n, F_n / F_{n-1}`. -/
abbrev GrU : Type _ := DirectSum ℕ (GrPiece R L)

noncomputable def grMulRaw (m n : ℕ) :
    pbwFiltration R L m →ₗ[R] (pbwFiltration R L n →ₗ[R] GrPiece R L (m + n)) where
  toFun a :=
    { toFun := fun b => grMk R L (m + n) ⟨a.1 * b.1, mul_mem_pbwFiltration R L a.2 b.2⟩
      map_add' := fun b₁ b₂ => by
        rw [← map_add]
        congr 1
        exact Subtype.ext (mul_add _ _ _)
      map_smul' := fun r b => by
        rw [← map_smul]
        congr 1
        exact Subtype.ext (Algebra.mul_smul_comm _ _ _) }
  map_add' a₁ a₂ := by
    apply LinearMap.ext
    intro b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← map_add]
    congr 1
    exact Subtype.ext (add_mul _ _ _)
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    exact Subtype.ext (Algebra.smul_mul_assoc _ _ _)

/-- Graded multiplication `GrPiece R L m →ₗ[R] GrPiece R L n →ₗ[R] GrPiece R L (m + n)`. -/
noncomputable def grMul (m n : ℕ) :
    GrPiece R L m →ₗ[R] (GrPiece R L n →ₗ[R] GrPiece R L (m + n)) :=
  ((pbwPrevFiltration R L m).comap (pbwFiltration R L m).subtype).liftQ
    { toFun := fun a =>
        ((pbwPrevFiltration R L n).comap (pbwFiltration R L n).subtype).liftQ
          (grMulRaw R L m n a) (by
            rintro b hb
            rw [LinearMap.mem_ker, grMulRaw]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [grMk_eq_zero_iff]
            cases n with
            | zero =>
              have hb0 : b.1 = 0 := hb
              change a.1 * b.1 ∈ pbwPrevFiltration R L (m + 0)
              rw [hb0, mul_zero]
              exact Submodule.zero_mem _
            | succ k =>
              exact mul_mem_pbwFiltration R L a.2 hb)
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext
        intro v
        obtain ⟨b, rfl⟩ := grMk_surjective R L n v
        change grMulRaw R L m n (a₁ + a₂) b = grMulRaw R L m n a₁ b + grMulRaw R L m n a₂ b
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => by
        apply LinearMap.ext
        intro v
        obtain ⟨b, rfl⟩ := grMk_surjective R L n v
        change grMulRaw R L m n (r • a) b = r • grMulRaw R L m n a b
        rw [map_smul, LinearMap.smul_apply] }
    (by
      rintro a ha
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro v
      obtain ⟨b, rfl⟩ := grMk_surjective R L n v
      change ((pbwPrevFiltration R L n).comap (pbwFiltration R L n).subtype).liftQ
          (grMulRaw R L m n a) _ (grMk R L n b) = 0
      change grMk R L (m + n) ⟨a.1 * b.1, _⟩ = 0
      rw [grMk_eq_zero_iff]
      cases m with
      | zero =>
        have ha0 : a.1 = 0 := ha
        change a.1 * b.1 ∈ pbwPrevFiltration R L (0 + n)
        rw [ha0, zero_mul]
        exact Submodule.zero_mem _
      | succ k =>
        have hm := mul_mem_pbwFiltration R L ha b.2
        dsimp only
        rw [add_right_comm]
        exact hm)

lemma grMul_mk (m n : ℕ) (a : pbwFiltration R L m) (b : pbwFiltration R L n) :
    grMul R L m n (grMk R L m a) (grMk R L n b) =
      grMk R L (m + n) ⟨a.1 * b.1, mul_mem_pbwFiltration R L a.2 b.2⟩ := by
  simp [grMul, grMulRaw, grMk]

/-- **Commutativity of the associated graded algebra `gr U(L)`**:
`grMul m n u v = grMul n m v u` (up to the `m + n = n + m` cast). -/
theorem gr_mul_comm (m n : ℕ) (u : GrPiece R L m) (v : GrPiece R L n) :
    grMul R L m n u v =
      Eq.mp (congrArg (GrPiece R L) (Nat.add_comm n m)) (grMul R L n m v u) := by
  obtain ⟨a, rfl⟩ := grMk_surjective R L m u
  obtain ⟨b, rfl⟩ := grMk_surjective R L n v
  rw [grMul_mk, grMul_mk]
  have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : pbwFiltration R L k₁),
      Eq.mp (congrArg (GrPiece R L) hk) (grMk R L k₁ x) =
        grMk R L k₂ ⟨x.1, hk ▸ x.2⟩ := by
    rintro k₁ k₂ rfl x
    rfl
  rw [hcast (Nat.add_comm n m)]
  have hcomm : a.1 * b.1 - b.1 * a.1 ∈ pbwPrevFiltration R L (m + n) := by
    have hc := commutator_mem_pbwFiltration R L a.2 b.2
    cases hmn : m + n with
    | zero =>
      have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      have ha' := a.2
      have hb' := b.2
      dsimp only [pbwFiltration] at ha' hb'
      rw [Submodule.mem_span_singleton] at ha' hb'
      rcases ha' with ⟨r₁, hr₁⟩
      rcases hb' with ⟨r₂, hr₂⟩
      rw [← hr₁, ← hr₂]
      simp [Algebra.mul_smul_comm, smul_smul, mul_comm]
    | succ k =>
      simpa [pbwPrevFiltration, hmn] using hc
  rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
  exact hcomm

end GradedAlgebra

section PBWBasis

variable {R : Type*} {L : Type*} {I : Type*}
  [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Total degree of a finitely supported multi-index `α : I →₀ ℕ`. -/
def deg (α : I →₀ ℕ) : ℕ := α.sum fun _ k => k

@[simp] lemma deg_zero : deg (0 : I →₀ ℕ) = 0 := Finsupp.sum_zero_index

@[simp] lemma deg_single (i : I) (k : ℕ) : deg (Finsupp.single i k) = k :=
  Finsupp.sum_single_index rfl

lemma deg_add (α β : I →₀ ℕ) : deg (α + β) = deg α + deg β :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

variable [LinearOrder I]

/-- Ordered PBW monomial in `UniversalEnvelopingAlgebra R L` associated to a basis
`b : Module.Basis I R L` and multi-index `α : I →₀ ℕ`:
`∏ i ∈ sort(α.support), (ι R (b i)) ^ (α i)`. -/
noncomputable def pbwMonomial (b : Module.Basis I R L) (α : I →₀ ℕ) :
    UniversalEnvelopingAlgebra R L :=
  ((α.support.sort (· ≤ ·)).map fun i => (UniversalEnvelopingAlgebra.ι R (b i)) ^ (α i)).prod

lemma pbwMonomial_zero (b : Module.Basis I R L) :
    pbwMonomial b (0 : I →₀ ℕ) = 1 := by
  simp [pbwMonomial]

lemma pbwMonomial_mem_pbwFiltration (b : Module.Basis I R L) (α : I →₀ ℕ) :
    pbwMonomial b α ∈ pbwFiltration R L (deg α) := by
  classical
  have h_list : ∀ (l : List I),
      (l.map fun i => (UniversalEnvelopingAlgebra.ι R (b i)) ^ (α i)).prod ∈
        pbwFiltration R L (l.map fun i => α i).sum := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact one_mem_pbwFiltration R L 0
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hpow : (UniversalEnvelopingAlgebra.ι R (b i)) ^ (α i) ∈ pbwFiltration R L (α i) := by
        induction α i with
        | zero =>
          simp only [pow_zero]
          exact one_mem_pbwFiltration R L 0
        | succ k ihk =>
          rw [pow_succ']
          exact ι_mul_mem_pbwFiltration R L (b i) ihk
      exact mul_mem_pbwFiltration R L hpow ih
  have hsum : ((α.support.sort (· ≤ ·)).map fun i => α i).sum = deg α := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  rw [← hsum]
  exact h_list (α.support.sort (· ≤ ·))

lemma ι_mul_pbwMonomial_of_le (b : Module.Basis I R L) (i : I) (α : I →₀ ℕ)
    (hle : ∀ j ∈ α.support, i ≤ j) :
    UniversalEnvelopingAlgebra.ι R (b i) * pbwMonomial b α =
      pbwMonomial b (α + Finsupp.single i 1) := by
  classical
  by_cases hi : i ∈ α.support
  · have hsupp : (α + Finsupp.single i 1).support = α.support := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, ne_eq]
      by_cases hj : j = i
      · subst hj
        have hpos : α j ≠ 0 := Finsupp.mem_support_iff.mp hi
        simp [hpos]
      · simp [Ne.symm hj]
    have hins : insert i (α.support.erase i) = α.support := Finset.insert_erase hi
    have hsort : α.support.sort (· ≤ ·) = i :: (α.support.erase i).sort (· ≤ ·) := by
      have hs := Finset.sort_insert (· ≤ ·) (fun j hj => hle j (Finset.mem_of_mem_erase hj))
        (Finset.notMem_erase i α.support)
      rwa [hins] at hs
    have h_eq_tail : ((α.support.erase i).sort (· ≤ ·)).map
          (fun j => (UniversalEnvelopingAlgebra.ι R (b j)) ^ ((α + Finsupp.single i 1 : I →₀ ℕ) j)) =
        ((α.support.erase i).sort (· ≤ ·)).map
          (fun j => (UniversalEnvelopingAlgebra.ι R (b j)) ^ α j) := by
      refine List.map_congr_left fun j hj => ?_
      have hne : j ≠ i := by
        have hmem : j ∈ α.support.erase i := (Finset.mem_sort (· ≤ ·)).mp hj
        exact (Finset.mem_erase.mp hmem).1
      simp [hne]
    simp only [pbwMonomial, hsupp, hsort, List.map_cons, List.prod_cons]
    have h_coeff : (α + Finsupp.single i 1 : I →₀ ℕ) i = α i + 1 := by simp
    rw [h_coeff, pow_succ', mul_assoc, h_eq_tail]
  · have hsupp : (α + Finsupp.single i 1).support = insert i α.support := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, ne_eq]
      by_cases hj : j = i
      · subst hj
        have h0 : α j = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hi)
        simp [h0]
      · simp [hj, Ne.symm hj]
    have hsort : (insert i α.support).sort (· ≤ ·) = i :: α.support.sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·) hle hi
    have h_eq_tail : (α.support.sort (· ≤ ·)).map
          (fun j => (UniversalEnvelopingAlgebra.ι R (b j)) ^ ((α + Finsupp.single i 1 : I →₀ ℕ) j)) =
        (α.support.sort (· ≤ ·)).map
          (fun j => (UniversalEnvelopingAlgebra.ι R (b j)) ^ α j) := by
      refine List.map_congr_left fun j hj => ?_
      have hne : j ≠ i := by
        have hmem : j ∈ α.support := (Finset.mem_sort (· ≤ ·)).mp hj
        exact fun h => hi (h ▸ hmem)
      simp [hne]
    simp only [pbwMonomial, hsupp, hsort, List.map_cons, List.prod_cons]
    have h0 : α i = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hi)
    have h_head : (α + Finsupp.single i 1 : I →₀ ℕ) i = 1 := by simp [h0]
    rw [h_head, pow_one, h_eq_tail]

private lemma ι_mul_pbwMonomial_mem_span (b : Module.Basis I R L) :
    ∀ (d : ℕ) (i : I) (α : I →₀ ℕ), deg α ≤ d →
      UniversalEnvelopingAlgebra.ι R (b i) * pbwMonomial b α -
        pbwMonomial b (α + Finsupp.single i 1) ∈
        Submodule.span R { a | ∃ β : I →₀ ℕ, deg β ≤ d ∧ a = pbwMonomial b β } := by
  classical
  intro d
  induction d with
  | zero =>
    intro i α hα
    have hα0 : α = 0 := by
      ext j
      by_contra hj
      have hjpos : 0 < α j := Nat.pos_of_ne_zero hj
      have hjle : α j ≤ deg α := by
        rw [deg]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      omega
    subst hα0
    have hle : ∀ j ∈ (0 : I →₀ ℕ).support, i ≤ j := by simp
    rw [ι_mul_pbwMonomial_of_le b i 0 hle, sub_self]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro i α hα
    by_cases hle : ∀ j ∈ α.support, i ≤ j
    · rw [ι_mul_pbwMonomial_of_le b i α hle, sub_self]
      exact Submodule.zero_mem _
    · push Not at hle
      rcases hle with ⟨j₀, hj₀, hj₀_lt⟩
      have hne : α.support.Nonempty := ⟨j₀, hj₀⟩
      let j := α.support.min' hne
      have hj_mem : j ∈ α.support := Finset.min'_mem α.support hne
      have hj_le : ∀ m ∈ α.support, j ≤ m := fun m hm => Finset.min'_le α.support m hm
      have hj_lt : j < i := lt_of_le_of_lt (hj_le j₀ hj₀) hj₀_lt
      let β := α - Finsupp.single j 1
      have hj_pos : 1 ≤ α j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem))
      have hα_eq : α = β + Finsupp.single j 1 := by
        ext m
        simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hm : m = j
        · subst hm; simp; omega
        · simp [Ne.symm hm]
      have hβ_deg : deg β ≤ d := by
        have hdeg : deg α = deg β + 1 := by rw [hα_eq, deg_add, deg_single]
        omega
      have hj_le_β : ∀ m ∈ β.support, j ≤ m := fun m hm => by
        have hm' : m ∈ α.support := by
          rw [Finsupp.mem_support_iff] at hm ⊢
          intro h0
          apply hm
          simp [β, h0]
        exact hj_le m hm'
      have h_pbw_α : pbwMonomial b α = UniversalEnvelopingAlgebra.ι R (b j) * pbwMonomial b β := by
        rw [hα_eq, ι_mul_pbwMonomial_of_le b j β hj_le_β]
      have h_pbw_αi : pbwMonomial b (α + Finsupp.single i 1) =
          UniversalEnvelopingAlgebra.ι R (b j) * pbwMonomial b (β + Finsupp.single i 1) := by
        have h_eq : α + Finsupp.single i 1 = (β + Finsupp.single i 1) + Finsupp.single j 1 := by
          rw [hα_eq, add_right_comm]
        have hj_le_βi : ∀ m ∈ (β + Finsupp.single i 1).support, j ≤ m := by
          intro m hm
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, ne_eq] at hm
          by_cases hmi : m = i
          · subst hmi; exact le_of_lt hj_lt
          · simp only [Ne.symm hmi, ↓reduceIte, add_zero] at hm
            exact hj_le_β m (Finsupp.mem_support_iff.mpr hm)
        rw [h_eq, ι_mul_pbwMonomial_of_le b j (β + Finsupp.single i 1) hj_le_βi]
      have h_comm : UniversalEnvelopingAlgebra.ι R (b i) * pbwMonomial b α -
          pbwMonomial b (α + Finsupp.single i 1) =
          UniversalEnvelopingAlgebra.ι R (b j) *
            (UniversalEnvelopingAlgebra.ι R (b i) * pbwMonomial b β -
              pbwMonomial b (β + Finsupp.single i 1)) +
          UniversalEnvelopingAlgebra.ι R ⁅b i, b j⁆ * pbwMonomial b β := by
        rw [h_pbw_α, h_pbw_αi]
        let : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
        have hlie : UniversalEnvelopingAlgebra.ι R ⁅b i, b j⁆ =
            UniversalEnvelopingAlgebra.ι R (b i) * UniversalEnvelopingAlgebra.ι R (b j) -
              UniversalEnvelopingAlgebra.ι R (b j) * UniversalEnvelopingAlgebra.ι R (b i) := by
          rw [LieHom.map_lie]; rfl
        rw [hlie]
        noncomm_ring
      rw [h_comm]
      refine Submodule.add_mem _ ?_ ?_
      · have h_mul : ∀ z ∈ Submodule.span R { a | ∃ γ : I →₀ ℕ, deg γ ≤ d ∧ a = pbwMonomial b γ },
            UniversalEnvelopingAlgebra.ι R (b j) * z ∈
              Submodule.span R { a | ∃ δ : I →₀ ℕ, deg δ ≤ d + 1 ∧ a = pbwMonomial b δ } := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem u hu =>
            rcases hu with ⟨γ, hγ, rfl⟩
            have h_diff := ih j γ hγ
            have h_mon : pbwMonomial b (γ + Finsupp.single j 1) ∈
                Submodule.span R { a | ∃ δ : I →₀ ℕ, deg δ ≤ d + 1 ∧ a = pbwMonomial b δ } :=
              Submodule.subset_span ⟨γ + Finsupp.single j 1, by rw [deg_add, deg_single]; omega, rfl⟩
            have h_diff' : UniversalEnvelopingAlgebra.ι R (b j) * pbwMonomial b γ -
                pbwMonomial b (γ + Finsupp.single j 1) ∈
                Submodule.span R { a | ∃ δ : I →₀ ℕ, deg δ ≤ d + 1 ∧ a = pbwMonomial b δ } :=
              Submodule.span_mono (by rintro x ⟨δ, hδ, rfl⟩; exact ⟨δ, by omega, rfl⟩) h_diff
            simpa using Submodule.add_mem _ h_diff' h_mon
          | zero => simp
          | add u v _ _ ihu ihv =>
            rw [mul_add]
            exact Submodule.add_mem _ ihu ihv
          | smul r u _ ihu =>
            rw [Algebra.mul_smul_comm]
            exact Submodule.smul_mem _ r ihu
        exact h_mul _ (ih i β hβ_deg)
      · have hrep := b.linearCombination_repr ⁅b i, b j⁆
        rw [← hrep, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_mul]
        refine Submodule.sum_mem _ fun k _ => ?_
        dsimp only
        rw [map_smul, Algebra.smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        have h_diff := ih k β hβ_deg
        have h_mon : pbwMonomial b (β + Finsupp.single k 1) ∈
            Submodule.span R { a | ∃ δ : I →₀ ℕ, deg δ ≤ d + 1 ∧ a = pbwMonomial b δ } :=
          Submodule.subset_span ⟨β + Finsupp.single k 1, by rw [deg_add, deg_single]; omega, rfl⟩
        have h_diff' : UniversalEnvelopingAlgebra.ι R (b k) * pbwMonomial b β -
            pbwMonomial b (β + Finsupp.single k 1) ∈
            Submodule.span R { a | ∃ δ : I →₀ ℕ, deg δ ≤ d + 1 ∧ a = pbwMonomial b δ } :=
          Submodule.span_mono (by rintro x ⟨δ, hδ, rfl⟩; exact ⟨δ, by omega, rfl⟩) h_diff
        simpa using Submodule.add_mem _ h_diff' h_mon

/-- Every element of `pbwFiltration R L n` is an `R`-linear combination of ordered PBW
monomials of degree `≤ n`. -/
lemma pbwFiltration_le_span_pbwMonomial (b : Module.Basis I R L) (n : ℕ) :
    pbwFiltration R L n ≤
      Submodule.span R { a | ∃ α : I →₀ ℕ, deg α ≤ n ∧ a = pbwMonomial b α } := by
  induction n with
  | zero =>
    rw [pbwFiltration, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨0, by simp, (pbwMonomial_zero b).symm⟩
  | succ n ih =>
    rw [pbwFiltration, sup_le_iff]
    constructor
    · exact le_trans ih (Submodule.span_mono fun x ⟨α, hα, hx⟩ => ⟨α, by omega, hx⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, y, hy, rfl⟩
      have hy_span := ih hy
      clear hy
      induction hy_span using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨α, hα, rfl⟩
        have hrep := b.linearCombination_repr x
        rw [← hrep, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_mul]
        refine Submodule.sum_mem _ fun i _ => ?_
        dsimp only
        rw [map_smul, Algebra.smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        have h_diff := ι_mul_pbwMonomial_mem_span b n i α hα
        have h_mon : pbwMonomial b (α + Finsupp.single i 1) ∈
            Submodule.span R { a | ∃ β : I →₀ ℕ, deg β ≤ n + 1 ∧ a = pbwMonomial b β } :=
          Submodule.subset_span ⟨α + Finsupp.single i 1, by rw [deg_add, deg_single]; omega, rfl⟩
        have h_diff' : UniversalEnvelopingAlgebra.ι R (b i) * pbwMonomial b α -
            pbwMonomial b (α + Finsupp.single i 1) ∈
            Submodule.span R { a | ∃ β : I →₀ ℕ, deg β ≤ n + 1 ∧ a = pbwMonomial b β } :=
          Submodule.span_mono (by rintro z ⟨β, hβ, rfl⟩; exact ⟨β, by omega, rfl⟩) h_diff
        simpa using Submodule.add_mem _ h_diff' h_mon
      | zero => simp
      | add u v _ _ ihu ihv =>
        rw [mul_add]
        exact Submodule.add_mem _ ihu ihv
      | smul r u _ ihu =>
        rw [Algebra.mul_smul_comm]
        exact Submodule.smul_mem _ r ihu

/-- Every element of `UniversalEnvelopingAlgebra R L` is an `R`-linear combination of
ordered PBW monomials `pbwMonomial b α`. -/
theorem pbwMonomial_span (b : Module.Basis I R L) :
    Submodule.span R (Set.range (pbwMonomial b)) = ⊤ := by
  rw [eq_top_iff, ← iSup_pbwFiltration R L, iSup_le_iff]
  intro n
  exact le_trans (pbwFiltration_le_span_pbwMonomial b n)
    (Submodule.span_mono fun _ ⟨α, _, hx⟩ => ⟨α, hx.symm⟩)

/-- Canonical `R`-linear map `MvPolynomial I R →ₗ[R] GrU R L` from the symmetric algebra
`Sym(L) ≃ MvPolynomial I R` to the associated graded algebra `gr U(L)`, sending `X^α` to
the class of `pbwMonomial b α` in `GrPiece R L (deg α)`. -/
noncomputable def grSymMap (b : Module.Basis I R L) :
    MvPolynomial I R →ₗ[R] GrU R L where
  toFun P := ∑ α ∈ P.support, DirectSum.lof R ℕ (GrPiece R L) (deg α)
    (P.coeff α • grMk R L (deg α) ⟨pbwMonomial b α, pbwMonomial_mem_pbwFiltration b α⟩)
  map_add' P Q := by
    let s := P.support ∪ Q.support
    have hPQ : (P + Q).support ⊆ s := MvPolynomial.support_add
    have hP : P.support ⊆ s := Finset.subset_union_left
    have hQ : Q.support ⊆ s := Finset.subset_union_right
    rw [Finset.sum_subset hPQ (fun α _ hα => by
          have hc : (P + Q).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul, map_zero]),
      Finset.sum_subset hP (fun α _ hα => by
          have hc : P.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul, map_zero]),
      Finset.sum_subset hQ (fun α _ hα => by
          have hc : Q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul, map_zero]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_add]
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul, map_add]
  map_smul' r P := by
    simp only [RingHom.id_apply]
    have hrP : (r • P).support ⊆ P.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hrP (fun α _ hα => by
          have hc : (r • P).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul, map_zero]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, map_smul]

/-- **Surjectivity of `Sym(L) → gr U(L)`**: every element of the associated graded algebra
`GrU R L` is in the image of `grSymMap b`. -/
theorem grSymMap_surjective (b : Module.Basis I R L) :
    Function.Surjective (grSymMap b) := by
  classical
  intro g
  induction g using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n u =>
    obtain ⟨a, rfl⟩ := grMk_surjective R L n u
    have ha_span := pbwFiltration_le_span_pbwMonomial b n a.2
    have h_span_le : Submodule.span R { z | ∃ α : I →₀ ℕ, deg α ≤ n ∧ z = pbwMonomial b α } ≤
        pbwFiltration R L n := by
      rw [Submodule.span_le]
      rintro _ ⟨α, hα, rfl⟩
      exact pbwFiltration_mono R L hα (pbwMonomial_mem_pbwFiltration b α)
    have h_ex : ∀ y ∈ Submodule.span R { z | ∃ α : I →₀ ℕ, deg α ≤ n ∧ z = pbwMonomial b α },
        ∀ hy : y ∈ pbwFiltration R L n,
          ∃ P : MvPolynomial I R, grSymMap b P = DirectSum.of (GrPiece R L) n (grMk R L n ⟨y, hy⟩) := by
      intro y hy_span
      induction hy_span using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨α, hα, rfl⟩
        intro hy
        by_cases h_eq : deg α = n
        · subst h_eq
          refine ⟨MvPolynomial.monomial α 1, ?_⟩
          simp only [grSymMap, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases h1 : (1 : R) = 0
          · have h0 : MvPolynomial.monomial α (1 : R) = 0 := by rw [h1, map_zero]
            rw [h0]
            simp only [MvPolynomial.support_zero, Finset.sum_empty]
            have h_triv : DirectSum.of (GrPiece R L) (deg α)
                (grMk R L (deg α) ⟨pbwMonomial b α, hy⟩) = 0 := by
              rw [← DirectSum.lof_eq_of R,
                ← one_smul R (grMk R L (deg α) ⟨pbwMonomial b α, hy⟩), h1, zero_smul, map_zero]
            exact h_triv.symm
          · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => absurd h h1),
              Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h),
              one_smul, DirectSum.lof_eq_of]
        · have h_lt : deg α < n := lt_of_le_of_ne hα h_eq
          have h_prev : pbwMonomial b α ∈ pbwPrevFiltration R L n := by
            cases n with
            | zero => omega
            | succ k =>
              exact pbwFiltration_mono R L (by omega) (pbwMonomial_mem_pbwFiltration b α)
          have h0 : grMk R L n ⟨pbwMonomial b α, hy⟩ = 0 :=
            (grMk_eq_zero_iff R L n _).mpr h_prev
          refine ⟨0, ?_⟩
          simp [h0]
      | zero =>
        intro hy
        refine ⟨0, ?_⟩
        have h0 : grMk R L n ⟨0, hy⟩ = 0 := (grMk_eq_zero_iff R L n _).mpr (Submodule.zero_mem _)
        simp [h0]
      | add u v hu hv ihu ihv =>
        intro hy
        have hu' : u ∈ pbwFiltration R L n := h_span_le hu
        have hv' : v ∈ pbwFiltration R L n := h_span_le hv
        obtain ⟨Pu, hPu⟩ := ihu hu'
        obtain ⟨Pv, hPv⟩ := ihv hv'
        refine ⟨Pu + Pv, ?_⟩
        rw [map_add, hPu, hPv, ← map_add]
        congr 1
      | smul r u hu ihu =>
        intro hy
        have hu' : u ∈ pbwFiltration R L n := h_span_le hu
        obtain ⟨Pu, hPu⟩ := ihu hu'
        refine ⟨r • Pu, ?_⟩
        rw [map_smul, hPu, ← DirectSum.lof_eq_of R, ← map_smul]
        rw [← DirectSum.lof_eq_of R]
        rfl
    exact h_ex a.1 ha_span a.2
  | add x y ihx ihy =>
    obtain ⟨Px, rfl⟩ := ihx
    obtain ⟨Py, rfl⟩ := ihy
    exact ⟨Px + Py, map_add _ _ _⟩

/-! ### Linear Independence via the Birkhoff Representation -/

private noncomputable def linExtMon {I : Type*} (f : (I →₀ ℕ) → MvPolynomial I R) :
    MvPolynomial I R →ₗ[R] MvPolynomial I R where
  toFun P := ∑ α ∈ P.support, P.coeff α • f α
  map_add' P Q := by
    classical
    let s := P.support ∪ Q.support
    have hPQ : (P + Q).support ⊆ s := MvPolynomial.support_add
    have hP : P.support ⊆ s := Finset.subset_union_left
    have hQ : Q.support ⊆ s := Finset.subset_union_right
    rw [Finset.sum_subset hPQ (fun α _ hα => by
          have hc : (P + Q).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      Finset.sum_subset hP (fun α _ hα => by
          have hc : P.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      Finset.sum_subset hQ (fun α _ hα => by
          have hc : Q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_add]
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul]
  map_smul' r P := by
    classical
    simp only [RingHom.id_apply]
    have hrP : (r • P).support ⊆ P.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hrP (fun α _ hα => by
          have hc : (r • P).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma linExtMon_monomial_one {I : Type*} (f : (I →₀ ℕ) → MvPolynomial I R) (α : I →₀ ℕ) :
    linExtMon f (MvPolynomial.monomial α 1) = f α := by
  classical
  simp only [linExtMon, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : (1 : R) = 0
  · have h0 : MvPolynomial.monomial α (1 : R) = 0 := by rw [h1, map_zero]
    rw [h0, MvPolynomial.support_zero, Finset.sum_empty]
    symm
    rw [← one_smul R (f α), h1, zero_smul]
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => absurd h h1),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), one_smul]

private noncomputable def linExt (b : Module.Basis I R L)
    (f : I → (I →₀ ℕ) → MvPolynomial I R) :
    L →ₗ[R] Module.End R (MvPolynomial I R) where
  toFun x := ∑ i ∈ (b.repr x).support, (b.repr x i) • linExtMon (f i)
  map_add' x y := by
    classical
    let s := (b.repr x).support ∪ (b.repr y).support
    have hxy : (b.repr (x + y)).support ⊆ s := by
      rw [map_add]
      exact Finsupp.support_add
    have hx : (b.repr x).support ⊆ s := Finset.subset_union_left
    have hy : (b.repr y).support ⊆ s := Finset.subset_union_right
    rw [Finset.sum_subset hxy (fun i _ hi => by
          have hc : b.repr (x + y) i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [hc, zero_smul]),
      Finset.sum_subset hx (fun i _ hi => by
          have hc : b.repr x i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [hc, zero_smul]),
      Finset.sum_subset hy (fun i _ hi => by
          have hc : b.repr y i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [hc, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, Finsupp.add_apply, add_smul]
  map_smul' r x := by
    classical
    simp only [RingHom.id_apply]
    have hrx : (b.repr (r • x)).support ⊆ (b.repr x).support := by
      rw [map_smul]
      exact Finsupp.support_smul
    rw [Finset.sum_subset hrx (fun i _ hi => by
          have hc : b.repr (r • x) i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [hc, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]

private lemma linExt_basis (b : Module.Basis I R L) (f : I → (I →₀ ℕ) → MvPolynomial I R) (i : I) :
    linExt b f (b i) = linExtMon (f i) := by
  classical
  simp only [linExt, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self]
  by_cases h1 : (1 : R) = 0
  · have h0 : Finsupp.single i (1 : R) = 0 := by rw [h1, Finsupp.single_zero]
    rw [h0, Finsupp.support_zero, Finset.sum_empty]
    symm
    rw [← one_smul R (linExtMon (f i)), h1, zero_smul]
  · have hsupp : (Finsupp.single i (1 : R)).support = {i} := by
      ext m; simp [h1, eq_comm]
    rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_smul]

open Classical in
private noncomputable def pbwActMon (b : Module.Basis I R L) :
    ℕ → I → (I →₀ ℕ) → MvPolynomial I R
  | 0, i, α => MvPolynomial.monomial (α + Finsupp.single i 1) 1
  | d + 1, i, α => by
    classical
    exact if deg α ≤ d then pbwActMon b d i α
    else if hle : ∀ j ∈ α.support, i ≤ j then
      MvPolynomial.monomial (α + Finsupp.single i 1) 1
    else
      let j := α.support.min' (by
        push Not at hle
        exact ⟨hle.choose, hle.choose_spec.1⟩)
      let β := α - Finsupp.single j 1
      let P₁ := pbwActMon b d i β - MvPolynomial.monomial (β + Finsupp.single i 1) 1
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
        linExt b (pbwActMon b d) (b j) P₁ +
        linExt b (pbwActMon b d) ⁅b i, b j⁆ (MvPolynomial.monomial β 1)

private def degLe {I : Type*} (d : ℕ) (P : MvPolynomial I R) : Prop :=
  ∀ γ ∈ P.support, deg γ ≤ d

private lemma degLe_zero {I : Type*} (d : ℕ) : degLe (R := R) (I := I) d 0 := by
  simp [degLe]

private lemma degLe_add {I : Type*} {d : ℕ} {P Q : MvPolynomial I R}
    (hP : degLe d P) (hQ : degLe d Q) : degLe d (P + Q) := by
  classical
  intro γ hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact hP γ h
  · exact hQ γ h

private lemma degLe_neg {I : Type*} {d : ℕ} {P : MvPolynomial I R}
    (hP : degLe d P) : degLe d (-P) := by
  intro γ hγ
  rw [MvPolynomial.support_neg] at hγ
  exact hP γ hγ

private lemma degLe_sub {I : Type*} {d : ℕ} {P Q : MvPolynomial I R}
    (hP : degLe d P) (hQ : degLe d Q) : degLe d (P - Q) := by
  rw [sub_eq_add_neg]
  exact degLe_add hP (degLe_neg hQ)

private lemma degLe_smul {I : Type*} {d : ℕ} (r : R) {P : MvPolynomial I R}
    (hP : degLe d P) : degLe d (r • P) := by
  intro γ hγ
  exact hP γ (MvPolynomial.support_smul hγ)

private lemma degLe_mono {I : Type*} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {P : MvPolynomial I R}
    (hP : degLe d₁ P) : degLe d₂ P :=
  fun γ hγ => le_trans (hP γ hγ) h

private lemma degLe_monomial {I : Type*} {d : ℕ} {α : I →₀ ℕ} (r : R) (hα : deg α ≤ d) :
    degLe d (MvPolynomial.monomial α r) := by
  intro γ hγ
  have hmem := MvPolynomial.support_monomial_subset hγ
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact hα

private lemma degLe_sum {I : Type*} {κ : Type*} {d : ℕ} (s : Finset κ) (f : κ → MvPolynomial I R)
    (hf : ∀ k ∈ s, degLe d (f k)) : degLe d (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degLe_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact degLe_add (hf k (Finset.mem_insert_self k s))
      (ih fun m hm => hf m (Finset.mem_insert_of_mem hm))

private lemma pbwActMon_agree (b : Module.Basis I R L) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ (i : I) (α : I →₀ ℕ),
      deg α ≤ d₁ → pbwActMon b d₂ i α = pbwActMon b d₁ i α := by
  intro d₁ d₂ h
  induction h with
  | refl => intro _ _ _; rfl
  | @step d₂ h ih =>
    intro i α hα
    have hα' : deg α ≤ d₂ := le_trans hα h
    rw [pbwActMon]
    simp only [hα', ↓reduceIte]
    exact ih i α hα

private lemma pbwActMon_of_le (b : Module.Basis I R L) :
    ∀ (d : ℕ) (i : I) (α : I →₀ ℕ), (∀ j ∈ α.support, i ≤ j) →
      pbwActMon b d i α = MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  intro d
  induction d with
  | zero => intro i α _; rfl
  | succ d ih =>
    intro i α hle
    rw [pbwActMon]
    split_ifs
    · exact ih i α hle
    · rfl

omit [LinearOrder I] in
private lemma linExtMon_degLe (f : (I →₀ ℕ) → MvPolynomial I R) {d₁ d₂ : ℕ}
    (hf : ∀ α, deg α ≤ d₁ → degLe d₂ (f α)) {P : MvPolynomial I R} (hP : degLe d₁ P) :
    degLe d₂ (linExtMon f P) := by
  simp only [linExtMon, LinearMap.coe_mk, AddHom.coe_mk]
  exact degLe_sum _ _ fun α hα => degLe_smul _ (hf α (hP α hα))

private lemma linExt_degLe (b : Module.Basis I R L) (f : I → (I →₀ ℕ) → MvPolynomial I R)
    {d₁ d₂ : ℕ} (hf : ∀ i α, deg α ≤ d₁ → degLe d₂ (f i α))
    (x : L) {P : MvPolynomial I R} (hP : degLe d₁ P) :
    degLe d₂ (linExt b f x P) := by
  simp only [linExt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply]
  exact degLe_sum _ _ fun i _ => degLe_smul _ (linExtMon_degLe (f i) (hf i) hP)

private lemma pbwActMon_sub_degLe (b : Module.Basis I R L) :
    ∀ (d : ℕ) (i : I) (α : I →₀ ℕ), deg α ≤ d →
      degLe d (pbwActMon b d i α - MvPolynomial.monomial (α + Finsupp.single i 1) 1) := by
  classical
  intro d
  induction d with
  | zero =>
    intro i α _
    rw [pbwActMon, sub_self]
    exact degLe_zero 0
  | succ d ih =>
    intro i α hα
    rw [pbwActMon]
    split_ifs with hle_d hle
    · exact degLe_mono (Nat.le_succ d) (ih i α hle_d)
    · rw [sub_self]
      exact degLe_zero (d + 1)
    · have hne : α.support.Nonempty := by
        push Not at hle
        exact ⟨hle.choose, hle.choose_spec.1⟩
      set j := α.support.min' hne
      set β := α - Finsupp.single j 1
      have hj_mem : j ∈ α.support := Finset.min'_mem α.support hne
      have hj_pos : 1 ≤ α j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem))
      have hα_eq : α = β + Finsupp.single j 1 := by
        ext m
        simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hm : m = j
        · subst hm; simp; omega
        · simp [Ne.symm hm]
      have hβ_deg : deg β ≤ d := by
        have hdeg : deg α = deg β + 1 := by rw [hα_eq, deg_add, deg_single]
        omega
      have hf_deg : ∀ k γ, deg γ ≤ d → degLe (d + 1) (pbwActMon b d k γ) := by
        intro k γ hγ
        have hsub := ih k γ hγ
        have hmon : degLe (d + 1) (MvPolynomial.monomial (γ + Finsupp.single k 1) (1 : R)) :=
          degLe_monomial 1 (by rw [deg_add, deg_single]; omega)
        have heq : pbwActMon b d k γ =
            (pbwActMon b d k γ - MvPolynomial.monomial (γ + Finsupp.single k 1) 1) +
              MvPolynomial.monomial (γ + Finsupp.single k 1) 1 := by abel
        rw [heq]
        exact degLe_add (degLe_mono (Nat.le_succ d) hsub) hmon
      have hP1 : degLe d (pbwActMon b d i β - MvPolynomial.monomial (β + Finsupp.single i 1) 1) :=
        ih i β hβ_deg
      have h_t1 := linExt_degLe b (pbwActMon b d) hf_deg (b j) hP1
      have h_t2 := linExt_degLe b (pbwActMon b d) hf_deg ⁅b i, b j⁆ (degLe_monomial 1 hβ_deg)
      have heq : MvPolynomial.monomial (α + Finsupp.single i 1) (1 : R) +
          linExt b (pbwActMon b d) (b j)
            (pbwActMon b d i β - MvPolynomial.monomial (β + Finsupp.single i 1) 1) +
          linExt b (pbwActMon b d) ⁅b i, b j⁆ (MvPolynomial.monomial β 1) -
          MvPolynomial.monomial (α + Finsupp.single i 1) 1 =
          linExt b (pbwActMon b d) (b j)
            (pbwActMon b d i β - MvPolynomial.monomial (β + Finsupp.single i 1) 1) +
          linExt b (pbwActMon b d) ⁅b i, b j⁆ (MvPolynomial.monomial β 1) := by abel
      rw [heq]
      exact degLe_add h_t1 h_t2

private lemma pbwActMon_degLe (b : Module.Basis I R L) :
    ∀ (d : ℕ) (i : I) (α : I →₀ ℕ), deg α ≤ d →
      degLe (d + 1) (pbwActMon b d i α) := by
  intro d i α hα
  have hsub := pbwActMon_sub_degLe b d i α hα
  have hmon : degLe (d + 1) (MvPolynomial.monomial (α + Finsupp.single i 1) (1 : R)) :=
    degLe_monomial 1 (by rw [deg_add, deg_single]; omega)
  have heq : pbwActMon b d i α =
      (pbwActMon b d i α - MvPolynomial.monomial (α + Finsupp.single i 1) 1) +
        MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by abel
  rw [heq]
  exact degLe_add (degLe_mono (Nat.le_succ d) hsub) hmon

private lemma linExt_agree (b : Module.Basis I R L)
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : L) {P : MvPolynomial I R} (hP : degLe d₁ P) :
    linExt b (pbwActMon b d₂) x P = linExt b (pbwActMon b d₁) x P := by
  simp only [linExt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [linExtMon, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun α hα => ?_
  congr 1
  exact pbwActMon_agree b h i α (hP α hα)

private lemma pbwActMon_lie (b : Module.Basis I R L) :
    ∀ (d : ℕ) (x y : L) (P : MvPolynomial I R), degLe d P →
      linExt b (pbwActMon b (d + 1)) x (linExt b (pbwActMon b d) y P) -
        linExt b (pbwActMon b (d + 1)) y (linExt b (pbwActMon b d) x P) =
      linExt b (pbwActMon b d) ⁅x, y⁆ P := by
  classical
  suffices h_main : ∀ (d : ℕ) (i j : I) (α : I →₀ ℕ), deg α ≤ d →
      linExt b (pbwActMon b (d + 1)) (b i) (pbwActMon b d j α) -
        linExt b (pbwActMon b (d + 1)) (b j) (pbwActMon b d i α) =
      linExt b (pbwActMon b d) ⁅b i, b j⁆ (MvPolynomial.monomial α 1) by
    intro d x y P hP
    have hrep_x := b.linearCombination_repr x
    have hrep_y := b.linearCombination_repr y
    rw [← hrep_x, ← hrep_y]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, sum_lie, lie_sum, smul_lie, lie_smul,
      Finset.smul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, smul_smul, mul_comm ((b.repr x) i) ((b.repr y) j),
      ← smul_sub]
    congr 1
    have hP_eq : P = ∑ α ∈ P.support, P.coeff α • MvPolynomial.monomial α 1 := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, ← one_mul (α.prod _),
        ← MvPolynomial.C_1, ← MvPolynomial.monomial_eq]
    conv_lhs => rw [hP_eq]
    conv_rhs => rw [hP_eq]
    simp only [map_sum, map_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← smul_sub]
    congr 1
    have h_hj : linExt b (pbwActMon b (d + 1)) (b i)
        (linExt b (pbwActMon b d) (b j) (MvPolynomial.monomial α 1)) =
        linExt b (pbwActMon b (d + 1)) (b i) (pbwActMon b d j α) := by
      conv_lhs => arg 2; rw [linExt_basis, linExtMon_monomial_one]
    have h_hi : linExt b (pbwActMon b (d + 1)) (b j)
        (linExt b (pbwActMon b d) (b i) (MvPolynomial.monomial α 1)) =
        linExt b (pbwActMon b (d + 1)) (b j) (pbwActMon b d i α) := by
      conv_lhs => arg 2; rw [linExt_basis, linExtMon_monomial_one]
    rw [h_hj, h_hi]
    exact h_main d i j α (hP α hα)
  -- Now prove `h_main` by induction on `d`:
  intro d
  induction d with
  | zero =>
    intro i j α hα
    have hα0 : α = 0 := by
      ext m
      by_contra hm
      have hle : α m ≤ deg α := by
        rw [deg]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hm)
      have hm_pos : 0 < α m := Nat.pos_of_ne_zero hm
      omega
    subst hα0
    have h_step : ∀ a b_idx : I,
        linExt b (pbwActMon b 1) (b a) (pbwActMon b 0 b_idx 0) =
          pbwActMon b 1 a (Finsupp.single b_idx 1) := by
      intro a b_idx
      rw [pbwActMon, zero_add, linExt_basis, linExtMon_monomial_one]
    rw [h_step i j, h_step j i]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hsupp_j : (Finsupp.single j 1 : I →₀ ℕ).support = {j} := by
        ext m; simp [eq_comm]
      have hle_ij : ∀ m ∈ (Finsupp.single j 1 : I →₀ ℕ).support, i ≤ m := by
        intro m hm
        rw [hsupp_j, Finset.mem_singleton] at hm
        subst hm; exact le_of_lt hij
      rw [pbwActMon_of_le b 1 i _ hle_ij]
      have h_not_le : ¬ (∀ m ∈ (Finsupp.single i 1 : I →₀ ℕ).support, j ≤ m) := by
        intro h
        have := h i (by simp)
        exact not_le_of_gt hij this
      have h_deg1 : ¬ deg (Finsupp.single i 1) ≤ 0 := by
        rw [deg_single]; omega
      rw [pbwActMon]
      simp only [h_deg1, ↓reduceIte, h_not_le, ↓reduceDIte]
      have hsupp_i : (Finsupp.single i 1 : I →₀ ℕ).support = {i} := by
        ext m; simp [eq_comm]
      have hmin : (Finsupp.single i 1 : I →₀ ℕ).support.min' ⟨i, by simp⟩ = i := by
        simp
      simp only [hmin, tsub_self, sub_self, pbwActMon, map_zero, add_zero]
      have h_comm : Finsupp.single j 1 + Finsupp.single i 1 =
          Finsupp.single i 1 + Finsupp.single j 1 := add_comm _ _
      rw [h_comm]
      have h_neg : ⁅b i, b j⁆ = -⁅b j, b i⁆ := (lie_skew (b i) (b j)).symm
      rw [h_neg, map_neg, LinearMap.neg_apply]
      abel
    · simp
    · have hsupp_i : (Finsupp.single i 1 : I →₀ ℕ).support = {i} := by
        ext m; simp [eq_comm]
      have hle_ji : ∀ m ∈ (Finsupp.single i 1 : I →₀ ℕ).support, j ≤ m := by
        intro m hm
        rw [hsupp_i, Finset.mem_singleton] at hm
        subst hm; exact le_of_lt hji
      rw [pbwActMon_of_le b 1 j _ hle_ji]
      have h_not_le : ¬ (∀ m ∈ (Finsupp.single j 1 : I →₀ ℕ).support, i ≤ m) := by
        intro h
        have := h j (by simp)
        exact not_le_of_gt hji this
      have h_deg1 : ¬ deg (Finsupp.single j 1) ≤ 0 := by
        rw [deg_single]; omega
      rw [pbwActMon]
      simp only [h_deg1, ↓reduceIte, h_not_le, ↓reduceDIte]
      have hsupp_j : (Finsupp.single j 1 : I →₀ ℕ).support = {j} := by
        ext m; simp [eq_comm]
      have hmin : (Finsupp.single j 1 : I →₀ ℕ).support.min' ⟨j, by simp⟩ = j := by
        simp
      simp only [hmin, tsub_self, sub_self, pbwActMon, map_zero, add_zero]
      have h_comm : Finsupp.single i 1 + Finsupp.single j 1 =
          Finsupp.single j 1 + Finsupp.single i 1 := add_comm _ _
      rw [h_comm]
      abel
  | succ d ih =>
    -- Helper: lift `ih` from monomials to arbitrary `P` with `degLe d P`
    have ih_lin : ∀ (x y : L) (P : MvPolynomial I R), degLe d P →
        linExt b (pbwActMon b (d + 1)) x (linExt b (pbwActMon b d) y P) -
          linExt b (pbwActMon b (d + 1)) y (linExt b (pbwActMon b d) x P) =
        linExt b (pbwActMon b d) ⁅x, y⁆ P := by
      intro x y P hP
      have hrep_x := b.linearCombination_repr x
      have hrep_y := b.linearCombination_repr y
      rw [← hrep_x, ← hrep_y]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, sum_lie, lie_sum, smul_lie, lie_smul,
        Finset.smul_sum]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, smul_smul, mul_comm ((b.repr x) i) ((b.repr y) j),
        ← smul_sub]
      congr 1
      have hP_eq : P = ∑ α ∈ P.support, P.coeff α • MvPolynomial.monomial α 1 := by
        conv_lhs => rw [MvPolynomial.as_sum P]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, ← one_mul (α.prod _),
          ← MvPolynomial.C_1, ← MvPolynomial.monomial_eq]
      conv_lhs => rw [hP_eq]
      conv_rhs => rw [hP_eq]
      simp only [map_sum, map_smul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [← smul_sub]
      congr 1
      have h_hj : linExt b (pbwActMon b (d + 1)) (b i)
          (linExt b (pbwActMon b d) (b j) (MvPolynomial.monomial α 1)) =
          linExt b (pbwActMon b (d + 1)) (b i) (pbwActMon b d j α) := by
        conv_lhs => arg 2; rw [linExt_basis, linExtMon_monomial_one]
      have h_hi : linExt b (pbwActMon b (d + 1)) (b j)
          (linExt b (pbwActMon b d) (b i) (MvPolynomial.monomial α 1)) =
          linExt b (pbwActMon b (d + 1)) (b j) (pbwActMon b d i α) := by
        conv_lhs => arg 2; rw [linExt_basis, linExtMon_monomial_one]
      rw [h_hj, h_hi]
      exact ih i j α (hP α hα)
    -- Also upgrade `ih_lin` to `d + 2` via `linExt_agree` when `degLe d P`
    have ih_lin2 : ∀ (x y : L) (P : MvPolynomial I R), degLe d P →
        linExt b (pbwActMon b (d + 2)) x (linExt b (pbwActMon b (d + 1)) y P) -
          linExt b (pbwActMon b (d + 2)) y (linExt b (pbwActMon b (d + 1)) x P) =
        linExt b (pbwActMon b (d + 1)) ⁅x, y⁆ P := by
      intro x y P hP
      have h_xy := ih_lin x y P hP
      have h1 : linExt b (pbwActMon b (d + 1)) y P = linExt b (pbwActMon b d) y P :=
        linExt_agree b (Nat.le_succ d) y hP
      have h2 : linExt b (pbwActMon b (d + 1)) x P = linExt b (pbwActMon b d) x P :=
        linExt_agree b (Nat.le_succ d) x hP
      have h3 : linExt b (pbwActMon b (d + 2)) x (linExt b (pbwActMon b (d + 1)) y P) =
          linExt b (pbwActMon b (d + 1)) x (linExt b (pbwActMon b d) y P) := by
        rw [h1]
        exact linExt_agree b (Nat.le_succ (d + 1)) x
          (linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) y hP)
      have h4 : linExt b (pbwActMon b (d + 2)) y (linExt b (pbwActMon b (d + 1)) x P) =
          linExt b (pbwActMon b (d + 1)) y (linExt b (pbwActMon b d) x P) := by
        rw [h2]
        exact linExt_agree b (Nat.le_succ (d + 1)) y
          (linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) x hP)
      have h5 : linExt b (pbwActMon b (d + 1)) ⁅x, y⁆ P =
          linExt b (pbwActMon b d) ⁅x, y⁆ P :=
        linExt_agree b (Nat.le_succ d) ⁅x, y⁆ hP
      rw [h3, h4, h5]
      exact h_xy
    intro i j α hα
    by_cases hα_d : deg α ≤ d
    · have h1 : pbwActMon b (d + 1) j α = pbwActMon b d j α :=
        pbwActMon_agree b (Nat.le_succ d) j α hα_d
      have h2 : pbwActMon b (d + 1) i α = pbwActMon b d i α :=
        pbwActMon_agree b (Nat.le_succ d) i α hα_d
      rw [h1, h2]
      have h3 : linExt b (pbwActMon b (d + 2)) (b i) (pbwActMon b d j α) =
          linExt b (pbwActMon b (d + 1)) (b i) (pbwActMon b d j α) :=
        linExt_agree b (Nat.le_succ (d + 1)) (b i) (pbwActMon_degLe b d j α hα_d)
      have h4 : linExt b (pbwActMon b (d + 2)) (b j) (pbwActMon b d i α) =
          linExt b (pbwActMon b (d + 1)) (b j) (pbwActMon b d i α) :=
        linExt_agree b (Nat.le_succ (d + 1)) (b j) (pbwActMon_degLe b d i α hα_d)
      have h5 : linExt b (pbwActMon b (d + 1)) ⁅b i, b j⁆ (MvPolynomial.monomial α 1) =
          linExt b (pbwActMon b d) ⁅b i, b j⁆ (MvPolynomial.monomial α 1) :=
        linExt_agree b (Nat.le_succ d) ⁅b i, b j⁆ (degLe_monomial 1 hα_d)
      rw [h3, h4, h5]
      exact ih i j α hα_d
    · -- Now `deg α = d + 1`
      -- Prove the `i < j` case first, then deduce `j < i` by skew-symmetry and `i = j` trivially
      have h_lt_case : ∀ (i₀ j₀ : I), i₀ < j₀ →
          linExt b (pbwActMon b (d + 2)) (b i₀) (pbwActMon b (d + 1) j₀ α) -
            linExt b (pbwActMon b (d + 2)) (b j₀) (pbwActMon b (d + 1) i₀ α) =
          linExt b (pbwActMon b (d + 1)) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial α 1) := by
        intro i₀ j₀ hij
        by_cases hle_i : ∀ m ∈ α.support, i₀ ≤ m
        · -- `i₀ ≤ m` for all `m ∈ α.support` and `i₀ < j₀`
          have h_j0_eq : linExt b (pbwActMon b (d + 2)) (b j₀) (pbwActMon b (d + 1) i₀ α) =
              pbwActMon b (d + 2) j₀ (α + Finsupp.single i₀ 1) := by
            rw [pbwActMon_of_le b (d + 1) i₀ α hle_i, linExt_basis, linExtMon_monomial_one]
          rw [h_j0_eq]
          have h_not_le : ¬ (∀ m ∈ (α + Finsupp.single i₀ 1).support, j₀ ≤ m) := by
            intro h
            have hi_mem : i₀ ∈ (α + Finsupp.single i₀ 1).support := by
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            exact not_le_of_gt hij (h i₀ hi_mem)
          have h_deg : ¬ deg (α + Finsupp.single i₀ 1) ≤ d + 1 := by
            rw [deg_add, deg_single]; omega
          conv_lhs =>
            rhs
            rw [pbwActMon]
            simp only [h_deg, ↓reduceIte, h_not_le, ↓reduceDIte]
          have hmin : (α + Finsupp.single i₀ 1).support.min'
              ⟨i₀, by rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩ = i₀ := by
            refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun m hm => ?_)
            · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
            · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hm
              by_cases hmi : i₀ = m
              · subst hmi; exact le_rfl
              · simp only [hmi, ↓reduceIte, add_zero] at hm
                exact hle_i m (Finsupp.mem_support_iff.mpr hm)
          have hsub : α + Finsupp.single i₀ 1 - Finsupp.single i₀ 1 = α := by
            ext m; simp
          simp only [hmin, hsub]
          have h_le_aj : ∀ m ∈ (α + Finsupp.single j₀ 1).support, i₀ ≤ m := by
            intro m hm
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hm
            by_cases hmj : j₀ = m
            · subst hmj; exact le_of_lt hij
            · simp only [hmj, ↓reduceIte, add_zero] at hm
              exact hle_i m (Finsupp.mem_support_iff.mpr hm)
          have h_mon_eq : linExt b (pbwActMon b (d + 1)) (b i₀)
              (MvPolynomial.monomial (α + Finsupp.single j₀ 1) 1) =
              MvPolynomial.monomial (α + Finsupp.single i₀ 1 + Finsupp.single j₀ 1) 1 := by
            rw [linExt_basis, linExtMon_monomial_one, pbwActMon_of_le b (d + 1) i₀ _ h_le_aj,
              add_right_comm]
          have h_lin_sub : linExt b (pbwActMon b (d + 1)) (b i₀)
              (pbwActMon b (d + 1) j₀ α - MvPolynomial.monomial (α + Finsupp.single j₀ 1) 1) =
              linExt b (pbwActMon b (d + 1)) (b i₀) (pbwActMon b (d + 1) j₀ α) -
                MvPolynomial.monomial (α + Finsupp.single i₀ 1 + Finsupp.single j₀ 1) 1 := by
            rw [map_sub, h_mon_eq]
          have h_agree_tail : linExt b (pbwActMon b (d + 2)) (b i₀) (pbwActMon b (d + 1) j₀ α) =
              linExt b (pbwActMon b (d + 1)) (b i₀) (pbwActMon b (d + 1) j₀ α) := by
            have h_deg_sub := pbwActMon_sub_degLe b (d + 1) j₀ α hα
            have h_agree_sub : linExt b (pbwActMon b (d + 2)) (b i₀)
                (pbwActMon b (d + 1) j₀ α - MvPolynomial.monomial (α + Finsupp.single j₀ 1) 1) =
                linExt b (pbwActMon b (d + 1)) (b i₀)
                  (pbwActMon b (d + 1) j₀ α - MvPolynomial.monomial (α + Finsupp.single j₀ 1) 1) :=
              linExt_agree b (Nat.le_succ (d + 1)) (b i₀) h_deg_sub
            have h_agree_mon : linExt b (pbwActMon b (d + 2)) (b i₀)
                (MvPolynomial.monomial (α + Finsupp.single j₀ 1) 1) =
                linExt b (pbwActMon b (d + 1)) (b i₀)
                  (MvPolynomial.monomial (α + Finsupp.single j₀ 1) 1) := by
              rw [linExt_basis, linExtMon_monomial_one, linExt_basis, linExtMon_monomial_one,
                pbwActMon_of_le b (d + 2) i₀ _ h_le_aj, pbwActMon_of_le b (d + 1) i₀ _ h_le_aj]
            have := congrArg₂ (· + ·) h_agree_sub h_agree_mon
            simpa only [← map_add, sub_add_cancel] using this
          rw [h_agree_tail, h_lin_sub]
          have h_skew : ⁅b j₀, b i₀⁆ = -⁅b i₀, b j₀⁆ := (lie_skew (b j₀) (b i₀)).symm
          rw [h_skew, map_neg, LinearMap.neg_apply]
          abel
        · -- Now `¬ (∀ m ∈ α.support, i₀ ≤ m)`, so `k := α.support.min' < i₀ < j₀`
          have hne : α.support.Nonempty := by
            push Not at hle_i
            exact ⟨hle_i.choose, hle_i.choose_spec.1⟩
          set k := α.support.min' hne
          have hk_mem : k ∈ α.support := Finset.min'_mem α.support hne
          have hk_le : ∀ m ∈ α.support, k ≤ m := fun m hm => Finset.min'_le α.support m hm
          have hk_lt_i : k < i₀ := by
            push Not at hle_i
            rcases hle_i with ⟨m₀, hm₀, hm₀_lt⟩
            exact lt_of_le_of_lt (hk_le m₀ hm₀) hm₀_lt
          have hk_lt_j : k < j₀ := lt_trans hk_lt_i hij
          have h_not_le_j : ¬ (∀ m ∈ α.support, j₀ ≤ m) := fun h => not_le_of_gt hk_lt_j (h k hk_mem)
          set β := α - Finsupp.single k 1
          have hk_pos : 1 ≤ α k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk_mem))
          have hα_eq : α = β + Finsupp.single k 1 := by
            ext m
            simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hm : m = k
            · subst hm; simp; omega
            · simp [Ne.symm hm]
          have hβ_deg : deg β ≤ d := by
            have hdeg : deg α = deg β + 1 := by rw [hα_eq, deg_add, deg_single]
            omega
          have hk_le_β : ∀ m ∈ β.support, k ≤ m := fun m hm => by
            apply hk_le m
            rw [Finsupp.mem_support_iff] at hm ⊢
            intro h0; apply hm; simp [β, h0]
          -- Helper to simplify `pbwActMon b (d + 1) l α` for `k < l`
          have h_expand : ∀ (l : I), k < l →
              pbwActMon b (d + 1) l α =
                linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d l β) +
                  linExt b (pbwActMon b d) ⁅b l, b k⁆ (MvPolynomial.monomial β 1) := by
            intro l hkl
            have h_not_le_l : ¬ (∀ m ∈ α.support, l ≤ m) := fun h => not_le_of_gt hkl (h k hk_mem)
            have h_eq_rhs : pbwActMon b (d + 1) l α =
                MvPolynomial.monomial (α + Finsupp.single l 1) 1 +
                  linExt b (pbwActMon b d) (b k)
                    (pbwActMon b d l β - MvPolynomial.monomial (β + Finsupp.single l 1) 1) +
                  linExt b (pbwActMon b d) ⁅b l, b k⁆ (MvPolynomial.monomial β 1) := by
              conv_lhs => rw [pbwActMon]
              split_ifs
              rfl
            rw [h_eq_rhs]
            have h_le_βl : ∀ m ∈ (β + Finsupp.single l 1).support, k ≤ m := by
              intro m hm
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hm
              by_cases hml : l = m
              · subst hml; exact le_of_lt hkl
              · simp only [hml, ↓reduceIte, add_zero] at hm
                exact hk_le_β m (Finsupp.mem_support_iff.mpr hm)
            have h_k_mon : linExt b (pbwActMon b d) (b k)
                (MvPolynomial.monomial (β + Finsupp.single l 1) 1) =
                MvPolynomial.monomial (α + Finsupp.single l 1) 1 := by
              rw [linExt_basis, linExtMon_monomial_one, pbwActMon_of_le b d k _ h_le_βl,
                hα_eq, add_right_comm]
            have h_agree_bk : linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d l β) =
                linExt b (pbwActMon b d) (b k) (pbwActMon b d l β) := by
              set P_l := pbwActMon b d l β - MvPolynomial.monomial (β + Finsupp.single l 1) 1
              have hP_l : degLe d P_l := pbwActMon_sub_degLe b d l β hβ_deg
              have hsplit : pbwActMon b d l β = MvPolynomial.monomial (β + Finsupp.single l 1) 1 + P_l := by
                simp [P_l]
              rw [hsplit, map_add, map_add, linExt_agree b (Nat.le_succ d) (b k) hP_l,
                linExt_basis, linExtMon_monomial_one, linExt_basis, linExtMon_monomial_one,
                pbwActMon_of_le b (d + 1) k _ h_le_βl, pbwActMon_of_le b d k _ h_le_βl]
            rw [h_agree_bk, map_sub, h_k_mon]
            abel
          -- Commutation of `b l` and `b k` on `pbwActMon b d m β` at level `d + 2`
          have h_comm_bk : ∀ (l m : I), k < l → k < m →
              linExt b (pbwActMon b (d + 2)) (b l)
                (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d m β)) -
              linExt b (pbwActMon b (d + 2)) (b k)
                (linExt b (pbwActMon b (d + 1)) (b l) (pbwActMon b d m β)) =
              linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆ (pbwActMon b d m β) := by
            intro l m hkl hkm
            set P_m := pbwActMon b d m β - MvPolynomial.monomial (β + Finsupp.single m 1) 1
            have hP_m : degLe d P_m := pbwActMon_sub_degLe b d m β hβ_deg
            have h_split : pbwActMon b d m β = MvPolynomial.monomial (β + Finsupp.single m 1) 1 + P_m := by
              simp [P_m]
            rw [h_split, map_add, map_add, map_add, map_add, map_add]
            have h_Pm_eq := ih_lin2 (b l) (b k) P_m hP_m
            have h_le_βm : ∀ u ∈ (β + Finsupp.single m 1).support, k ≤ u := by
              intro u hu
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
              by_cases hum : m = u
              · subst hum; exact le_of_lt hkm
              · simp only [hum, ↓reduceIte, add_zero] at hu
                exact hk_le_β u (Finsupp.mem_support_iff.mpr hu)
            have h_k_bm : linExt b (pbwActMon b (d + 1)) (b k)
                (MvPolynomial.monomial (β + Finsupp.single m 1) 1) =
                MvPolynomial.monomial (α + Finsupp.single m 1) 1 := by
              rw [linExt_basis, linExtMon_monomial_one, pbwActMon_of_le b (d + 1) k _ h_le_βm,
                hα_eq, add_right_comm]
            have h_l_am : linExt b (pbwActMon b (d + 2)) (b l)
                (MvPolynomial.monomial (α + Finsupp.single m 1) 1) =
                pbwActMon b (d + 2) l (α + Finsupp.single m 1) := by
              rw [linExt_basis, linExtMon_monomial_one]
            have hk_am : k ∈ (α + Finsupp.single m 1).support := by
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
              by_cases hmk : m = k
              · subst hmk; omega
              · simp only [hmk, ↓reduceIte, add_zero]; exact Finsupp.mem_support_iff.mp hk_mem
            have h_not_le_am : ¬ (∀ u ∈ (α + Finsupp.single m 1).support, l ≤ u) := fun h =>
              not_le_of_gt hkl (h k hk_am)
            have h_deg_am : ¬ deg (α + Finsupp.single m 1) ≤ d + 1 := by
              rw [deg_add, deg_single]; omega
            have h_min_am : (α + Finsupp.single m 1).support.min' ⟨k, hk_am⟩ = k := by
              refine le_antisymm (Finset.min'_le _ _ hk_am) (Finset.le_min' _ _ _ fun u hu => ?_)
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
              by_cases hmu : m = u
              · subst hmu; exact le_of_lt hkm
              · simp only [hmu, ↓reduceIte, add_zero] at hu
                exact hk_le u (Finsupp.mem_support_iff.mpr hu)
            have h_sub_am : α + Finsupp.single m 1 - Finsupp.single k 1 = β + Finsupp.single m 1 := by
              rw [hα_eq, add_right_comm]
              ext u; simp
            have h_le_βml : ∀ u ∈ (β + Finsupp.single m 1 + Finsupp.single l 1).support, k ≤ u := by
              intro u hu
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
              by_cases hul : l = u
              · subst hul; exact le_of_lt hkl
              · simp only [hul, ↓reduceIte, add_zero] at hu
                exact h_le_βm u (Finsupp.mem_support_iff.mpr hu)
            have h_mon_eq : pbwActMon b (d + 2) l (α + Finsupp.single m 1) =
                linExt b (pbwActMon b (d + 1)) (b k)
                  (pbwActMon b (d + 1) l (β + Finsupp.single m 1)) +
                  linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆
                    (MvPolynomial.monomial (β + Finsupp.single m 1) 1) := by
              have h_unfold : pbwActMon b (d + 2) l (α + Finsupp.single m 1) =
                  MvPolynomial.monomial (α + Finsupp.single m 1 + Finsupp.single l 1) 1 +
                    linExt b (pbwActMon b (d + 1)) (b k)
                      (pbwActMon b (d + 1) l (β + Finsupp.single m 1) -
                        MvPolynomial.monomial (β + Finsupp.single m 1 + Finsupp.single l 1) 1) +
                    linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆
                      (MvPolynomial.monomial (β + Finsupp.single m 1) 1) := by
                conv_lhs => rw [pbwActMon]
                split_ifs
                have hm_eq : (α + Finsupp.single m 1).support.min' _ = k := h_min_am
                dsimp only
                rw [hm_eq, h_sub_am]
              rw [h_unfold]
              have h_k_mon : linExt b (pbwActMon b (d + 1)) (b k)
                  (MvPolynomial.monomial (β + Finsupp.single m 1 + Finsupp.single l 1) 1) =
                  MvPolynomial.monomial (α + Finsupp.single m 1 + Finsupp.single l 1) 1 := by
                rw [linExt_basis, linExtMon_monomial_one, pbwActMon_of_le b (d + 1) k _ h_le_βml,
                  hα_eq]
                congr 1; abel_nf
              rw [map_sub, h_k_mon]
              abel
            have h_l_bm : linExt b (pbwActMon b (d + 1)) (b l)
                (MvPolynomial.monomial (β + Finsupp.single m 1) 1) =
                pbwActMon b (d + 1) l (β + Finsupp.single m 1) := by
              rw [linExt_basis, linExtMon_monomial_one]
            have h_agree_k : linExt b (pbwActMon b (d + 2)) (b k)
                (pbwActMon b (d + 1) l (β + Finsupp.single m 1)) =
                linExt b (pbwActMon b (d + 1)) (b k)
                  (pbwActMon b (d + 1) l (β + Finsupp.single m 1)) := by
              have h_deg_bm : deg (β + Finsupp.single m 1) ≤ d + 1 := by
                rw [deg_add, deg_single]; omega
              have h_sub_bm := pbwActMon_sub_degLe b (d + 1) l (β + Finsupp.single m 1) h_deg_bm
              have h_agree_sub := linExt_agree b (Nat.le_succ (d + 1)) (b k) h_sub_bm
              have h_agree_mon : linExt b (pbwActMon b (d + 2)) (b k)
                  (MvPolynomial.monomial (β + Finsupp.single m 1 + Finsupp.single l 1) 1) =
                  linExt b (pbwActMon b (d + 1)) (b k)
                    (MvPolynomial.monomial (β + Finsupp.single m 1 + Finsupp.single l 1) 1) := by
                rw [linExt_basis, linExtMon_monomial_one, linExt_basis, linExtMon_monomial_one,
                  pbwActMon_of_le b (d + 2) k _ h_le_βml, pbwActMon_of_le b (d + 1) k _ h_le_βml]
              have := congrArg₂ (· + ·) h_agree_sub h_agree_mon
              simpa only [← map_add, sub_add_cancel] using this
            rw [h_k_bm, h_l_am, h_mon_eq, h_l_bm, h_agree_k]
            -- Combine `h_Pm_eq` and the monomial part
            calc linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b (d + 1) l (β + Finsupp.single m 1)) +
                  linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆ (MvPolynomial.monomial (β + Finsupp.single m 1) 1) +
                  linExt b (pbwActMon b (d + 2)) (b l) (linExt b (pbwActMon b (d + 1)) (b k) P_m) -
                  (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b (d + 1) l (β + Finsupp.single m 1)) +
                    linExt b (pbwActMon b (d + 2)) (b k) (linExt b (pbwActMon b (d + 1)) (b l) P_m))
                = linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆ (MvPolynomial.monomial (β + Finsupp.single m 1) 1) +
                    (linExt b (pbwActMon b (d + 2)) (b l) (linExt b (pbwActMon b (d + 1)) (b k) P_m) -
                      linExt b (pbwActMon b (d + 2)) (b k) (linExt b (pbwActMon b (d + 1)) (b l) P_m)) := by abel
              _ = linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆ (MvPolynomial.monomial (β + Finsupp.single m 1) 1) +
                    linExt b (pbwActMon b (d + 1)) ⁅b l, b k⁆ P_m := by rw [h_Pm_eq]
          -- Now put everything together for `i₀` and `j₀`
          rw [h_expand j₀ hk_lt_j, h_expand i₀ hk_lt_i, map_add, map_add]
          have h_ij_bk := h_comm_bk i₀ j₀ hk_lt_i hk_lt_j
          have h_ji_bk := h_comm_bk j₀ i₀ hk_lt_j hk_lt_i
          have h_ih_β : linExt b (pbwActMon b (d + 1)) (b i₀) (pbwActMon b d j₀ β) -
              linExt b (pbwActMon b (d + 1)) (b j₀) (pbwActMon b d i₀ β) =
              linExt b (pbwActMon b d) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial β 1) :=
            ih i₀ j₀ β hβ_deg
          have h_bk_ih : linExt b (pbwActMon b (d + 2)) (b k)
              (linExt b (pbwActMon b (d + 1)) (b i₀) (pbwActMon b d j₀ β) -
                linExt b (pbwActMon b (d + 1)) (b j₀) (pbwActMon b d i₀ β)) =
              linExt b (pbwActMon b (d + 1)) (b k)
                (linExt b (pbwActMon b d) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial β 1)) := by
            rw [h_ih_β]
            exact linExt_agree b (Nat.le_succ (d + 1)) (b k)
              (linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) ⁅b i₀, b j₀⁆
                (degLe_monomial 1 hβ_deg))
          have h_ijk_1 := ih_lin (b i₀) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1) (degLe_monomial 1 hβ_deg)
          have h_jik_1 := ih_lin (b j₀) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1) (degLe_monomial 1 hβ_deg)
          have h_ij_k_1 := ih_lin ⁅b i₀, b j₀⁆ (b k) (MvPolynomial.monomial β 1) (degLe_monomial 1 hβ_deg)
          -- Upgrade `d + 1` -> `d + 2` in `h_ijk_1` and `h_jik_1`
          have h_ijk_2 : linExt b (pbwActMon b (d + 2)) (b i₀)
              (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) -
              linExt b (pbwActMon b (d + 1)) ⁅b j₀, b k⁆
                (linExt b (pbwActMon b d) (b i₀) (MvPolynomial.monomial β 1)) =
              linExt b (pbwActMon b d) ⁅b i₀, ⁅b j₀, b k⁆⁆ (MvPolynomial.monomial β 1) := by
            have h_ag : linExt b (pbwActMon b (d + 2)) (b i₀)
                (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) =
                linExt b (pbwActMon b (d + 1)) (b i₀)
                  (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) :=
              linExt_agree b (Nat.le_succ (d + 1)) (b i₀)
                (linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) ⁅b j₀, b k⁆
                  (degLe_monomial 1 hβ_deg))
            rw [h_ag]
            exact h_ijk_1
          have h_jik_2 : linExt b (pbwActMon b (d + 2)) (b j₀)
              (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1)) -
              linExt b (pbwActMon b (d + 1)) ⁅b i₀, b k⁆
                (linExt b (pbwActMon b d) (b j₀) (MvPolynomial.monomial β 1)) =
              linExt b (pbwActMon b d) ⁅b j₀, ⁅b i₀, b k⁆⁆ (MvPolynomial.monomial β 1) := by
            have h_ag : linExt b (pbwActMon b (d + 2)) (b j₀)
                (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1)) =
                linExt b (pbwActMon b (d + 1)) (b j₀)
                  (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1)) :=
              linExt_agree b (Nat.le_succ (d + 1)) (b j₀)
                (linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) ⁅b i₀, b k⁆
                  (degLe_monomial 1 hβ_deg))
            rw [h_ag]
            exact h_jik_1
          have h_pbw_jβ : linExt b (pbwActMon b d) (b j₀) (MvPolynomial.monomial β 1) =
              pbwActMon b d j₀ β := by
            rw [linExt_basis, linExtMon_monomial_one]
          have h_pbw_iβ : linExt b (pbwActMon b d) (b i₀) (MvPolynomial.monomial β 1) =
              pbwActMon b d i₀ β := by
            rw [linExt_basis, linExtMon_monomial_one]
          have h_pbw_kβ : linExt b (pbwActMon b d) (b k) (MvPolynomial.monomial β 1) =
              MvPolynomial.monomial α 1 := by
            rw [linExt_basis, linExtMon_monomial_one, pbwActMon_of_le b d k β hk_le_β, hα_eq]
          have h_agree_ijk : linExt b (pbwActMon b (d + 1)) ⁅b j₀, b k⁆ (pbwActMon b d i₀ β) =
              linExt b (pbwActMon b (d + 1)) ⁅b j₀, b k⁆
                (linExt b (pbwActMon b d) (b i₀) (MvPolynomial.monomial β 1)) := by
            rw [h_pbw_iβ]
          have h_agree_jik : linExt b (pbwActMon b (d + 1)) ⁅b i₀, b k⁆ (pbwActMon b d j₀ β) =
              linExt b (pbwActMon b (d + 1)) ⁅b i₀, b k⁆
                (linExt b (pbwActMon b d) (b j₀) (MvPolynomial.monomial β 1)) := by
            rw [h_pbw_jβ]
          have h_agree_k : linExt b (pbwActMon b (d + 1)) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial α 1) =
              linExt b (pbwActMon b (d + 1)) ⁅b i₀, b j₀⁆
                (linExt b (pbwActMon b d) (b k) (MvPolynomial.monomial β 1)) := by
            rw [h_pbw_kβ]
          have h_jacobi : ⁅b i₀, ⁅b j₀, b k⁆⁆ - ⁅b j₀, ⁅b i₀, b k⁆⁆ = ⁅⁅b i₀, b j₀⁆, b k⁆ := by
            rw [leibniz_lie]
            abel
          have h_jacobi_lin : linExt b (pbwActMon b d) ⁅b i₀, ⁅b j₀, b k⁆⁆ (MvPolynomial.monomial β 1) -
              linExt b (pbwActMon b d) ⁅b j₀, ⁅b i₀, b k⁆⁆ (MvPolynomial.monomial β 1) =
              linExt b (pbwActMon b d) ⁅⁅b i₀, b j₀⁆, b k⁆ (MvPolynomial.monomial β 1) := by
            rw [← LinearMap.sub_apply, ← map_sub, h_jacobi]
          -- Combine all linear identities
          have h_lhs : linExt b (pbwActMon b (d + 2)) (b i₀)
                (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d j₀ β)) +
                linExt b (pbwActMon b (d + 2)) (b i₀)
                  (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) -
                (linExt b (pbwActMon b (d + 2)) (b j₀)
                  (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d i₀ β)) +
                  linExt b (pbwActMon b (d + 2)) (b j₀)
                    (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1))) =
                linExt b (pbwActMon b (d + 1)) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial α 1) := by
            calc linExt b (pbwActMon b (d + 2)) (b i₀)
                  (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d j₀ β)) +
                  linExt b (pbwActMon b (d + 2)) (b i₀)
                    (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) -
                  (linExt b (pbwActMon b (d + 2)) (b j₀)
                    (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d i₀ β)) +
                    linExt b (pbwActMon b (d + 2)) (b j₀)
                      (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1)))
                = (linExt b (pbwActMon b (d + 2)) (b i₀)
                      (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d j₀ β)) -
                    linExt b (pbwActMon b (d + 2)) (b k)
                      (linExt b (pbwActMon b (d + 1)) (b i₀) (pbwActMon b d j₀ β))) -
                  (linExt b (pbwActMon b (d + 2)) (b j₀)
                      (linExt b (pbwActMon b (d + 1)) (b k) (pbwActMon b d i₀ β)) -
                    linExt b (pbwActMon b (d + 2)) (b k)
                      (linExt b (pbwActMon b (d + 1)) (b j₀) (pbwActMon b d i₀ β))) +
                  linExt b (pbwActMon b (d + 2)) (b k)
                    (linExt b (pbwActMon b (d + 1)) (b i₀) (pbwActMon b d j₀ β) -
                      linExt b (pbwActMon b (d + 1)) (b j₀) (pbwActMon b d i₀ β)) +
                  (linExt b (pbwActMon b (d + 2)) (b i₀)
                      (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) -
                    linExt b (pbwActMon b (d + 2)) (b j₀)
                      (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1))) := by
                    rw [map_sub]; abel
              _ = linExt b (pbwActMon b (d + 1)) ⁅b i₀, b k⁆ (pbwActMon b d j₀ β) -
                    linExt b (pbwActMon b (d + 1)) ⁅b j₀, b k⁆ (pbwActMon b d i₀ β) +
                    linExt b (pbwActMon b (d + 1)) (b k)
                      (linExt b (pbwActMon b d) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial β 1)) +
                    (linExt b (pbwActMon b (d + 2)) (b i₀)
                        (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) -
                      linExt b (pbwActMon b (d + 2)) (b j₀)
                        (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1))) := by
                    rw [h_ij_bk, h_ji_bk, h_bk_ih]
              _ = (linExt b (pbwActMon b (d + 2)) (b i₀)
                      (linExt b (pbwActMon b d) ⁅b j₀, b k⁆ (MvPolynomial.monomial β 1)) -
                    linExt b (pbwActMon b (d + 1)) ⁅b j₀, b k⁆
                      (linExt b (pbwActMon b d) (b i₀) (MvPolynomial.monomial β 1))) -
                  (linExt b (pbwActMon b (d + 2)) (b j₀)
                      (linExt b (pbwActMon b d) ⁅b i₀, b k⁆ (MvPolynomial.monomial β 1)) -
                    linExt b (pbwActMon b (d + 1)) ⁅b i₀, b k⁆
                      (linExt b (pbwActMon b d) (b j₀) (MvPolynomial.monomial β 1))) +
                  linExt b (pbwActMon b (d + 1)) (b k)
                    (linExt b (pbwActMon b d) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial β 1)) := by
                    rw [h_agree_ijk, h_agree_jik]; abel
              _ = (linExt b (pbwActMon b d) ⁅b i₀, ⁅b j₀, b k⁆⁆ (MvPolynomial.monomial β 1) -
                    linExt b (pbwActMon b d) ⁅b j₀, ⁅b i₀, b k⁆⁆ (MvPolynomial.monomial β 1)) +
                  linExt b (pbwActMon b (d + 1)) (b k)
                    (linExt b (pbwActMon b d) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial β 1)) := by
                    rw [h_ijk_2, h_jik_2]
              _ = linExt b (pbwActMon b d) ⁅⁅b i₀, b j₀⁆, b k⁆ (MvPolynomial.monomial β 1) +
                  linExt b (pbwActMon b (d + 1)) (b k)
                    (linExt b (pbwActMon b d) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial β 1)) := by
                    rw [h_jacobi_lin]
              _ = linExt b (pbwActMon b (d + 1)) ⁅b i₀, b j₀⁆
                    (linExt b (pbwActMon b d) (b k) (MvPolynomial.monomial β 1)) := by
                    rw [← h_ij_k_1]; abel
              _ = linExt b (pbwActMon b (d + 1)) ⁅b i₀, b j₀⁆ (MvPolynomial.monomial α 1) := by
                    rw [← h_agree_k]
          exact h_lhs
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact h_lt_case i j hij
      · simp
      · have h := h_lt_case j i hji
        have h_skew : ⁅b i, b j⁆ = -⁅b j, b i⁆ := (lie_skew (b i) (b j)).symm
        rw [h_skew, map_neg, LinearMap.neg_apply, ← h]
        abel

private noncomputable def pbwActEnd (b : Module.Basis I R L) (x : L) :
    Module.End R (MvPolynomial I R) where
  toFun P := ∑ α ∈ P.support, P.coeff α • linExt b (pbwActMon b (deg α)) x (MvPolynomial.monomial α 1)
  map_add' P Q := by
    classical
    let s := P.support ∪ Q.support
    have hPQ : (P + Q).support ⊆ s := MvPolynomial.support_add
    have hP : P.support ⊆ s := Finset.subset_union_left
    have hQ : Q.support ⊆ s := Finset.subset_union_right
    rw [Finset.sum_subset hPQ (fun α _ hα => by
          have hc : (P + Q).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      Finset.sum_subset hP (fun α _ hα => by
          have hc : P.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      Finset.sum_subset hQ (fun α _ hα => by
          have hc : Q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_add]
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul]
  map_smul' r P := by
    classical
    simp only [RingHom.id_apply]
    have hrP : (r • P).support ⊆ P.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hrP (fun α _ hα => by
          have hc : (r • P).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma pbwActEnd_eq_linExt (b : Module.Basis I R L)
    {d : ℕ} (x : L) {P : MvPolynomial I R} (hP : degLe d P) :
    pbwActEnd b x P = linExt b (pbwActMon b d) x P := by
  classical
  simp only [pbwActEnd, LinearMap.coe_mk, AddHom.coe_mk]
  have hP_eq : P = ∑ α ∈ P.support, P.coeff α • MvPolynomial.monomial α 1 := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, ← one_mul (α.prod _),
      ← MvPolynomial.C_1, ← MvPolynomial.monomial_eq]
  conv_rhs => rw [hP_eq]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun α hα => ?_
  congr 1
  exact (linExt_agree b (hP α hα) x (degLe_monomial 1 le_rfl)).symm

section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private noncomputable def pbwAct (b : Module.Basis I R L) :
    L →ₗ⁅R⁆ Module.End R (MvPolynomial I R) where
  toFun := pbwActEnd b
  map_add' x y := by
    apply LinearMap.ext
    intro P
    change pbwActEnd b (x + y) P = pbwActEnd b x P + pbwActEnd b y P
    simp only [pbwActEnd, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext
    intro P
    change pbwActEnd b (r • x) P = r • pbwActEnd b x P
    simp only [pbwActEnd, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      smul_comm r, Finset.smul_sum]
  map_lie' {x y} := by
    apply LinearMap.ext
    intro P
    classical
    let d := P.support.sup deg
    have hP : degLe d P := fun α hα => Finset.le_sup hα
    have hy : degLe (d + 1) (pbwActEnd b y P) := by
      rw [pbwActEnd_eq_linExt b y hP]
      exact linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) y hP
    have hx : degLe (d + 1) (pbwActEnd b x P) := by
      rw [pbwActEnd_eq_linExt b x hP]
      exact linExt_degLe b (pbwActMon b d) (pbwActMon_degLe b d) x hP
    change pbwActEnd b ⁅x, y⁆ P =
        pbwActEnd b x (pbwActEnd b y P) - pbwActEnd b y (pbwActEnd b x P)
    rw [pbwActEnd_eq_linExt b ⁅x, y⁆ hP,
      pbwActEnd_eq_linExt b x hy, pbwActEnd_eq_linExt b y hP,
      pbwActEnd_eq_linExt b y hx, pbwActEnd_eq_linExt b x hP]
    exact (pbwActMon_lie b d x y P hP).symm

private lemma pbwAct_lift_monomial (b : Module.Basis I R L) :
    ∀ (α : I →₀ ℕ),
      UniversalEnvelopingAlgebra.lift R (pbwAct b) (pbwMonomial b α) 1 =
        MvPolynomial.monomial α 1 := by
  classical
  suffices h : ∀ (d : ℕ) (α : I →₀ ℕ), deg α = d →
      UniversalEnvelopingAlgebra.lift R (pbwAct b) (pbwMonomial b α) 1 =
        MvPolynomial.monomial α 1 from fun α => h (deg α) α rfl
  intro d
  induction d with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext m
      by_contra hm
      have hle : α m ≤ deg α := by
        rw [deg]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hm)
      have hm_pos : 0 < α m := Nat.pos_of_ne_zero hm
      omega
    subst hα0
    rw [pbwMonomial_zero, map_one (UniversalEnvelopingAlgebra.lift R (pbwAct b))]
    rfl
  | succ d ih =>
    intro α hα
    have hne : α.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp only [deg, Finsupp.sum, hemp, Finset.sum_empty] at hα
      omega
    set i := α.support.min' hne
    have hi_mem : i ∈ α.support := Finset.min'_mem α.support hne
    have hle : ∀ j ∈ α.support, i ≤ j := fun j hj => Finset.min'_le α.support j hj
    set β := α - Finsupp.single i 1
    have hi_pos : 1 ≤ α i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem))
    have hα_eq : α = β + Finsupp.single i 1 := by
      ext m
      simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hm : m = i
      · subst hm; simp; omega
      · simp [Ne.symm hm]
    have hβ_deg : deg β = d := by
      have hdeg : deg α = deg β + 1 := by rw [hα_eq, deg_add, deg_single]
      omega
    have hle_β : ∀ j ∈ β.support, i ≤ j := fun j hj => by
      apply hle j
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro h0; apply hj; simp [β, h0]
    have h_pbw : pbwMonomial b α = UniversalEnvelopingAlgebra.ι R (b i) * pbwMonomial b β := by
      rw [hα_eq, ι_mul_pbwMonomial_of_le b i β hle_β]
    rw [h_pbw, map_mul, mul_apply_eq_comp, ih β hβ_deg]
    have h_lift_ι : UniversalEnvelopingAlgebra.lift R (pbwAct b) (UniversalEnvelopingAlgebra.ι R (b i)) =
        pbwAct b (b i) :=
      UniversalEnvelopingAlgebra.lift_ι_apply R (pbwAct b) (b i)
    rw [h_lift_ι]
    change pbwActEnd b (b i) (MvPolynomial.monomial β 1) = MvPolynomial.monomial α 1
    rw [pbwActEnd_eq_linExt b (b i) (degLe_monomial 1 (le_of_eq hβ_deg)),
      linExt_basis, linExtMon_monomial_one, pbwActMon_of_le b d i β hle_β, ← hα_eq]

/-- **Linear independence of ordered PBW monomials**: for any ordered `R`-basis
`b : Module.Basis I R L`, the family `pbwMonomial b : (I →₀ ℕ) → UniversalEnvelopingAlgebra R L`
is `R`-linearly independent. -/
theorem pbwMonomial_linearIndependent (b : Module.Basis I R L) :
    LinearIndependent R (pbwMonomial b) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let Φ : UniversalEnvelopingAlgebra R L →ₗ[R] MvPolynomial I R :=
    { toFun := fun u => UniversalEnvelopingAlgebra.lift R (pbwAct b) u 1
      map_add' := fun u v => by simp
      map_smul' := fun r u => by simp }
  have hΦ := congrArg Φ hc
  simp only [map_sum, map_smul, map_zero, Φ, LinearMap.coe_mk, AddHom.coe_mk] at hΦ
  have h_eq : ∑ α ∈ s, c α • MvPolynomial.monomial α (1 : R) = 0 := by
    refine Eq.trans ?_ hΦ
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pbwAct_lift_monomial b α]
  have hcoeff := congrArg (fun P : MvPolynomial I R => P.coeff i) h_eq
  simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum,
    AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    MvPolynomial.coeff_monomial] at hcoeff
  simpa [hi] using hcoeff

/-- **Poincaré-Birkhoff-Witt (PBW) Basis Theorem**: for a Lie algebra `L` over a commutative
ring `R` with an ordered `R`-module basis `b : Module.Basis I R L` (`[LinearOrder I]`),
the ordered PBW monomials `pbwMonomial b α` form an `R`-module basis of
`UniversalEnvelopingAlgebra R L`. -/
noncomputable def pbw_basis (b : Module.Basis I R L) :
    Module.Basis (I →₀ ℕ) R (UniversalEnvelopingAlgebra R L) :=
  Module.Basis.mk (pbwMonomial_linearIndependent b) (le_of_eq (pbwMonomial_span b).symm)

end

end PBWBasis

end PoincareBirkhoffWitt
