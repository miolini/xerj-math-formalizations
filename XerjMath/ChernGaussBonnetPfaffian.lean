module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Chern-Gauss-Bonnet Theorem: Pfaffian and Euler Form

Formalization of the algebraic theory of the Pfaffian and the `SO(2m)`-invariance of the
Euler form `Pf(Ω / 2π)` in the Chern-Gauss-Bonnet theorem:

1. **Pfaffian** (`pfaffian M`): combinatorial definition over any commutative ring `R`
   as the signed sum over canonical perfect matchings of `Fin (2 * m)`.
2. **Congruence invariance** (`pfaffian_transpose_mul_mul`):
   for any `2m × 2m` alternating matrix `M` (`IsAlt M`) and any `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`,
   `pfaffian (Aᵀ * M * A) = A.det * pfaffian M`.
   In particular, for `A ∈ SO(2m)` (`A.det = 1`), `pfaffian (Aᵀ * M * A) = pfaffian M`,
   establishing `SO(2m)`-invariance of the Euler form `Pf(Ω / 2π)` (`eulerForm_so_invariant`).
3. **Pfaffian squared equals determinant** (`pfaffian_sq_eq_det`):
   `(pfaffian M) ^ 2 = M.det` for every alternating matrix `M`.
4. **Block-diagonal multiplicativity** (`pfaffian_blockDiag`):
   `pfaffian (blockDiag M₁ M₂) = pfaffian M₁ * pfaffian M₂`.
5. **2D Gaussian curvature specialization** (`pfaffian_fin2`, `pfaffian_curvature_2d`):
   for `2m = 2`, `pfaffian !![0, K; -K, 0] = K`.
-/

noncomputable section

open Matrix Finset Equiv

public section

namespace ChernGaussBonnetPfaffian

/-- An alternating matrix over a commutative ring `R`: `M i i = 0` and `M i j = -M j i`. -/
def IsAlt {n R : Type*} [CommRing R] (M : Matrix n n R) : Prop :=
  (∀ i, M i i = 0) ∧ (∀ i j, M i j = -M j i)

lemma isAlt_transpose_mul_mul {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {M : Matrix n n R} (hM : IsAlt M) (A : Matrix n n R) :
    IsAlt (Aᵀ * M * A) := by
  dsimp [IsAlt]
  constructor
  · intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h_pair : ∑ x : n, (∑ x_1 : n, A x_1 i * M x_1 x) * A x i =
        ∑ p : n × n, A p.2 i * A p.1 i * M p.2 p.1 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [h_pair]
    have h_split : (univ : Finset (n × n)) =
        (univ.filter fun p : n × n => p.1 = p.2) ∪
          ((univ.filter fun p : n × n => p.1 < p.2) ∪
            (univ.filter fun p : n × n => p.2 < p.1)) := by
      ext p
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro _
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · intro _; trivial
    have h_disj1 : Disjoint (univ.filter fun p : n × n => p.1 = p.2)
        ((univ.filter fun p : n × n => p.1 < p.2) ∪
          (univ.filter fun p : n × n => p.2 < p.1)) := by
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter, mem_union, mem_univ, true_and] at hp1 hp2
      rcases hp2 with h | h
      · exact ne_of_lt h hp1
      · exact ne_of_gt h hp1
    have h_disj2 : Disjoint (univ.filter fun p : n × n => p.1 < p.2)
        (univ.filter fun p : n × n => p.2 < p.1) := by
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter, mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    rw [h_split, sum_union h_disj1, sum_union h_disj2]
    have h_diag : ∑ p ∈ univ.filter (fun p : n × n => p.1 = p.2),
        A p.2 i * A p.1 i * M p.2 p.1 = 0 := by
      refine sum_eq_zero fun p hp => ?_
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [hp, hM.1 p.2, mul_zero]
    have h_swap_sum : ∑ p ∈ univ.filter (fun p : n × n => p.2 < p.1),
        A p.2 i * A p.1 i * M p.2 p.1 =
        -(∑ p ∈ univ.filter (fun p : n × n => p.1 < p.2),
          A p.2 i * A p.1 i * M p.2 p.1) := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _
        rw [hM.2 p.2 p.1]
        ring
    rw [h_diag, zero_add, h_swap_sum, add_neg_cancel]
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h_swap : (∑ x : n, (∑ x_1 : n, A x_1 i * M x_1 x) * A x j) =
        ∑ x : n, ∑ x_1 : n, A x_1 i * A x j * M x_1 x := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [h_swap, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hM.2 x y]
    ring

/-- Left index `2 * i` in `Fin (2 * m)`. -/
def pairL {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.1, by omega⟩

/-- Right index `2 * i + 1` in `Fin (2 * m)`. -/
def pairR {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.1 + 1, by omega⟩

/-- A permutation `σ : Perm (Fin (2 * m))` is a canonical perfect matching if
`σ (2i) < σ (2i + 1)` for all `i` and `σ (2i) < σ (2j)` for all `i < j`. -/
def isCanonicalMatching {m : ℕ} (σ : Perm (Fin (2 * m))) : Prop :=
  (∀ i : Fin m, σ (pairL i) < σ (pairR i)) ∧
    (∀ i j : Fin m, i < j → σ (pairL i) < σ (pairL j))

instance {m : ℕ} : DecidablePred (@isCanonicalMatching m) := fun σ =>
  inferInstanceAs (Decidable ((∀ i : Fin m, σ (pairL i) < σ (pairR i)) ∧
    (∀ i j : Fin m, i < j → σ (pairL i) < σ (pairL j))))

/-- The Pfaffian of a `2m × 2m` matrix `M` over a commutative ring `R`, defined as the
signed sum over canonical perfect matchings of `Fin (2 * m)`. -/
def pfaffian {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  ∑ σ ∈ univ.filter (@isCanonicalMatching m),
    (Perm.sign σ : R) * ∏ i : Fin m, M (σ (pairL i)) (σ (pairR i))

@[simp]
theorem pfaffian_zero {R : Type*} [CommRing R] (M : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) :
    pfaffian M = 1 := by
  unfold pfaffian
  have huniv : (univ.filter (@isCanonicalMatching 0)) = {1} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Equiv.ext fun x => Fin.elim0 (Fin.cast (by omega) x)
    · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [huniv, sum_singleton]
  simp

theorem pfaffian_fin2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    pfaffian (m := 1) M = M 0 1 := by
  unfold pfaffian
  have huniv : (univ.filter (@isCanonicalMatching 1)) = {1} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, _⟩
      have h01 : (σ 0).1 < (σ 1).1 := by simpa [pairL, pairR] using h1 0
      have h00 : σ 0 = 0 := by
        rcases h0 : σ 0 with ⟨a, ha⟩
        rcases h1' : σ 1 with ⟨b, hb⟩
        have hab : a < b := by simpa [h0, h1'] using h01
        exact Fin.ext (by change a = 0; omega)
      have h11 : σ 1 = 1 := by
        rcases h0 : σ 0 with ⟨a, ha⟩
        rcases h1' : σ 1 with ⟨b, hb⟩
        have hab : a < b := by simpa [h0, h1'] using h01
        exact Fin.ext (by change b = 1; omega)
      ext x
      fin_cases x <;> simp [h00, h11]
    · rintro rfl
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i; decide
      · omega
  rw [huniv, sum_singleton]
  simp [pairL, pairR]

/-- Specialization to `2m = 2` Gaussian curvature matrix `[[0, K], [-K, 0]]`: `pfaffian = K`. -/
theorem pfaffian_curvature_2d {R : Type*} [CommRing R] (K : R) :
    pfaffian (m := 1) !![0, K; -K, 0] = K := by
  rw [pfaffian_fin2]
  simp

section PermSum

private def pairEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

private lemma pairEquiv_zero {m : ℕ} (i : Fin m) : pairEquiv m (i, 0) = pairL i := by
  ext; simp [pairEquiv, pairL, finProdFinEquiv, Nat.mul_comm]

private lemma pairEquiv_one {m : ℕ} (i : Fin m) : pairEquiv m (i, 1) = pairR i := by
  ext; simp [pairEquiv, pairR, finProdFinEquiv]; omega

private def pairPerm {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (2 * m)) :=
  (pairEquiv m).symm.trans ((Equiv.prodCongr p (Equiv.refl (Fin 2))).trans (pairEquiv m))

private lemma pairPerm_pairL {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    pairPerm p (pairL i) = pairL (p i) := by
  rw [← pairEquiv_zero, ← pairEquiv_zero]
  simp [pairPerm]

private lemma pairPerm_pairR {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    pairPerm p (pairR i) = pairR (p i) := by
  rw [← pairEquiv_one, ← pairEquiv_one]
  simp [pairPerm]

private lemma pairPerm_mul {m : ℕ} (p q : Perm (Fin m)) :
    pairPerm (p * q) = pairPerm p * pairPerm q := by
  ext x
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
  fin_cases b
  · simp [pairEquiv_zero, pairPerm_pairL, Perm.mul_apply]
  · simp [pairEquiv_one, pairPerm_pairR, Perm.mul_apply]

private lemma sign_pairPerm {m : ℕ} (p : Perm (Fin m)) : Perm.sign (pairPerm p) = 1 := by
  induction p using Perm.swap_induction_on with
  | one =>
    have : pairPerm (1 : Perm (Fin m)) = 1 := by
      ext x
      obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
      fin_cases b <;> simp [pairEquiv_zero, pairEquiv_one, pairPerm_pairL, pairPerm_pairR]
    rw [this, map_one]
  | swap_mul f x y hxy ih =>
    rw [pairPerm_mul, map_mul, ih, mul_one]
    have h_swap : pairPerm (swap x y) = swap (pairL x) (pairL y) * swap (pairR x) (pairR y) := by
      ext z
      obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective z
      fin_cases b <;> dsimp
      · simp only [pairEquiv_zero, pairPerm_pairL]
        by_cases h1 : i = x
        · have hne1 : pairL x ≠ pairR x := by simp [pairL, pairR, Fin.ext_iff]
          have hne2 : pairL x ≠ pairR y := by simp [pairL, pairR, Fin.ext_iff]; omega
          rw [h1, swap_apply_left, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_left]
        · by_cases h2 : i = y
          · have hne1 : pairL y ≠ pairR x := by simp [pairL, pairR, Fin.ext_iff]; omega
            have hne2 : pairL y ≠ pairR y := by simp [pairL, pairR, Fin.ext_iff]
            rw [h2, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_right]
          · have hne1 : pairL i ≠ pairR x := by simp [pairL, pairR, Fin.ext_iff]; omega
            have hne2 : pairL i ≠ pairR y := by simp [pairL, pairR, Fin.ext_iff]; omega
            have hne3 : pairL i ≠ pairL x := fun h => h1 (by simp [pairL, Fin.ext_iff] at h; ext; exact h)
            have hne4 : pairL i ≠ pairL y := fun h => h2 (by simp [pairL, Fin.ext_iff] at h; ext; exact h)
            rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4]
      · simp only [pairEquiv_one, pairPerm_pairR]
        by_cases h1 : i = x
        · have hne1 : pairR y ≠ pairL x := by simp [pairL, pairR, Fin.ext_iff]; omega
          have hne2 : pairR y ≠ pairL y := by simp [pairL, pairR, Fin.ext_iff]
          rw [h1, swap_apply_left, swap_apply_left, swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases h2 : i = y
          · have hne1 : pairR x ≠ pairL x := by simp [pairL, pairR, Fin.ext_iff]
            have hne2 : pairR x ≠ pairL y := by simp [pairL, pairR, Fin.ext_iff]; omega
            rw [h2, swap_apply_right, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2]
          · have hne1 : pairR i ≠ pairR x := fun h => h1 (by simp [pairR, Fin.ext_iff] at h; ext; exact h)
            have hne2 : pairR i ≠ pairR y := fun h => h2 (by simp [pairR, Fin.ext_iff] at h; ext; exact h)
            have hne3 : pairR i ≠ pairL x := by simp [pairL, pairR, Fin.ext_iff]; omega
            have hne4 : pairR i ≠ pairL y := by simp [pairL, pairR, Fin.ext_iff]; omega
            rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4]
    rw [h_swap, map_mul, Perm.sign_swap, Perm.sign_swap]
    · simp
    · intro h; apply hxy; simp [pairR, Fin.ext_iff] at h; ext; exact h
    · intro h; apply hxy; simp [pairL, Fin.ext_iff] at h; ext; exact h

private def pairSwap {m : ℕ} (s : Fin m → Bool) : Perm (Fin (2 * m)) :=
  (pairEquiv m).symm.trans
    ((({ toFun := fun ⟨i, b⟩ => (i, if s i then b + 1 else b)
         invFun := fun ⟨i, b⟩ => (i, if s i then b + 1 else b)
         left_inv := fun ⟨i, b⟩ => by by_cases h : s i <;> simp [h]; (fin_cases b <;> rfl)
         right_inv := fun ⟨i, b⟩ => by by_cases h : s i <;> simp [h]; (fin_cases b <;> rfl) } : Perm (Fin m × Fin 2))).trans
      (pairEquiv m))

private lemma pairSwap_pairL {m : ℕ} (s : Fin m → Bool) (i : Fin m) :
    pairSwap s (pairL i) = if s i then pairR i else pairL i := by
  conv_lhs => arg 2; rw [← pairEquiv_zero]
  dsimp [pairSwap]
  rw [Equiv.symm_apply_apply]
  cases h : s i <;> simp [pairEquiv_zero, pairEquiv_one]

private lemma pairSwap_pairR {m : ℕ} (s : Fin m → Bool) (i : Fin m) :
    pairSwap s (pairR i) = if s i then pairL i else pairR i := by
  conv_lhs => arg 2; rw [← pairEquiv_one]
  dsimp [pairSwap]
  rw [Equiv.symm_apply_apply]
  cases h : s i <;> simp [pairEquiv_zero, pairEquiv_one]

private lemma pairSwap_sq {m : ℕ} (s : Fin m → Bool) :
    pairSwap s * pairSwap s = 1 := by
  ext x
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
  fin_cases b <;> dsimp <;> cases h : s i <;>
    simp [pairEquiv_zero, pairEquiv_one, pairSwap_pairL, pairSwap_pairR, h]

private lemma sign_pairSwap {m : ℕ} (s : Fin m → Bool) :
    Perm.sign (pairSwap s) = ∏ i : Fin m, if s i then (-1 : ℤˣ) else 1 := by
  have h_prod : ∀ t : Finset (Fin m),
      Perm.sign (pairSwap (fun i => if i ∈ t then s i else false)) =
        ∏ i ∈ t, if s i then (-1 : ℤˣ) else 1 := by
    intro t
    induction t using Finset.induction with
    | empty =>
      have h1 : pairSwap (fun _ : Fin m => false) = 1 := by
        ext x
        obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
        fin_cases b <;> simp [pairEquiv_zero, pairEquiv_one, pairSwap_pairL, pairSwap_pairR]
      simp [h1]
    | @insert a t ha ih =>
      rw [prod_insert ha, ← ih]
      by_cases hsa : s a
      · have h_eq : pairSwap (fun i => if i ∈ insert a t then s i else false) =
            swap (pairL a) (pairR a) * pairSwap (fun i => if i ∈ t then s i else false) := by
          ext x
          obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
          fin_cases b <;> dsimp
          · rw [pairEquiv_zero]
            simp only [pairSwap_pairL]
            by_cases hi : i = a
            · subst hi; simp [ha, hsa, swap_apply_left]
            · have hneL : pairL i ≠ pairL a := fun h => hi (by simp [pairL, Fin.ext_iff] at h; ext; exact h)
              have hneR : pairL i ≠ pairR a := by simp [pairL, pairR, Fin.ext_iff]; omega
              have hneL' : pairR i ≠ pairL a := by simp [pairL, pairR, Fin.ext_iff]; omega
              have hneR' : pairR i ≠ pairR a := fun h => hi (by simp [pairR, Fin.ext_iff] at h; ext; exact h)
              simp only [mem_insert, hi, false_or]
              by_cases hti : i ∈ t <;> cases hsi : s i <;>
                simp [hti, hneL, hneR, hneL', hneR', swap_apply_of_ne_of_ne]
          · rw [pairEquiv_one]
            simp only [pairSwap_pairR]
            by_cases hi : i = a
            · subst hi; simp [ha, hsa, swap_apply_right]
            · have hneL : pairL i ≠ pairL a := fun h => hi (by simp [pairL, Fin.ext_iff] at h; ext; exact h)
              have hneR : pairL i ≠ pairR a := by simp [pairL, pairR, Fin.ext_iff]; omega
              have hneL' : pairR i ≠ pairL a := by simp [pairL, pairR, Fin.ext_iff]; omega
              have hneR' : pairR i ≠ pairR a := fun h => hi (by simp [pairR, Fin.ext_iff] at h; ext; exact h)
              simp only [mem_insert, hi, false_or]
              by_cases hti : i ∈ t <;> cases hsi : s i <;>
                simp [hti, hneL, hneR, hneL', hneR', swap_apply_of_ne_of_ne]
        rw [h_eq, map_mul, Perm.sign_swap (by simp [pairL, pairR, Fin.ext_iff])]
        simp [hsa]
      · have h_eq : (fun i => if i ∈ insert a t then s i else false) =
            fun i => if i ∈ t then s i else false := by
          ext i
          by_cases hi : i = a
          · subst hi; simp [ha, hsa]
          · simp [hi]
        rw [h_eq]
        simp [hsa]
  simpa using h_prod univ

private def matchingToPerm {m : ℕ}
    (x : { τ : Perm (Fin (2 * m)) // isCanonicalMatching τ } × (Fin m → Bool) × Perm (Fin m)) :
    Perm (Fin (2 * m)) :=
  x.1.1 * pairPerm x.2.2 * pairSwap x.2.1

private lemma matchingToPerm_bijective {m : ℕ} :
    Function.Bijective (@matchingToPerm m) := by
  constructor
  · rintro ⟨⟨τ₁, hτ₁⟩, s₁, p₁⟩ ⟨⟨τ₂, hτ₂⟩, s₂, p₂⟩ heq
    have h_min : ∀ i : Fin m,
        min (matchingToPerm (⟨τ₁, hτ₁⟩, s₁, p₁) (pairL i))
            (matchingToPerm (⟨τ₁, hτ₁⟩, s₁, p₁) (pairR i)) = τ₁ (pairL (p₁ i)) := by
      intro i
      simp only [matchingToPerm, Perm.mul_apply, pairSwap_pairL, pairSwap_pairR]
      cases hsi : s₁ i <;> simp only [Bool.false_eq_true, ↓reduceIte, pairPerm_pairL, pairPerm_pairR]
      · exact min_eq_left (hτ₁.1 (p₁ i)).le
      · exact min_eq_right (hτ₁.1 (p₁ i)).le
    have h_min2 : ∀ i : Fin m,
        min (matchingToPerm (⟨τ₂, hτ₂⟩, s₂, p₂) (pairL i))
            (matchingToPerm (⟨τ₂, hτ₂⟩, s₂, p₂) (pairR i)) = τ₂ (pairL (p₂ i)) := by
      intro i
      simp only [matchingToPerm, Perm.mul_apply, pairSwap_pairL, pairSwap_pairR]
      cases hsi : s₂ i <;> simp only [Bool.false_eq_true, ↓reduceIte, pairPerm_pairL, pairPerm_pairR]
      · exact min_eq_left (hτ₂.1 (p₂ i)).le
      · exact min_eq_right (hτ₂.1 (p₂ i)).le
    have h_im_eq : ∀ k : Fin m, ∃ j : Fin m, τ₁ (pairL k) = τ₂ (pairL j) := by
      intro k
      have h1 := h_min (p₁⁻¹ k)
      have h2 := h_min2 (p₁⁻¹ k)
      rw [heq] at h1
      rw [h1] at h2
      erw [Equiv.apply_symm_apply] at h2
      exact ⟨p₂ (p₁⁻¹ k), h2⟩
    have h_im_eq2 : ∀ k : Fin m, ∃ j : Fin m, τ₂ (pairL k) = τ₁ (pairL j) := by
      intro k
      have h1 := h_min (p₂⁻¹ k)
      have h2 := h_min2 (p₂⁻¹ k)
      rw [heq] at h1
      rw [h1] at h2
      erw [Equiv.apply_symm_apply] at h2
      exact ⟨p₁ (p₂⁻¹ k), h2.symm⟩
    have h_L_eq : ∀ k : Fin m, τ₁ (pairL k) = τ₂ (pairL k) := by
      have h_mono1 : StrictMono (fun i : Fin m => τ₁ (pairL i)) := fun a b hab => hτ₁.2 a b hab
      have h_mono2 : StrictMono (fun i : Fin m => τ₂ (pairL i)) := fun a b hab => hτ₂.2 a b hab
      suffices h_nat : ∀ n (hn : n < m), τ₁ (pairL ⟨n, hn⟩) = τ₂ (pairL ⟨n, hn⟩) from
        fun k => h_nat k.1 k.2
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        let k : Fin m := ⟨n, hn⟩
        obtain ⟨j, hj⟩ := h_im_eq k
        obtain ⟨l, hl⟩ := h_im_eq2 k
        have hjk : k ≤ j := by
          by_contra hlt
          have hj_lt : j < k := lt_of_not_ge hlt
          have h_eq_j := ih j.1 hj_lt j.2
          have h_eq_kj : τ₁ (pairL k) = τ₁ (pairL j) := by
            calc τ₁ (pairL k) = τ₂ (pairL j) := hj
              _ = τ₁ (pairL j) := h_eq_j.symm
          exact (h_mono1.lt_iff_lt.mpr hj_lt).ne' h_eq_kj
        have hlk : k ≤ l := by
          by_contra hlt
          have hl_lt : l < k := lt_of_not_ge hlt
          have h_eq_l := ih l.1 hl_lt l.2
          have h_eq_kl : τ₂ (pairL k) = τ₂ (pairL l) := by
            calc τ₂ (pairL k) = τ₁ (pairL l) := hl
              _ = τ₂ (pairL l) := h_eq_l
          exact (h_mono2.lt_iff_lt.mpr hl_lt).ne' h_eq_kl
        have h_le1 : τ₂ (pairL k) ≤ τ₂ (pairL j) := h_mono2.monotone hjk
        have h_le2 : τ₁ (pairL k) ≤ τ₁ (pairL l) := h_mono1.monotone hlk
        rw [← hj] at h_le1
        rw [← hl] at h_le2
        exact le_antisymm h_le2 h_le1
    have hp_eq : p₁ = p₂ := by
      apply Equiv.ext
      intro i
      have h1 := h_min i
      have h2 := h_min2 i
      rw [heq] at h1
      rw [h1, ← h_L_eq (p₂ i)] at h2
      have h_mono1 : StrictMono (fun k : Fin m => τ₁ (pairL k)) := fun a b hab => hτ₁.2 a b hab
      exact h_mono1.injective h2
    subst hp_eq
    have h_max : ∀ i : Fin m,
        max (matchingToPerm (⟨τ₁, hτ₁⟩, s₁, p₁) (pairL i))
            (matchingToPerm (⟨τ₁, hτ₁⟩, s₁, p₁) (pairR i)) = τ₁ (pairR (p₁ i)) := by
      intro i
      simp only [matchingToPerm, Perm.mul_apply, pairSwap_pairL, pairSwap_pairR]
      cases hsi : s₁ i <;> simp only [Bool.false_eq_true, ↓reduceIte, pairPerm_pairL, pairPerm_pairR]
      · exact max_eq_right (hτ₁.1 (p₁ i)).le
      · exact max_eq_left (hτ₁.1 (p₁ i)).le
    have h_max2 : ∀ i : Fin m,
        max (matchingToPerm (⟨τ₂, hτ₂⟩, s₂, p₁) (pairL i))
            (matchingToPerm (⟨τ₂, hτ₂⟩, s₂, p₁) (pairR i)) = τ₂ (pairR (p₁ i)) := by
      intro i
      simp only [matchingToPerm, Perm.mul_apply, pairSwap_pairL, pairSwap_pairR]
      cases hsi : s₂ i <;> simp only [Bool.false_eq_true, ↓reduceIte, pairPerm_pairL, pairPerm_pairR]
      · exact max_eq_right (hτ₂.1 (p₁ i)).le
      · exact max_eq_left (hτ₂.1 (p₁ i)).le
    have h_R_eq : ∀ k : Fin m, τ₁ (pairR k) = τ₂ (pairR k) := by
      intro k
      have h1 := h_max (p₁⁻¹ k)
      have h2 := h_max2 (p₁⁻¹ k)
      rw [heq] at h1
      rw [h1] at h2
      simpa using h2
    have hτ_eq : τ₁ = τ₂ := by
      apply Equiv.ext
      intro z
      obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective z
      fin_cases b <;> dsimp
      · rw [pairEquiv_zero]; exact h_L_eq i
      · rw [pairEquiv_one]; exact h_R_eq i
    subst hτ_eq
    have hs_eq : s₁ = s₂ := by
      ext i
      have h_swap_eq : pairSwap s₁ = pairSwap s₂ := by
        dsimp [matchingToPerm] at heq
        exact mul_left_cancel heq
      have hL := congrFun (congrArg DFunLike.coe h_swap_eq) (pairL i)
      simp only [pairSwap_pairL] at hL
      have hne : pairR i ≠ pairL i := by simp [pairL, pairR, Fin.ext_iff]
      cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all
    subst hs_eq
    rfl
  · intro σ
    let s : Fin m → Bool := fun i => decide (σ (pairR i) < σ (pairL i))
    let σ' : Perm (Fin (2 * m)) := σ * pairSwap s
    have hσ'_lt : ∀ i : Fin m, σ' (pairL i) < σ' (pairR i) := by
      intro i
      simp only [σ', Perm.mul_apply, pairSwap_pairL, pairSwap_pairR, s]
      by_cases h : σ (pairR i) < σ (pairL i)
      · simp [h]
      · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp h) (fun he => by
          have := σ.injective he
          simp [pairL, pairR, Fin.ext_iff] at this)
    let q : Perm (Fin m) := Tuple.sort (fun i => σ' (pairL i))
    let τ : Perm (Fin (2 * m)) := σ' * pairPerm q
    have hτ_can : isCanonicalMatching τ := by
      constructor
      · intro i
        simp only [τ, Perm.mul_apply, pairPerm_pairL, pairPerm_pairR]
        exact hσ'_lt (q i)
      · intro i j hij
        simp only [τ, Perm.mul_apply, pairPerm_pairL]
        have hmono : Monotone (fun k => σ' (pairL (q k))) :=
          Tuple.monotone_sort (fun k => σ' (pairL k))
        have hle := hmono hij.le
        refine lt_of_le_of_ne hle (fun he => ?_)
        have h1 := σ'.injective he
        have h2 : q i = q j := by simp [pairL, Fin.ext_iff] at h1; ext; exact h1
        exact hij.ne (q.injective h2)
    refine ⟨(⟨τ, hτ_can⟩, s, q⁻¹), ?_⟩
    simp only [matchingToPerm, τ, σ']
    rw [mul_assoc (σ * pairSwap s), ← pairPerm_mul, mul_inv_cancel]
    have hp1 : pairPerm (1 : Perm (Fin m)) = 1 := by
      ext x
      obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
      fin_cases b <;> simp [pairEquiv_zero, pairEquiv_one, pairPerm_pairL, pairPerm_pairR]
    rw [hp1, mul_one, mul_assoc, pairSwap_sq, mul_one]

theorem pfaffian_eq_perm_sum {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : IsAlt M) :
    (2 ^ m * Nat.factorial m : R) * pfaffian M =
      ∑ σ : Perm (Fin (2 * m)),
        (Perm.sign σ : R) * ∏ i : Fin m, M (σ (pairL i)) (σ (pairR i)) := by
  let f : Perm (Fin (2 * m)) → R := fun σ =>
    (Perm.sign σ : R) * ∏ i : Fin m, M (σ (pairL i)) (σ (pairR i))
  have h_bij : ∑ σ : Perm (Fin (2 * m)), f σ =
      ∑ x : { τ : Perm (Fin (2 * m)) // isCanonicalMatching τ } × (Fin m → Bool) × Perm (Fin m),
        f (matchingToPerm x) :=
    (Fintype.sum_bijective matchingToPerm matchingToPerm_bijective _ _ fun _ => rfl).symm
  have h_term : ∀ (τ : { τ : Perm (Fin (2 * m)) // isCanonicalMatching τ })
      (s : Fin m → Bool) (p : Perm (Fin m)),
      f (matchingToPerm (τ, s, p)) = f τ.1 := by
    intro τ s p
    dsimp [f, matchingToPerm]
    rw [map_mul, map_mul, sign_pairPerm, mul_one, sign_pairSwap]
    have h_prod_s : ∏ i : Fin m,
        M ((τ.1 * pairPerm p * pairSwap s) (pairL i))
          ((τ.1 * pairPerm p * pairSwap s) (pairR i)) =
        (∏ i : Fin m, (if s i then (-1 : R) else 1)) *
          ∏ i : Fin m, M (τ.1 (pairL i)) (τ.1 (pairR i)) := by
      have h1 : ∀ i : Fin m,
          M ((τ.1 * pairPerm p * pairSwap s) (pairL i))
            ((τ.1 * pairPerm p * pairSwap s) (pairR i)) =
          (if s i then (-1 : R) else 1) *
            M (τ.1 (pairL (p i))) (τ.1 (pairR (p i))) := by
        intro i
        simp only [Perm.mul_apply, pairSwap_pairL, pairSwap_pairR]
        cases hsi : s i
        · simp [pairPerm_pairL, pairPerm_pairR]
        · simp only [↓reduceIte, pairPerm_pairL, pairPerm_pairR]
          rw [hM.2 (τ.1 (pairR (p i))) (τ.1 (pairL (p i)))]
          ring
      simp_rw [h1, prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv p _ _ fun _ => rfl
    change (↑(Perm.sign τ.1 * ∏ i : Fin m, if s i = true then (-1 : ℤˣ) else 1) : R) *
        ∏ i : Fin m, M ((τ.1 * pairPerm p * pairSwap s) (pairL i))
          ((τ.1 * pairPerm p * pairSwap s) (pairR i)) = _
    rw [h_prod_s]
    push_cast
    have h_sq_one : (∏ i : Fin m, ((if s i = true then (-1 : ℤˣ) else 1 : ℤˣ) : R)) *
        (∏ i : Fin m, (if s i = true then (-1 : R) else 1)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun i _ => ?_
      cases s i <;> simp
    calc (↑↑(Perm.sign τ.1) * ∏ i : Fin m, ((if s i = true then (-1 : ℤˣ) else 1 : ℤˣ) : R)) *
          ((∏ i : Fin m, if s i = true then (-1 : R) else 1) *
            ∏ i : Fin m, M (τ.1 (pairL i)) (τ.1 (pairR i)))
        = ↑↑(Perm.sign τ.1) *
            ((∏ i : Fin m, ((if s i = true then (-1 : ℤˣ) else 1 : ℤˣ) : R)) *
              (∏ i : Fin m, if s i = true then (-1 : R) else 1)) *
            ∏ i : Fin m, M (τ.1 (pairL i)) (τ.1 (pairR i)) := by ring
      _ = ↑↑(Perm.sign τ.1) * ∏ i : Fin m, M (τ.1 (pairL i)) (τ.1 (pairR i)) := by
          rw [h_sq_one, mul_one]
  rw [show (∑ σ : Perm (Fin (2 * m)),
      (Perm.sign σ : R) * ∏ i : Fin m, M (σ (pairL i)) (σ (pairR i))) =
      ∑ σ : Perm (Fin (2 * m)), f σ from rfl, h_bij]
  simp_rw [h_term, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_perm, nsmul_eq_mul]
  simp_rw [← mul_sum]
  have h_sub : (∑ x : { τ : Perm (Fin (2 * m)) // isCanonicalMatching τ }, f x.1) =
      pfaffian M := by
    unfold pfaffian
    rw [← Finset.sum_coe_sort (univ.filter (@isCanonicalMatching m))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun σ => by simp) _ _ fun _ => rfl
  rw [h_sub]
  push_cast
  ring

private lemma pfaffian_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffian (M.map φ) = φ (pfaffian M) := by
  unfold pfaffian
  rw [map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, map_prod]
  rfl

theorem pfaffian_transpose_mul_mul_field {m : ℕ} {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : IsAlt M)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    pfaffian (Aᵀ * M * A) = A.det * pfaffian M := by
  have h_coeff_ne : ((2 ^ m * Nat.factorial m : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero m two_ne_zero) (Nat.factorial_ne_zero m))
  apply mul_left_cancel₀ h_coeff_ne
  rw [show ((2 ^ m * Nat.factorial m : ℕ) : K) = (2 ^ m * Nat.factorial m : K) by push_cast; rfl]
  rw [pfaffian_eq_perm_sum (isAlt_transpose_mul_mul hM A)]
  have h_mul_assoc : (2 ^ m * Nat.factorial m : K) * (A.det * pfaffian M) =
      A.det * ((2 ^ m * Nat.factorial m : K) * pfaffian M) := by ring
  rw [h_mul_assoc, pfaffian_eq_perm_sum hM]
  -- Expand each entry of `Aᵀ * M * A`
  have h_entry : ∀ a b : Fin (2 * m), (Aᵀ * M * A) a b =
      ∑ p : Fin (2 * m) × Fin (2 * m), M p.1 p.2 * (A p.1 a * A p.2 b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    have h_swap : ∑ x, (∑ x_1, A x_1 a * M x_1 x) * A x b =
        ∑ x, ∑ y, M x y * (A x a * A y b) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp_rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      ring
    exact h_swap
  -- Equivalence between `(Fin m → Fin (2 * m) × Fin (2 * m))` and `(Fin (2 * m) → Fin (2 * m))`
  let pairFunEquiv : (Fin m → Fin (2 * m) × Fin (2 * m)) ≃ (Fin (2 * m) → Fin (2 * m)) :=
    { toFun := fun g x =>
        let p := (pairEquiv m).symm x
        if p.2 = 0 then (g p.1).1 else (g p.1).2
      invFun := fun f i => (f (pairL i), f (pairR i))
      left_inv := fun g => by
        ext i
        · simp [← pairEquiv_zero]
        · simp [← pairEquiv_one]
      right_inv := fun f => by
        ext x
        obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
        fin_cases b <;> dsimp
        · rw [Equiv.symm_apply_apply]; simp [pairEquiv_zero]
        · rw [Equiv.symm_apply_apply]; simp [pairEquiv_one] }
  have h_prod_exp : ∀ σ : Perm (Fin (2 * m)),
      ∏ i : Fin m, (Aᵀ * M * A) (σ (pairL i)) (σ (pairR i)) =
        ∑ f : Fin (2 * m) → Fin (2 * m),
          (∏ i : Fin m, M (f (pairL i)) (f (pairR i))) *
            ∏ k : Fin (2 * m), A (f k) (σ k) := by
    intro σ
    simp_rw [h_entry]
    rw [Fintype.prod_sum]
    rw [← Fintype.sum_equiv pairFunEquiv
      (fun g => ∏ i : Fin m, M (g i).1 (g i).2 * (A (g i).1 (σ (pairL i)) * A (g i).2 (σ (pairR i))))
      (fun f => (∏ i : Fin m, M (f (pairL i)) (f (pairR i))) * ∏ k : Fin (2 * m), A (f k) (σ k))
      fun g => ?_]
    rw [prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      dsimp [pairFunEquiv]
      rw [← pairEquiv_zero, Equiv.symm_apply_apply, ← pairEquiv_one, Equiv.symm_apply_apply]
      rfl
    · have h_split_prod : (∏ k : Fin (2 * m), A (pairFunEquiv g k) (σ k)) =
          ∏ i : Fin m, (A (g i).1 (σ (pairL i)) * A (g i).2 (σ (pairR i))) := by
        rw [← Fintype.prod_equiv (pairEquiv m)
          (fun p => A (pairFunEquiv g (pairEquiv m p)) (σ (pairEquiv m p)))
          (fun k => A (pairFunEquiv g k) (σ k))
          fun _ => rfl]
        rw [Fintype.prod_prod_type]
        refine prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_two]
        dsimp [pairFunEquiv]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp [pairEquiv_zero, pairEquiv_one]
      exact h_split_prod.symm
  simp_rw [h_prod_exp, mul_sum]
  rw [sum_comm]
  have h_det_f : ∀ f : Fin (2 * m) → Fin (2 * m),
      (∑ σ : Perm (Fin (2 * m)), (Perm.sign σ : K) *
        ((∏ i : Fin m, M (f (pairL i)) (f (pairR i))) * ∏ k : Fin (2 * m), A (f k) (σ k))) =
      (∏ i : Fin m, M (f (pairL i)) (f (pairR i))) * (Matrix.of fun k l => A (f k) l).det := by
    intro f
    rw [← det_transpose, det_apply, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
    ring
  simp_rw [h_det_f]
  have h_inj_split : (∑ f : Fin (2 * m) → Fin (2 * m),
      (∏ i : Fin m, M (f (pairL i)) (f (pairR i))) * (Matrix.of fun k l => A (f k) l).det) =
      ∑ τ : Perm (Fin (2 * m)),
        (∏ i : Fin m, M (τ (pairL i)) (τ (pairR i))) * ((Perm.sign τ : K) * A.det) := by
    have h_zero_noninj : ∀ f : Fin (2 * m) → Fin (2 * m), ¬ Function.Injective f →
        (Matrix.of fun k l => A (f k) l).det = 0 := by
      intro f hf
      rw [Function.not_injective_iff] at hf
      obtain ⟨k₁, k₂, hfk, hne⟩ := hf
      exact Matrix.det_zero_of_row_eq hne (by ext l; simp [hfk])
    have h_perm_det : ∀ τ : Perm (Fin (2 * m)),
        (Matrix.of fun k l => A (τ k) l).det = (Perm.sign τ : K) * A.det := by
      intro τ
      change (A.submatrix τ id).det = _
      rw [det_permute]
    have h_sub : (∑ f : Fin (2 * m) → Fin (2 * m),
        (∏ i : Fin m, M (f (pairL i)) (f (pairR i))) * (Matrix.of fun k l => A (f k) l).det) =
        ∑ f ∈ univ.filter (Function.Injective : (Fin (2 * m) → Fin (2 * m)) → Prop),
          (∏ i : Fin m, M (f (pairL i)) (f (pairR i))) * (Matrix.of fun k l => A (f k) l).det := by
      classical
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro f _ hf
      simp only [mem_filter, mem_univ, true_and] at hf
      rw [h_zero_noninj f hf, mul_zero]
    rw [h_sub]
    symm
    refine sum_bij (fun (τ : Perm (Fin (2 * m))) _ => (⇑τ : Fin (2 * m) → Fin (2 * m)))
      ?_ ?_ ?_ ?_
    · intro τ _
      classical
      simp [τ.injective]
    · intro τ₁ _ τ₂ _ h; exact Equiv.coe_inj.mp h
    · intro f hf
      classical
      simp only [mem_filter, mem_univ, true_and] at hf
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), mem_univ _, rfl⟩
    · intro τ _
      rw [h_perm_det τ]
  rw [h_inj_split]
  refine sum_congr rfl fun τ _ => ?_
  ring

/-- **Congruence formula for the Pfaffian** over any commutative ring `R`:
`pfaffian (Aᵀ * M * A) = A.det * pfaffian M` for any alternating matrix `M`. -/
theorem pfaffian_transpose_mul_mul {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : IsAlt M)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffian (Aᵀ * M * A) = A.det * pfaffian M := by
  let Idx := (Fin (2 * m) × Fin (2 * m)) ⊕ { p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2 }
  let P := MvPolynomial Idx ℤ
  let K := FractionRing P
  let A_poly : Matrix (Fin (2 * m)) (Fin (2 * m)) P := fun i j =>
    MvPolynomial.X (Sum.inl (i, j))
  let M_poly : Matrix (Fin (2 * m)) (Fin (2 * m)) P := fun i j =>
    if h : i < j then MvPolynomial.X (Sum.inr ⟨(i, j), h⟩)
    else if h' : j < i then -MvPolynomial.X (Sum.inr ⟨(j, i), h'⟩)
    else 0
  have hM_poly_alt : IsAlt M_poly := by
    constructor
    · intro i; simp [M_poly]
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hji : ¬ j < i := lt_asymm hij
        simp [M_poly, hij, hji]
      · simp [M_poly]
      · have hij' : ¬ i < j := lt_asymm hij
        simp [M_poly, hij, hij']
  have hM_poly_K_alt : IsAlt (M_poly.map (algebraMap P K)) := by
    constructor
    · intro i; simp [hM_poly_alt.1 i]
    · intro i j; simp [hM_poly_alt.2 i j]
  have h_inj_K : Function.Injective ((algebraMap P K).comp (MvPolynomial.C : ℤ →+* P)) :=
    (IsFractionRing.injective P K).comp (MvPolynomial.C_injective Idx ℤ)
  have hCharZero : CharZero K := (RingHom.charZero_iff h_inj_K).mp inferInstance
  have h_K := pfaffian_transpose_mul_mul_field hM_poly_K_alt (A_poly.map (algebraMap P K))
  have h_P : pfaffian (A_polyᵀ * M_poly * A_poly) = A_poly.det * pfaffian M_poly := by
    apply IsFractionRing.injective P K
    have h_lhs : algebraMap P K (pfaffian (A_polyᵀ * M_poly * A_poly)) =
        pfaffian ((A_poly.map (algebraMap P K))ᵀ * M_poly.map (algebraMap P K) *
          A_poly.map (algebraMap P K)) := by
      rw [← pfaffian_map (algebraMap P K)]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h_det_K : (A_poly.map (algebraMap P K)).det = algebraMap P K A_poly.det :=
      (RingHom.map_det (algebraMap P K) A_poly).symm
    have h_rhs : algebraMap P K (A_poly.det * pfaffian M_poly) =
        (A_poly.map (algebraMap P K)).det * pfaffian (M_poly.map (algebraMap P K)) := by
      rw [map_mul, h_det_K, ← pfaffian_map]
    rw [h_lhs, h_rhs]
    exact h_K
  let val : Idx → R := Sum.elim (fun p => A p.1 p.2) (fun p => M p.1.1 p.1.2)
  let ev : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) val
  have h_ev_A : A_poly.map ev = A := by
    ext i j
    rw [Matrix.map_apply]
    dsimp only [A_poly, ev]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have h_ev_M : M_poly.map ev = M := by
    ext i j
    rw [Matrix.map_apply]
    dsimp only [M_poly]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, ↓reduceDIte]
      dsimp only [ev]
      rw [MvPolynomial.eval₂Hom_X']
      rfl
    · simp [hM.1 i]
    · have hij' : ¬ i < j := lt_asymm hij
      simp only [hij', hij, ↓reduceDIte, map_neg]
      dsimp only [ev]
      rw [MvPolynomial.eval₂Hom_X']
      exact (hM.2 i j).symm
  have h_ev := congrArg ev h_P
  have h_det_ev : (A_poly.map ev).det = ev A_poly.det := (RingHom.map_det ev A_poly).symm
  rw [← pfaffian_map ev, map_mul, ← h_det_ev, ← pfaffian_map ev] at h_ev
  have h_lhs_ev : (A_polyᵀ * M_poly * A_poly).map ev = Aᵀ * M * A := by
    rw [← h_ev_A, ← h_ev_M]
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [h_lhs_ev, h_ev_A, h_ev_M] at h_ev
  exact h_ev

/-- **SO(2m)-invariance of the Euler form `Pf(Ω / 2π)`**:
if `A ∈ SO(2m)` (`A.det = 1`) and `M` is alternating, then `pfaffian (Aᵀ * M * A) = pfaffian M`. -/
theorem eulerForm_so_invariant {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : IsAlt M)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hdet : A.det = 1) :
    pfaffian (Aᵀ * M * A) = pfaffian M := by
  rw [pfaffian_transpose_mul_mul hM A, hdet, one_mul]

end PermSum

section BlockDiag

private def blockEquiv (m₁ m₂ : ℕ) : Fin (2 * (m₁ + m₂)) ≃ Fin (2 * m₁) ⊕ Fin (2 * m₂) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

private lemma blockEquiv_symm_inl {m₁ m₂ : ℕ} (i : Fin (2 * m₁)) :
    ((blockEquiv m₁ m₂).symm (Sum.inl i)).val = i.val := by
  simp [blockEquiv]

private lemma blockEquiv_symm_inr {m₁ m₂ : ℕ} (j : Fin (2 * m₂)) :
    ((blockEquiv m₁ m₂).symm (Sum.inr j)).val = 2 * m₁ + j.val := by
  simp [blockEquiv]

/-- Block-diagonal concatenation of a `2m₁ × 2m₁` matrix and a `2m₂ × 2m₂` matrix into a
`2(m₁ + m₂) × 2(m₁ + m₂)` matrix. -/
def blockDiag {m₁ m₂ : ℕ} {R : Type*} [CommRing R]
    (M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R)
    (M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    Matrix (Fin (2 * (m₁ + m₂))) (Fin (2 * (m₁ + m₂))) R :=
  (Matrix.fromBlocks M₁ 0 0 M₂).submatrix (blockEquiv m₁ m₂) (blockEquiv m₁ m₂)

lemma isAlt_blockDiag {m₁ m₂ : ℕ} {R : Type*} [CommRing R]
    {M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R} (hM₁ : IsAlt M₁)
    {M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R} (hM₂ : IsAlt M₂) :
    IsAlt (blockDiag M₁ M₂) := by
  constructor
  · intro i
    simp only [blockDiag, Matrix.submatrix_apply]
    rcases blockEquiv m₁ m₂ i with a | b
    · exact hM₁.1 a
    · exact hM₂.1 b
  · intro i j
    simp only [blockDiag, Matrix.submatrix_apply]
    rcases blockEquiv m₁ m₂ i with a | b <;> rcases blockEquiv m₁ m₂ j with a' | b'
    · exact hM₁.2 a a'
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · exact hM₂.2 b b'

lemma det_blockDiag {m₁ m₂ : ℕ} {R : Type*} [CommRing R]
    (M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R)
    (M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    (blockDiag M₁ M₂).det = M₁.det * M₂.det := by
  unfold blockDiag
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]

private def blockPerm {m₁ m₂ : ℕ} (σ₁ : Perm (Fin (2 * m₁))) (σ₂ : Perm (Fin (2 * m₂))) :
    Perm (Fin (2 * (m₁ + m₂))) :=
  (blockEquiv m₁ m₂).symm.permCongr (Equiv.sumCongr σ₁ σ₂)

private lemma blockPerm_sign {m₁ m₂ : ℕ} (σ₁ : Perm (Fin (2 * m₁))) (σ₂ : Perm (Fin (2 * m₂))) :
    Perm.sign (blockPerm σ₁ σ₂) = Perm.sign σ₁ * Perm.sign σ₂ := by
  simp [blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr]

private lemma blockPerm_apply_inl {m₁ m₂ : ℕ} (σ₁ : Perm (Fin (2 * m₁))) (σ₂ : Perm (Fin (2 * m₂)))
    (i : Fin (2 * m₁)) :
    blockPerm σ₁ σ₂ ((blockEquiv m₁ m₂).symm (Sum.inl i)) =
      (blockEquiv m₁ m₂).symm (Sum.inl (σ₁ i)) := by
  simp [blockPerm]

private lemma blockPerm_apply_inr {m₁ m₂ : ℕ} (σ₁ : Perm (Fin (2 * m₁))) (σ₂ : Perm (Fin (2 * m₂)))
    (j : Fin (2 * m₂)) :
    blockPerm σ₁ σ₂ ((blockEquiv m₁ m₂).symm (Sum.inr j)) =
      (blockEquiv m₁ m₂).symm (Sum.inr (σ₂ j)) := by
  simp [blockPerm]

private lemma blockPerm_isCanonicalMatching {m₁ m₂ : ℕ}
    {σ₁ : Perm (Fin (2 * m₁))} {σ₂ : Perm (Fin (2 * m₂))}
    (h₁ : isCanonicalMatching σ₁) (h₂ : isCanonicalMatching σ₂) :
    isCanonicalMatching (blockPerm σ₁ σ₂) := by
  have hL1 : ∀ (i : Fin m₁),
      blockEquiv m₁ m₂ (pairL (⟨i.val, by omega⟩ : Fin (m₁ + m₂))) = Sum.inl (pairL i) := by
    intro i
    apply (blockEquiv m₁ m₂).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    rw [blockEquiv_symm_inl]
    simp [pairL]
  have hR1 : ∀ (i : Fin m₁),
      blockEquiv m₁ m₂ (pairR (⟨i.val, by omega⟩ : Fin (m₁ + m₂))) = Sum.inl (pairR i) := by
    intro i
    apply (blockEquiv m₁ m₂).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    rw [blockEquiv_symm_inl]
    simp [pairR]
  have hL2 : ∀ (j : Fin m₂),
      blockEquiv m₁ m₂ (pairL (⟨m₁ + j.val, by omega⟩ : Fin (m₁ + m₂))) = Sum.inr (pairL j) := by
    intro j
    apply (blockEquiv m₁ m₂).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    rw [blockEquiv_symm_inr]
    simp [pairL]
    omega
  have hR2 : ∀ (j : Fin m₂),
      blockEquiv m₁ m₂ (pairR (⟨m₁ + j.val, by omega⟩ : Fin (m₁ + m₂))) = Sum.inr (pairR j) := by
    intro j
    apply (blockEquiv m₁ m₂).symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    rw [blockEquiv_symm_inr]
    simp [pairR]
    omega
  constructor
  · intro i
    by_cases hi : i.val < m₁
    · let i' : Fin m₁ := ⟨i.val, hi⟩
      have hi_eq : i = ⟨i'.val, by omega⟩ := rfl
      rw [hi_eq, Fin.lt_def]
      have hpL : pairL (⟨i'.val, by omega⟩ : Fin (m₁ + m₂)) = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i')) :=
        (Equiv.eq_symm_apply _).mpr (hL1 i')
      have hpR : pairR (⟨i'.val, by omega⟩ : Fin (m₁ + m₂)) = (blockEquiv m₁ m₂).symm (Sum.inl (pairR i')) :=
        (Equiv.eq_symm_apply _).mpr (hR1 i')
      rw [hpL, hpR, blockPerm_apply_inl, blockPerm_apply_inl,
        blockEquiv_symm_inl, blockEquiv_symm_inl]
      exact h₁.1 i'
    · let j' : Fin m₂ := ⟨i.val - m₁, by omega⟩
      have hi_eq : i = ⟨m₁ + j'.val, by omega⟩ := by ext; simp [j']; omega
      rw [hi_eq, Fin.lt_def]
      have hpL : pairL (⟨m₁ + j'.val, by omega⟩ : Fin (m₁ + m₂)) = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j')) :=
        (Equiv.eq_symm_apply _).mpr (hL2 j')
      have hpR : pairR (⟨m₁ + j'.val, by omega⟩ : Fin (m₁ + m₂)) = (blockEquiv m₁ m₂).symm (Sum.inr (pairR j')) :=
        (Equiv.eq_symm_apply _).mpr (hR2 j')
      rw [hpL, hpR, blockPerm_apply_inr, blockPerm_apply_inr,
        blockEquiv_symm_inr, blockEquiv_symm_inr]
      have := Fin.lt_def.mp (h₂.1 j')
      omega
  · intro i j hij
    rw [Fin.lt_def]
    by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁
    · let i' : Fin m₁ := ⟨i.val, hi⟩
      let j' : Fin m₁ := ⟨j.val, hj⟩
      have hpLi : pairL i = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i')) :=
        (Equiv.eq_symm_apply _).mpr (hL1 i')
      have hpLj : pairL j = (blockEquiv m₁ m₂).symm (Sum.inl (pairL j')) :=
        (Equiv.eq_symm_apply _).mpr (hL1 j')
      rw [hpLi, hpLj, blockPerm_apply_inl, blockPerm_apply_inl,
        blockEquiv_symm_inl, blockEquiv_symm_inl]
      exact h₁.2 _ _ hij
    · let i' : Fin m₁ := ⟨i.val, hi⟩
      let j' : Fin m₂ := ⟨j.val - m₁, by omega⟩
      have hpLi : pairL i = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i')) :=
        (Equiv.eq_symm_apply _).mpr (hL1 i')
      have hj_eq : j = ⟨m₁ + j'.val, by omega⟩ := by ext; simp [j']; omega
      have hpLj : pairL j = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j')) := by
        rw [hj_eq]; exact (Equiv.eq_symm_apply _).mpr (hL2 j')
      rw [hpLi, hpLj, blockPerm_apply_inl, blockPerm_apply_inr,
        blockEquiv_symm_inl, blockEquiv_symm_inr]
      omega
    · exfalso; have := Fin.lt_def.mp hij; omega
    · let i' : Fin m₂ := ⟨i.val - m₁, by omega⟩
      let j' : Fin m₂ := ⟨j.val - m₁, by omega⟩
      have hi_eq : i = ⟨m₁ + i'.val, by omega⟩ := by ext; simp [i']; omega
      have hj_eq : j = ⟨m₁ + j'.val, by omega⟩ := by ext; simp [j']; omega
      have hpLi : pairL i = (blockEquiv m₁ m₂).symm (Sum.inr (pairL i')) := by
        rw [hi_eq]; exact (Equiv.eq_symm_apply _).mpr (hL2 i')
      have hpLj : pairL j = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j')) := by
        rw [hj_eq]; exact (Equiv.eq_symm_apply _).mpr (hL2 j')
      rw [hpLi, hpLj, blockPerm_apply_inr, blockPerm_apply_inr,
        blockEquiv_symm_inr, blockEquiv_symm_inr]
      have hij' : i' < j' := by rw [Fin.lt_def]; simp [i', j']; have := Fin.lt_def.mp hij; omega
      have := Fin.lt_def.mp (h₂.2 _ _ hij')
      omega

/-- **Block-diagonal multiplicativity of the Pfaffian**:
`pfaffian (blockDiag M₁ M₂) = pfaffian M₁ * pfaffian M₂`. -/
theorem pfaffian_blockDiag {m₁ m₂ : ℕ} {R : Type*} [CommRing R]
    (M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R)
    (M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    pfaffian (blockDiag M₁ M₂) = pfaffian M₁ * pfaffian M₂ := by
  classical
  let isBlock : Perm (Fin (2 * (m₁ + m₂))) → Prop := fun σ =>
    (∀ i : Fin (m₁ + m₂), i.val < m₁ → (σ (pairL i)).val < 2 * m₁ ∧ (σ (pairR i)).val < 2 * m₁) ∧
    (∀ i : Fin (m₁ + m₂), m₁ ≤ i.val → 2 * m₁ ≤ (σ (pairL i)).val ∧ 2 * m₁ ≤ (σ (pairR i)).val)
  have h_zero_nonblock : ∀ σ : Perm (Fin (2 * (m₁ + m₂))), isCanonicalMatching σ → ¬ isBlock σ →
      (∏ i : Fin (m₁ + m₂), blockDiag M₁ M₂ (σ (pairL i)) (σ (pairR i))) = 0 := by
    intro σ hσ hnb
    by_cases h_same : ∀ i : Fin (m₁ + m₂),
        ((σ (pairL i)).val < 2 * m₁ ∧ (σ (pairR i)).val < 2 * m₁) ∨
        (2 * m₁ ≤ (σ (pairL i)).val ∧ 2 * m₁ ≤ (σ (pairR i)).val)
    swap
    · push Not at h_same
      obtain ⟨i, hi_bad⟩ := h_same
      refine Finset.prod_eq_zero (mem_univ i) ?_
      simp only [blockDiag, Matrix.submatrix_apply]
      rcases h1 : blockEquiv m₁ m₂ (σ (pairL i)) with a | b <;>
        rcases h2 : blockEquiv m₁ m₂ (σ (pairR i)) with a' | b'
      · exfalso
        have e1 : σ (pairL i) = (blockEquiv m₁ m₂).symm (Sum.inl a) := (Equiv.eq_symm_apply _).mpr h1
        have e2 : σ (pairR i) = (blockEquiv m₁ m₂).symm (Sum.inl a') := (Equiv.eq_symm_apply _).mpr h2
        rw [e1, e2, blockEquiv_symm_inl, blockEquiv_symm_inl] at hi_bad
        have := hi_bad.1 a.isLt
        have := a'.isLt
        omega
      · simp [Matrix.fromBlocks_apply₁₂]
      · simp [Matrix.fromBlocks_apply₂₁]
      · exfalso
        have e1 : σ (pairL i) = (blockEquiv m₁ m₂).symm (Sum.inr b) := (Equiv.eq_symm_apply _).mpr h1
        have e2 : σ (pairR i) = (blockEquiv m₁ m₂).symm (Sum.inr b') := (Equiv.eq_symm_apply _).mpr h2
        rw [e1, e2, blockEquiv_symm_inr, blockEquiv_symm_inr] at hi_bad
        have := hi_bad.2 (by omega)
        omega
    exfalso
    let S : Finset (Fin (m₁ + m₂)) := univ.filter (fun i => (σ (pairL i)).val < 2 * m₁)
    have hS_card : S.card = m₁ := by
      let T : Finset (Fin (2 * (m₁ + m₂))) := univ.filter (fun x => x.val < 2 * m₁)
      have hT_card : T.card = 2 * m₁ := by
        have h_bij : T = (univ : Finset (Fin (2 * m₁))).map
            ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext x
          simp only [T, mem_filter, mem_univ, true_and, mem_map]
          constructor
          · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
          · rintro ⟨a, rfl⟩; exact a.isLt
        rw [h_bij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have h_pre : (S ×ˢ (univ : Finset (Fin 2))).card = T.card := by
        refine Finset.card_bij
          (fun p _ => σ (pairEquiv (m₁ + m₂) p))
          ?_ ?_ ?_
        · rintro ⟨i, k⟩ hp
          simp only [mem_product, mem_filter, mem_univ, true_and, and_true, S] at hp
          simp only [T, mem_filter, mem_univ, true_and]
          fin_cases k
          · simpa [pairEquiv_zero] using hp
          · rcases h_same i with ⟨_, hR⟩ | ⟨hL, _⟩
            · simpa [pairEquiv_one] using hR
            · omega
        · rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
          exact (pairEquiv (m₁ + m₂)).injective (σ.injective h)
        · intro x hx
          simp only [T, mem_filter, mem_univ, true_and] at hx
          let p := (pairEquiv (m₁ + m₂)).symm (σ.symm x)
          refine ⟨p, ?_, ?_⟩
          · simp only [mem_product, mem_filter, mem_univ, true_and, and_true, S]
            have hx_eq : σ (pairEquiv (m₁ + m₂) p) = x := by simp [p]
            rcases h_same p.1 with ⟨hL, _⟩ | ⟨hL, hR⟩
            · exact hL
            · exfalso
              by_cases hp2 : p.2 = 0
              · rw [← Prod.eta p, hp2, pairEquiv_zero] at hx_eq; rw [hx_eq] at hL; omega
              · have hp2' : p.2 = 1 := Fin.ext (by omega)
                rw [← Prod.eta p, hp2', pairEquiv_one] at hx_eq; rw [hx_eq] at hR; omega
          · simp [p]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h_pre
      omega
    have hS_sub : S ⊆ univ.filter (fun i : Fin (m₁ + m₂) => i.val < m₁) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hge
      have h_le : ∀ j : Fin (m₁ + m₂), j ≤ i → j ∈ S := by
        intro j hji
        simp only [mem_filter, mem_univ, true_and, S]
        rcases eq_or_lt_of_le hji with rfl | hlt
        · simpa [S] using hi
        · exact lt_trans (Fin.lt_def.mp (hσ.2 _ _ hlt)) (by simpa [S] using hi)
      have h_card_le : (univ.filter (fun j : Fin (m₁ + m₂) => j ≤ i)).card ≤ S.card :=
        Finset.card_le_card (fun j hj => h_le j (by simpa using hj))
      have h_filt_card : (univ.filter (fun j : Fin (m₁ + m₂) => j ≤ i)).card = i.val + 1 := by
        have : univ.filter (fun j : Fin (m₁ + m₂) => j ≤ i) = Finset.Iic i := by
          ext j; simp
        rw [this, Fin.card_Iic]
      omega
    have hS_eq : S = univ.filter (fun i : Fin (m₁ + m₂) => i.val < m₁) := by
      apply Finset.eq_of_subset_of_card_le hS_sub
      rw [hS_card]
      have h_bij : univ.filter (fun i : Fin (m₁ + m₂) => i.val < m₁) =
          (univ : Finset (Fin m₁)).map
            ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
        · rintro ⟨a, rfl⟩; exact a.isLt
      rw [h_bij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    apply hnb
    constructor
    · intro i hi
      have hiS : i ∈ S := by rw [hS_eq]; simpa using hi
      simp only [mem_filter, mem_univ, true_and, S] at hiS
      rcases h_same i with ⟨hL, hR⟩ | ⟨hL, _⟩
      · exact ⟨hL, hR⟩
      · omega
    · intro i hi
      have hiS : i ∉ S := by
        rw [hS_eq]
        simp only [mem_filter, mem_univ, true_and, not_lt]
        exact hi
      simp only [mem_filter, mem_univ, true_and, S] at hiS
      rcases h_same i with ⟨hL, _⟩ | ⟨hL, hR⟩
      · exact absurd hL hiS
      · exact ⟨hL, hR⟩
  have h_sub_sum : pfaffian (blockDiag M₁ M₂) =
      ∑ σ ∈ (univ.filter isCanonicalMatching).filter isBlock,
        (Perm.sign σ : R) * ∏ i : Fin (m₁ + m₂), blockDiag M₁ M₂ (σ (pairL i)) (σ (pairR i)) := by
    unfold pfaffian
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr (by ext; simp) fun σ hσ => ?_
    simp only [mem_filter, mem_univ, true_and] at hσ
    split_ifs with hb
    · rfl
    · rw [h_zero_nonblock σ hσ hb, mul_zero]
  rw [h_sub_sum, pfaffian, pfaffian, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : Perm (Fin (2 * m₁)) × Perm (Fin (2 * m₂))) _ => blockPerm p.1 p.2)
    ?_ ?_ ?_ ?_
  · rintro ⟨σ₁, σ₂⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨blockPerm_isCanonicalMatching hp.1 hp.2, ?_⟩
    constructor
    · intro i hi
      let i' : Fin m₁ := ⟨i.val, hi⟩
      have hL : pairL i = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i')) :=
        Fin.ext (by rw [blockEquiv_symm_inl]; simp [pairL, i'])
      have hR : pairR i = (blockEquiv m₁ m₂).symm (Sum.inl (pairR i')) :=
        Fin.ext (by rw [blockEquiv_symm_inl]; simp [pairR, i'])
      rw [hL, hR, blockPerm_apply_inl, blockPerm_apply_inl, blockEquiv_symm_inl, blockEquiv_symm_inl]
      exact ⟨(σ₁ (pairL i')).isLt, (σ₁ (pairR i')).isLt⟩
    · intro i hi
      let j' : Fin m₂ := ⟨i.val - m₁, by omega⟩
      have hL : pairL i = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j')) :=
        Fin.ext (by rw [blockEquiv_symm_inr]; simp [pairL, j']; omega)
      have hR : pairR i = (blockEquiv m₁ m₂).symm (Sum.inr (pairR j')) :=
        Fin.ext (by rw [blockEquiv_symm_inr]; simp [pairR, j']; omega)
      rw [hL, hR, blockPerm_apply_inr, blockPerm_apply_inr, blockEquiv_symm_inr, blockEquiv_symm_inr]
      omega
  · rintro ⟨σ₁, σ₂⟩ _ ⟨τ₁, τ₂⟩ _ h
    have h1 : σ₁ = τ₁ := by
      refine Equiv.ext fun x => ?_
      have hx := congrArg (fun f => blockEquiv m₁ m₂ (f ((blockEquiv m₁ m₂).symm (Sum.inl x)))) h
      simpa [blockPerm] using hx
    have h2 : σ₂ = τ₂ := by
      refine Equiv.ext fun y => ?_
      have hy := congrArg (fun f => blockEquiv m₁ m₂ (f ((blockEquiv m₁ m₂).symm (Sum.inr y)))) h
      simpa [blockPerm] using hy
    exact Prod.ext h1 h2
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    rcases hσ with ⟨hcan, hblk⟩
    have h_inl_lt : ∀ x : Fin (2 * m₁), (σ ((blockEquiv m₁ m₂).symm (Sum.inl x))).val < 2 * m₁ := by
      intro x
      let i : Fin (m₁ + m₂) := ⟨x.val / 2, by omega⟩
      have hi : i.val < m₁ := by simp [i]; omega
      have hx_eq : (blockEquiv m₁ m₂).symm (Sum.inl x) = pairL i ∨
          (blockEquiv m₁ m₂).symm (Sum.inl x) = pairR i := by
        by_cases heven : x.val % 2 = 0
        · left; ext; rw [blockEquiv_symm_inl]; simp [pairL, i]; omega
        · right; ext; rw [blockEquiv_symm_inl]; simp [pairR, i]; omega
      rcases hx_eq with h | h <;> rw [h]
      · exact (hblk.1 i hi).1
      · exact (hblk.1 i hi).2
    have h_inr_ge : ∀ y : Fin (2 * m₂), 2 * m₁ ≤ (σ ((blockEquiv m₁ m₂).symm (Sum.inr y))).val := by
      intro y
      let i : Fin (m₁ + m₂) := ⟨m₁ + y.val / 2, by omega⟩
      have hi : m₁ ≤ i.val := by simp [i]
      have hy_eq : (blockEquiv m₁ m₂).symm (Sum.inr y) = pairL i ∨
          (blockEquiv m₁ m₂).symm (Sum.inr y) = pairR i := by
        by_cases heven : y.val % 2 = 0
        · left; ext; rw [blockEquiv_symm_inr]; simp [pairL, i]; omega
        · right; ext; rw [blockEquiv_symm_inr]; simp [pairR, i]; omega
      rcases hy_eq with h | h <;> rw [h]
      · exact (hblk.2 i hi).1
      · exact (hblk.2 i hi).2
    let f₁ : Fin (2 * m₁) → Fin (2 * m₁) := fun x =>
      ⟨(σ ((blockEquiv m₁ m₂).symm (Sum.inl x))).val, h_inl_lt x⟩
    have hf₁_inj : Function.Injective f₁ := by
      intro x₁ x₂ hx
      have hval : σ ((blockEquiv m₁ m₂).symm (Sum.inl x₁)) =
          σ ((blockEquiv m₁ m₂).symm (Sum.inl x₂)) :=
        Fin.ext (by simpa [f₁] using congrArg Fin.val hx)
      exact Sum.inl.inj ((blockEquiv m₁ m₂).symm.injective (σ.injective hval))
    let σ₁ : Perm (Fin (2 * m₁)) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
    let f₂ : Fin (2 * m₂) → Fin (2 * m₂) := fun y =>
      ⟨(σ ((blockEquiv m₁ m₂).symm (Sum.inr y))).val - 2 * m₁,
        by have := h_inr_ge y; have := (σ ((blockEquiv m₁ m₂).symm (Sum.inr y))).isLt; omega⟩
    have hf₂_inj : Function.Injective f₂ := by
      intro y₁ y₂ hy
      have hval : σ ((blockEquiv m₁ m₂).symm (Sum.inr y₁)) =
          σ ((blockEquiv m₁ m₂).symm (Sum.inr y₂)) := by
        ext
        have h1 := h_inr_ge y₁
        have h2 := h_inr_ge y₂
        have hv := congrArg Fin.val hy
        simp only [f₂] at hv
        omega
      exact Sum.inr.inj ((blockEquiv m₁ m₂).symm.injective (σ.injective hval))
    let σ₂ : Perm (Fin (2 * m₂)) := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
    have h_eq : blockPerm σ₁ σ₂ = σ := by
      refine Equiv.ext fun z => ?_
      obtain ⟨w, rfl⟩ := (blockEquiv m₁ m₂).symm.surjective z
      rcases w with x | y
      · rw [blockPerm_apply_inl]
        exact Fin.ext (by rw [blockEquiv_symm_inl]; rfl)
      · rw [blockPerm_apply_inr]
        refine Fin.ext ?_
        rw [blockEquiv_symm_inr]
        have := h_inr_ge y
        change 2 * m₁ + ((σ ((blockEquiv m₁ m₂).symm (Sum.inr y))).val - 2 * m₁) = _
        omega
    have hσ₁_can : isCanonicalMatching σ₁ := by
      constructor
      · intro i
        have hi : i.val < m₁ := i.isLt
        let i' : Fin (m₁ + m₂) := ⟨i.val, by omega⟩
        have hL : pairL i' = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i)) := by
          ext; rw [blockEquiv_symm_inl]; simp [pairL, i']
        have hR : pairR i' = (blockEquiv m₁ m₂).symm (Sum.inl (pairR i)) := by
          ext; rw [blockEquiv_symm_inl]; simp [pairR, i']
        rw [Fin.lt_def]
        change (σ ((blockEquiv m₁ m₂).symm (Sum.inl (pairL i)))).val <
          (σ ((blockEquiv m₁ m₂).symm (Sum.inl (pairR i)))).val
        rw [← hL, ← hR]
        exact Fin.lt_def.mp (hcan.1 i')
      · intro i j hij
        let i' : Fin (m₁ + m₂) := ⟨i.val, by omega⟩
        let j' : Fin (m₁ + m₂) := ⟨j.val, by omega⟩
        have hLi : pairL i' = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i)) := by
          ext; rw [blockEquiv_symm_inl]; simp [pairL, i']
        have hLj : pairL j' = (blockEquiv m₁ m₂).symm (Sum.inl (pairL j)) := by
          ext; rw [blockEquiv_symm_inl]; simp [pairL, j']
        rw [Fin.lt_def]
        change (σ ((blockEquiv m₁ m₂).symm (Sum.inl (pairL i)))).val <
          (σ ((blockEquiv m₁ m₂).symm (Sum.inl (pairL j)))).val
        rw [← hLi, ← hLj]
        exact Fin.lt_def.mp (hcan.2 _ _ hij)
    have hσ₂_can : isCanonicalMatching σ₂ := by
      constructor
      · intro j
        let j' : Fin (m₁ + m₂) := ⟨m₁ + j.val, by omega⟩
        have hL : pairL j' = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j)) := by
          ext; rw [blockEquiv_symm_inr]; simp [pairL, j']; omega
        have hR : pairR j' = (blockEquiv m₁ m₂).symm (Sum.inr (pairR j)) := by
          ext; rw [blockEquiv_symm_inr]; simp [pairR, j']; omega
        rw [Fin.lt_def]
        change (σ ((blockEquiv m₁ m₂).symm (Sum.inr (pairL j)))).val - 2 * m₁ <
          (σ ((blockEquiv m₁ m₂).symm (Sum.inr (pairR j)))).val - 2 * m₁
        rw [← hL, ← hR]
        have := Fin.lt_def.mp (hcan.1 j')
        have hge := (hblk.2 j' (by simp [j'])).1
        omega
      · intro i j hij
        let i' : Fin (m₁ + m₂) := ⟨m₁ + i.val, by omega⟩
        let j' : Fin (m₁ + m₂) := ⟨m₁ + j.val, by omega⟩
        have hLi : pairL i' = (blockEquiv m₁ m₂).symm (Sum.inr (pairL i)) := by
          ext; rw [blockEquiv_symm_inr]; simp [pairL, i']; omega
        have hLj : pairL j' = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j)) := by
          ext; rw [blockEquiv_symm_inr]; simp [pairL, j']; omega
        rw [Fin.lt_def]
        change (σ ((blockEquiv m₁ m₂).symm (Sum.inr (pairL i)))).val - 2 * m₁ <
          (σ ((blockEquiv m₁ m₂).symm (Sum.inr (pairL j)))).val - 2 * m₁
        rw [← hLi, ← hLj]
        have hij' : i' < j' := by rw [Fin.lt_def]; simp [i', j']; exact Fin.lt_def.mp hij
        have := Fin.lt_def.mp (hcan.2 _ _ hij')
        have hge := (hblk.2 i' (by simp [i'])).1
        omega
    exact ⟨(σ₁, σ₂), by simp [hσ₁_can, hσ₂_can], h_eq⟩
  · rintro ⟨σ₁, σ₂⟩ _
    rw [blockPerm_sign, Units.val_mul, Int.cast_mul]
    have h_prod : (∏ i : Fin (m₁ + m₂),
        blockDiag M₁ M₂ (blockPerm σ₁ σ₂ (pairL i)) (blockPerm σ₁ σ₂ (pairR i))) =
        (∏ i : Fin m₁, M₁ (σ₁ (pairL i)) (σ₁ (pairR i))) *
        (∏ j : Fin m₂, M₂ (σ₂ (pairL j)) (σ₂ (pairR j))) := by
      rw [← Fintype.prod_equiv (finSumFinEquiv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂))
        (fun x => match x with
          | Sum.inl i => M₁ (σ₁ (pairL i)) (σ₁ (pairR i))
          | Sum.inr j => M₂ (σ₂ (pairL j)) (σ₂ (pairR j)))
        (fun i => blockDiag M₁ M₂ (blockPerm σ₁ σ₂ (pairL i)) (blockPerm σ₁ σ₂ (pairR i)))
        ?_]
      · simp [Fintype.prod_sum_type]
      · rintro (i | j)
        · have hL : pairL (Fin.castAdd m₂ i) = (blockEquiv m₁ m₂).symm (Sum.inl (pairL i)) := by
            ext; rw [blockEquiv_symm_inl]; simp [pairL]
          have hR : pairR (Fin.castAdd m₂ i) = (blockEquiv m₁ m₂).symm (Sum.inl (pairR i)) := by
            ext; rw [blockEquiv_symm_inl]; simp [pairR]
          dsimp only [finSumFinEquiv, Equiv.coe_fn_mk]
          simp only [Sum.elim_inl]
          rw [blockDiag, Matrix.submatrix_apply, hL, hR, blockPerm_apply_inl, blockPerm_apply_inl]
          simp
        · have hL : pairL (Fin.natAdd m₁ j) = (blockEquiv m₁ m₂).symm (Sum.inr (pairL j)) := by
            ext; rw [blockEquiv_symm_inr]; simp [pairL]; omega
          have hR : pairR (Fin.natAdd m₁ j) = (blockEquiv m₁ m₂).symm (Sum.inr (pairR j)) := by
            ext; rw [blockEquiv_symm_inr]; simp [pairR]; omega
          dsimp only [finSumFinEquiv, Equiv.coe_fn_mk]
          simp only [Sum.elim_inr]
          rw [blockDiag, Matrix.submatrix_apply, hL, hR, blockPerm_apply_inr, blockPerm_apply_inr]
          simp
    rw [h_prod]
    ring

end BlockDiag

section PfaffianSq

private lemma pfaffian_cast {m₁ m₂ : ℕ} {R : Type*} [CommRing R] (h : m₁ = m₂)
    (M : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    pfaffian (M.submatrix (finCongr (congrArg (2 * ·) h)) (finCongr (congrArg (2 * ·) h))) =
      pfaffian M := by
  subst h
  rfl

private lemma pfaffian_sq_eq_det_field :
    ∀ {m : ℕ} {K : Type*} [Field K] {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K},
      IsAlt M → pfaffian M ^ 2 = M.det
  | 0, K, _, M, _ => by
    have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Matrix.det_isEmpty, pfaffian_zero, one_pow]
  | m + 1, K, _, M, hM => by
    classical
    by_cases h_zero : ∀ i j : Fin (2 * (m + 1)), M i j = 0
    · have hM_eq : M = 0 := by ext i j; exact h_zero i j
      have hpf : pfaffian M = 0 := by
        unfold pfaffian
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hprod : (∏ i : Fin (m + 1), M (σ (pairL i)) (σ (pairR i))) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin (m + 1))) (h_zero _ _)
        rw [hprod, mul_zero]
      rw [hpf, sq, mul_zero, hM_eq, Matrix.det_zero]
    · push Not at h_zero
      obtain ⟨a, b, hab⟩ := h_zero
      have hab_ne : a ≠ b := by
        rintro rfl
        exact hab (hM.1 a)
      let τ₁ : Perm (Fin (2 * (m + 1))) := Equiv.swap 0 a
      let x : Fin (2 * (m + 1)) := τ₁.symm b
      have hx0 : x ≠ 0 := by
        intro hx
        have h0 : τ₁ x = τ₁ 0 := congrArg τ₁ hx
        simp [x, τ₁] at h0
        exact hab_ne h0.symm
      let τ : Perm (Fin (2 * (m + 1))) := τ₁ * Equiv.swap 1 x
      have hτ0 : τ 0 = a := by
        have h01 : (0 : Fin (2 * (m + 1))) ≠ 1 := Fin.ext_iff.ne.mpr (by simp)
        simp [τ, τ₁, Equiv.swap_apply_of_ne_of_ne h01 hx0.symm]
      have hτ1 : τ 1 = b := by
        simp [τ, x]
      let Pτ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
        Matrix.of fun i j => if τ j = i then 1 else 0
      have hPτ_det : Pτ.det = (Perm.sign τ : K) := by
        have hPτ_eq : Pτᵀ = (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K).submatrix τ id := by
          ext i j
          simp [Pτ, Matrix.one_apply, eq_comm]
        rw [← Matrix.det_transpose, hPτ_eq, Matrix.det_permute, Matrix.det_one, mul_one]
      have hPτ_det_sq : Pτ.det ^ 2 = 1 := by
        rw [hPτ_det, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq (Perm.sign τ)]
        simp
      let M' : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := Pτᵀ * M * Pτ
      have hM' : IsAlt M' := isAlt_transpose_mul_mul hM Pτ
      have hM'_entry : ∀ i j, M' i j = M (τ i) (τ j) := by
        intro i j
        simp only [M', Matrix.mul_apply, Matrix.transpose_apply, Pτ, Matrix.of_apply]
        rw [Finset.sum_eq_single (τ j)]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (τ i)]
          · simp
          · intro k _ hki
            simp [Ne.symm hki]
          · intro hti
            exact absurd (mem_univ (τ i)) hti
        · intro l _ hlj
          have h0 : (if τ j = l then (1 : K) else 0) = 0 := by simp [Ne.symm hlj]
          simp [h0]
        · intro htj
          exact absurd (mem_univ (τ j)) htj
      have hc : M' 0 1 ≠ 0 := by
        rw [hM'_entry, hτ0, hτ1]
        exact hab
      let c : K := M' 0 1
      have hpf_M' : pfaffian M' ^ 2 = pfaffian M ^ 2 := by
        rw [pfaffian_transpose_mul_mul hM Pτ, mul_pow, hPτ_det_sq, one_mul]
      have hdet_M' : M'.det = M.det := by
        simp only [M', Matrix.det_mul, Matrix.det_transpose]
        calc
          Pτ.det * M.det * Pτ.det = Pτ.det ^ 2 * M.det := by ring
          _ = M.det := by rw [hPτ_det_sq, one_mul]
      rw [← hpf_M', ← hdet_M']
      let B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := fun i j =>
        if i = j then 1
        else if i = 0 ∧ 2 ≤ j.val then M' 1 j / c
        else if i = 1 ∧ 2 ≤ j.val then -M' 0 j / c
        else 0
      have hB_upper : B.BlockTriangular id := by
        intro i j hij
        have hij' : j.val < i.val := hij
        have hne : i ≠ j := by intro h; subst h; omega
        have h0 : ¬ (i = 0 ∧ 2 ≤ j.val) := by rintro ⟨rfl, _⟩; simp at hij'
        have h1 : ¬ (i = 1 ∧ 2 ≤ j.val) := by
          rintro ⟨rfl, hj2⟩
          simp only [Fin.val_one] at hij'
          omega
        simp [B, hne, h0, h1]
      have hB_det : B.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hB_upper]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [B]
      let N : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := Bᵀ * M' * B
      have hN : IsAlt N := isAlt_transpose_mul_mul hM' B
      have hpf_N : pfaffian N = pfaffian M' := by
        rw [pfaffian_transpose_mul_mul hM' B, hB_det, one_mul]
      have hdet_N : N.det = M'.det := by
        simp only [N, Matrix.det_mul, Matrix.det_transpose, hB_det, one_mul, mul_one]
      rw [← hpf_N, ← hdet_N]
      have hB_col0 : ∀ r, B r 0 = if r = 0 then 1 else 0 := by
        intro r
        by_cases hr : r = 0
        · subst hr; simp [B]
        · simp [B, hr]
      have hB_col1 : ∀ r, B r 1 = if r = 1 then 1 else 0 := by
        intro r
        by_cases hr : r = 1
        · subst hr; simp [B]
        · simp [B, hr]
          intro _ h2
          have := Nat.mod_le 1 (2 * (m + 1))
          omega
      have hN_01 : N 0 1 = c := by
        simp only [N, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single 1]
        · simp [hB_col1 1]
          rw [Finset.sum_eq_single 0]
          · simp [hB_col0 0]; rfl
          · intro r _ hr; simp [hB_col0 r, hr]
          · intro h; exact absurd (mem_univ 0) h
        · intro s _ hs; simp [hB_col1 s, hs]
        · intro h; exact absurd (mem_univ 1) h
      have hN_10 : N 1 0 = -c := by
        rw [hN.2 1 0, hN_01]
      have hB_colk : ∀ k : Fin (2 * (m + 1)), 2 ≤ k.val → ∀ s,
          B s k = (if s = k then 1 else 0) + (if s = 0 then M' 1 k / c else 0) +
            (if s = 1 then -M' 0 k / c else 0) := by
        intro k hk s
        have hk0 : (0 : Fin (2 * (m + 1))) ≠ k := by intro h; rw [← h] at hk; simp at hk
        have hk1 : (1 : Fin (2 * (m + 1))) ≠ k := by
          intro h; rw [← h] at hk
          have := Nat.mod_le 1 (2 * (m + 1))
          simp only [Fin.val_one] at hk
          omega
        have h01 : (0 : Fin (2 * (m + 1))) ≠ 1 := Fin.ext_iff.ne.mpr (by simp)
        by_cases hsk : s = k
        · subst hsk; simp [B, hk0.symm, hk1.symm]
        · by_cases hs0 : s = 0
          · subst hs0; simp [B, hsk, hk]
          · by_cases hs1 : s = 1
            · subst hs1; simp [B, hsk, h01.symm, hk]
            · simp [B, hsk, hs0, hs1]
      have hN_0k : ∀ k : Fin (2 * (m + 1)), 2 ≤ k.val → N 0 k = 0 := by
        intro k hk
        have h_row0 : ∀ s, (Bᵀ * M') 0 s = M' 0 s := by
          intro s
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_eq_single 0]
          · simp [hB_col0 0]
          · intro r _ hr; simp [hB_col0 r, hr]
          · intro h; exact absurd (mem_univ 0) h
        simp only [N, Matrix.mul_apply, h_row0]
        simp_rw [hB_colk k hk, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', mem_univ, ite_true]
        rw [hM'.1 0, zero_mul, add_zero]
        dsimp only [c] at hc ⊢
        field_simp [hc]
        ring
      have hN_1k : ∀ k : Fin (2 * (m + 1)), 2 ≤ k.val → N 1 k = 0 := by
        intro k hk
        have h_row1 : ∀ s, (Bᵀ * M') 1 s = M' 1 s := by
          intro s
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_eq_single 1]
          · simp [hB_col1 1]
          · intro r _ hr; simp [hB_col1 r, hr]
          · intro h; exact absurd (mem_univ 1) h
        simp only [N, Matrix.mul_apply, h_row1]
        simp_rw [hB_colk k hk, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', mem_univ, ite_true]
        rw [hM'.1 1, zero_mul, add_zero, hM'.2 1 0]
        dsimp only [c] at hc ⊢
        field_simp [hc]
        ring
      let M'' : Matrix (Fin (2 * m)) (Fin (2 * m)) K := fun i j =>
        N ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩
      have hM'' : IsAlt M'' := by
        constructor
        · intro i; exact hN.1 _
        · intro i j; exact hN.2 _ _
      let C₂ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) K := !![0, c; -c, 0]
      have hm_eq : 1 + m = m + 1 := Nat.add_comm 1 m
      let N' : Matrix (Fin (2 * (1 + m))) (Fin (2 * (1 + m))) K :=
        N.submatrix (finCongr (congrArg (2 * ·) hm_eq)) (finCongr (congrArg (2 * ·) hm_eq))
      have hN'_eq : N' = blockDiag C₂ M'' := by
        ext i j
        simp only [N', blockDiag, Matrix.submatrix_apply]
        rcases hi : blockEquiv 1 m i with a | b <;> rcases hj : blockEquiv 1 m j with a' | b'
        · have ei : i.val = a.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hi)
            rw [blockEquiv_symm_inl] at this
            exact this
          have ej : j.val = a'.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hj)
            rw [blockEquiv_symm_inl] at this
            exact this
          fin_cases a <;> fin_cases a'
          · have hi0 : (finCongr (congrArg (2 * ·) hm_eq) i) = 0 := Fin.ext (by simp [ei])
            have hj0 : (finCongr (congrArg (2 * ·) hm_eq) j) = 0 := Fin.ext (by simp [ej])
            rw [hi0, hj0, hN.1 0]; simp [C₂]
          · have hi0 : (finCongr (congrArg (2 * ·) hm_eq) i) = 0 := Fin.ext (by simp [ei])
            have hj1 : (finCongr (congrArg (2 * ·) hm_eq) j) = 1 :=
              Fin.ext (by simp [ej, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
            rw [hi0, hj1, hN_01]; simp [C₂]
          · have hi1 : (finCongr (congrArg (2 * ·) hm_eq) i) = 1 :=
              Fin.ext (by simp [ei, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
            have hj0 : (finCongr (congrArg (2 * ·) hm_eq) j) = 0 := Fin.ext (by simp [ej])
            rw [hi1, hj0, hN_10]; simp [C₂]
          · have hi1 : (finCongr (congrArg (2 * ·) hm_eq) i) = 1 :=
              Fin.ext (by simp [ei, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
            have hj1 : (finCongr (congrArg (2 * ·) hm_eq) j) = 1 :=
              Fin.ext (by simp [ej, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
            rw [hi1, hj1, hN.1 1]; simp [C₂]
        · have ei : i.val = a.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hi)
            rw [blockEquiv_symm_inl] at this
            exact this
          have ej : j.val = 2 + b'.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hj)
            rw [blockEquiv_symm_inr] at this
            exact this
          have hj2 : 2 ≤ (finCongr (congrArg (2 * ·) hm_eq) j).val := by simp [ej]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          fin_cases a
          · have hi0 : (finCongr (congrArg (2 * ·) hm_eq) i) = 0 := Fin.ext (by simp [ei])
            rw [hi0]; exact hN_0k _ hj2
          · have hi1 : (finCongr (congrArg (2 * ·) hm_eq) i) = 1 :=
              Fin.ext (by simp [ei, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
            rw [hi1]; exact hN_1k _ hj2
        · have ei : i.val = 2 + b.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hi)
            rw [blockEquiv_symm_inr] at this
            exact this
          have ej : j.val = a'.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hj)
            rw [blockEquiv_symm_inl] at this
            exact this
          have hi2 : 2 ≤ (finCongr (congrArg (2 * ·) hm_eq) i).val := by simp [ei]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          fin_cases a'
          · have hj0 : (finCongr (congrArg (2 * ·) hm_eq) j) = 0 := Fin.ext (by simp [ej])
            rw [hj0, hN.2 _ 0, hN_0k _ hi2, neg_zero]
          · have hj1 : (finCongr (congrArg (2 * ·) hm_eq) j) = 1 :=
              Fin.ext (by simp [ej, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
            rw [hj1, hN.2 _ 1, hN_1k _ hi2, neg_zero]
        · have ei : i.val = 2 + b.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hi)
            rw [blockEquiv_symm_inr] at this
            exact this
          have ej : j.val = 2 + b'.val := by
            have := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hj)
            rw [blockEquiv_symm_inr] at this
            exact this
          simp only [Matrix.fromBlocks_apply₂₂]
          congr 1 <;> ext <;> simp [ei, ej]
      have hpf_N' : pfaffian N' = pfaffian N := pfaffian_cast hm_eq N
      have hdet_N' : N'.det = N.det := Matrix.det_submatrix_equiv_self _ N
      rw [← hpf_N', ← hdet_N', hN'_eq, pfaffian_blockDiag, det_blockDiag]
      have hC₂_pf : pfaffian C₂ = c := by rw [pfaffian_fin2]; rfl
      have hC₂_det : C₂.det = c ^ 2 := by
        simp [C₂, Matrix.det_fin_two]
        ring
      rw [hC₂_pf, hC₂_det, mul_pow, pfaffian_sq_eq_det_field hM'']

/-- **Cayley's theorem**: for any `2m × 2m` alternating matrix `M` over a commutative ring `R`,
`(pfaffian M) ^ 2 = M.det`. -/
theorem pfaffian_sq_eq_det {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : IsAlt M) :
    pfaffian M ^ 2 = M.det := by
  let Idx := { p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2 }
  let P := MvPolynomial Idx ℤ
  let K := FractionRing P
  let M_poly : Matrix (Fin (2 * m)) (Fin (2 * m)) P := fun i j =>
    if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
    else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
    else 0
  have hM_poly_alt : IsAlt M_poly := by
    constructor
    · intro i; simp [M_poly]
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hji : ¬ j < i := lt_asymm hij
        simp [M_poly, hij, hji]
      · simp [M_poly]
      · have hij' : ¬ i < j := lt_asymm hij
        simp [M_poly, hij, hij']
  have hM_poly_K_alt : IsAlt (M_poly.map (algebraMap P K)) := by
    constructor
    · intro i; simp [hM_poly_alt.1 i]
    · intro i j; simp [hM_poly_alt.2 i j]
  have h_K : pfaffian (M_poly.map (algebraMap P K)) ^ 2 = (M_poly.map (algebraMap P K)).det :=
    pfaffian_sq_eq_det_field hM_poly_K_alt
  have h_P : pfaffian M_poly ^ 2 = M_poly.det := by
    apply IsFractionRing.injective P K
    have h_det_K : (M_poly.map (algebraMap P K)).det = algebraMap P K M_poly.det :=
      (RingHom.map_det (algebraMap P K) M_poly).symm
    rw [map_pow, ← pfaffian_map (algebraMap P K), ← h_det_K]
    exact h_K
  let val : Idx → R := fun p => M p.1.1 p.1.2
  let ev : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) val
  have h_ev_M : M_poly.map ev = M := by
    ext i j
    rw [Matrix.map_apply]
    dsimp only [M_poly]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, ↓reduceDIte]
      dsimp only [ev]
      rw [MvPolynomial.eval₂Hom_X']
    · simp [hM.1 i]
    · have hij' : ¬ i < j := lt_asymm hij
      simp only [hij', hij, ↓reduceDIte, map_neg]
      dsimp only [ev]
      rw [MvPolynomial.eval₂Hom_X']
      exact (hM.2 i j).symm
  have h_ev := congrArg ev h_P
  have h_det_ev : (M_poly.map ev).det = ev M_poly.det := (RingHom.map_det ev M_poly).symm
  rw [map_pow, ← pfaffian_map ev, ← h_det_ev, h_ev_M] at h_ev
  exact h_ev

end PfaffianSq

end ChernGaussBonnetPfaffian

end

end