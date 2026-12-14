module

public import Mathlib

/-!
# Kaplansky's Theorem on Quadratic Forms

This file formalizes Kaplansky's radical and Kaplansky's quadratic form theorems over a field
`F` of characteristic `≠ 2` (Wikidata `Q17098379`):
- `IsRepresented a b c`: whether the binary diagonal form `⟨a, b⟩` represents `c` (`∃ x y, a x² + b y² = c`).
- `IsIsotropic`: whether a diagonal quadratic form `fun i => a i` of dimension `n` is isotropic.
- `kaplanskyRadical F`: the Kaplansky radical `R(F) = { a ∈ Fˣ | ∀ b ∈ Fˣ, IsRepresented 1 (-a) b }`.
- `kaplanskyRadical_mem_iff_reciprocity`: `a ∈ R(F) ↔ ∀ b : Fˣ, IsRepresented 1 (-b) a`.
- `kaplanskyRadical_isSubgroup`: `R(F)` is a subgroup of `Fˣ` containing all squares `(Fˣ)²`.
- `kaplansky_u_invariant_le_two`: if `[Fˣ : (Fˣ)²] ≤ 2` and `-1` is a square, every `3`-dimensional
  (in fact `2`-dimensional) diagonal form is isotropic.
- `kaplansky_u_invariant_le_four`: **Kaplansky's theorem**: if `F` has `char ≠ 2`, at most `4`
  square classes (`Fintype.card (Fˣ ⧸ (MonoidHom.pow 2).range) ≤ 4`), and level `s(F) ≤ 2`
  (`∃ u v : F, u ^ 2 + v ^ 2 = -1`), then every `5`-dimensional diagonal quadratic form over `F`
  is isotropic (`u(F) ≤ 4`).
-/

public section

namespace KaplanskyQuadraticForms

variable {F : Type*} [Field F]

/-- The binary diagonal quadratic form `⟨a, b⟩` represents `c` over `F` if `a * x^2 + b * y^2 = c`
for some `x, y : F`. -/
def IsRepresented (a b c : F) : Prop :=
  ∃ x y : F, a * x ^ 2 + b * y ^ 2 = c

/-- A diagonal quadratic form `a : Fin n → F` is isotropic if there exists a nonzero vector `x`
with `∑ i, a i * (x i)^2 = 0`. -/
def IsIsotropic {n : ℕ} (a : Fin n → F) : Prop :=
  ∃ x : Fin n → F, x ≠ 0 ∧ ∑ i : Fin n, a i * (x i) ^ 2 = 0

/-- **Brahmagupta's identity** for binary diagonal forms `⟨1, -b⟩`:
the set of represented nonzero elements is closed under multiplication. -/
lemma isRepresented_mul {b c d : F} (hc : IsRepresented 1 (-b) c)
    (hd : IsRepresented 1 (-b) d) : IsRepresented 1 (-b) (c * d) := by
  rcases hc with ⟨x₁, y₁, h₁⟩
  rcases hd with ⟨x₂, y₂, h₂⟩
  refine ⟨x₁ * x₂ + b * y₁ * y₂, x₁ * y₂ + x₂ * y₁, ?_⟩
  rw [← h₁, ← h₂]
  ring

/-- `⟨1, -1⟩` is universal over any field of characteristic `≠ 2`. -/
lemma isRepresented_one_neg_one (h2 : (2 : F) ≠ 0) (b : F) :
    IsRepresented (1 : F) (-1) b := by
  refine ⟨(b + 1) / 2, (b - 1) / 2, ?_⟩
  field_simp
  ring

/-- Reciprocity for binary forms `⟨1, -a⟩` when `a, b ≠ 0`:
`⟨1, -a⟩` represents `b` iff `⟨1, -b⟩` represents `a`. -/
lemma isRepresented_reciprocity (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsRepresented (1 : F) (-a) b ↔ IsRepresented (1 : F) (-b) a := by
  have hdir : ∀ {u v : F}, u ≠ 0 → v ≠ 0 →
      IsRepresented (1 : F) (-u) v → IsRepresented (1 : F) (-v) u := by
    intro u v hu hv ⟨x, y, hxy⟩
    by_cases hy : y = 0
    · rw [hy] at hxy
      have hvx : v = x ^ 2 := by simpa using hxy.symm
      have hx : x ≠ 0 := by intro hx0; rw [hx0] at hvx; exact hv (by simpa using hvx)
      obtain ⟨z, w, hzw⟩ := isRepresented_one_neg_one h2 u
      refine ⟨z, w / x, ?_⟩
      rw [hvx]
      calc 1 * z ^ 2 + -(x ^ 2) * (w / x) ^ 2
          = 1 * z ^ 2 + (-1) * w ^ 2 := by field_simp
        _ = u := hzw
    · refine ⟨x / y, 1 / y, ?_⟩
      calc 1 * (x / y) ^ 2 + -v * (1 / y) ^ 2
          = (x ^ 2 - v) / y ^ 2 := by field_simp [hy]; ring
        _ = (x ^ 2 - (1 * x ^ 2 + -u * y ^ 2)) / y ^ 2 := by rw [hxy]
        _ = u := by field_simp [hy]; ring
  exact ⟨hdir ha hb, hdir hb ha⟩

/-- The **Kaplansky radical** `R(F)` of a field `F`: the set of `a : Fˣ` such that the binary
form `⟨1, -a⟩` is universal on `Fˣ`. -/
def kaplanskyRadicalSet (F : Type*) [Field F] : Set Fˣ :=
  { a : Fˣ | ∀ b : Fˣ, IsRepresented (1 : F) (-(a : F)) (b : F) }

/-- Characterization of the Kaplansky radical via reciprocity:
`a ∈ R(F) ↔ ∀ b : Fˣ, IsRepresented 1 (-b) a`. -/
theorem kaplanskyRadical_mem_iff_reciprocity (h2 : (2 : F) ≠ 0) (a : Fˣ) :
    a ∈ kaplanskyRadicalSet F ↔ ∀ b : Fˣ, IsRepresented (1 : F) (-(b : F)) (a : F) := by
  constructor
  · intro ha b
    exact (isRepresented_reciprocity h2 a.ne_zero b.ne_zero).mp (ha b)
  · intro ha b
    exact (isRepresented_reciprocity h2 a.ne_zero b.ne_zero).mpr (ha b)

/-- The Kaplansky radical as a subgroup of `Fˣ`. -/
def kaplanskyRadical (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : Subgroup Fˣ where
  carrier := kaplanskyRadicalSet F
  one_mem' b := by
    simpa using isRepresented_one_neg_one h2 (b : F)
  mul_mem' {a₁ a₂} ha₁ ha₂ := by
    rw [kaplanskyRadical_mem_iff_reciprocity h2] at ha₁ ha₂ ⊢
    intro b
    simpa using isRepresented_mul (ha₁ b) (ha₂ b)
  inv_mem' {a} ha := by
    rw [kaplanskyRadical_mem_iff_reciprocity h2] at ha ⊢
    intro b
    rcases ha b with ⟨x, y, hxy⟩
    refine ⟨x / (a : F), y / (a : F), ?_⟩
    calc 1 * (x / (a : F)) ^ 2 + -(b : F) * (y / (a : F)) ^ 2
        = (1 * x ^ 2 + -(b : F) * y ^ 2) / (a : F) ^ 2 := by field_simp
      _ = (a : F) / (a : F) ^ 2 := by rw [hxy]
      _ = ((a⁻¹ : Fˣ) : F) := by
          rw [Units.val_inv_eq_inv_val]
          field_simp [a.ne_zero]

/-- Subgroup of squares `(Fˣ)²` in `Fˣ`. -/
def squareSubgroup (F : Type*) [Field F] : Subgroup Fˣ where
  carrier := { x : Fˣ | ∃ c : Fˣ, c ^ 2 = x }
  one_mem' := ⟨1, one_pow 2⟩
  mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ * c₂, mul_pow c₁ c₂ 2⟩
  inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨c⁻¹, inv_pow c 2⟩

/-- Every square `c²` belongs to the Kaplansky radical `R(F)`. -/
theorem squareSubgroup_le_kaplanskyRadical (h2 : (2 : F) ≠ 0) :
    squareSubgroup F ≤ kaplanskyRadical F h2 := by
  rintro x ⟨c, rfl⟩ b
  obtain ⟨z, w, hzw⟩ := isRepresented_one_neg_one h2 (b : F)
  refine ⟨z, w / (c : F), ?_⟩
  simp only [Units.val_pow_eq_pow_val]
  calc 1 * z ^ 2 + -((c : F) ^ 2) * (w / (c : F)) ^ 2
      = 1 * z ^ 2 + (-1) * w ^ 2 := by field_simp [c.ne_zero]
    _ = (b : F) := hzw

/-- If `a : Fin 3 → Fˣ` has two entries in the same square class and `-1` is a sum of
two squares (`u^2 + v^2 = -1`), and all three entries are in the same square class, then `a` is
isotropic. -/
private lemma isIsotropic_of_three_same_square_class
    (hneg : ∃ u v : F, u ^ 2 + v ^ 2 = -1)
    {n : ℕ} (a : Fin n → F) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {c₁ c₂ : F} (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (h1 : a i = c₁ ^ 2 * a k) (h2 : a j = c₂ ^ 2 * a k) :
    IsIsotropic a := by
  rcases hneg with ⟨u, v, huv⟩
  let x : Fin n → F := fun t =>
    if t = i then u / c₁ else if t = j then v / c₂ else if t = k then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have hxk : x k = 0 := congr_fun hx0 k
    simp [x, hik.symm, hjk.symm] at hxk
  · have hsum : ∑ t : Fin n, a t * (x t) ^ 2 =
        a i * (x i) ^ 2 + a j * (x j) ^ 2 + a k * (x k) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase i).erase j) _
          (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩)]
      have hrest : ∑ t ∈ (((Finset.univ.erase i).erase j).erase k), a t * (x t) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        have htk : t ≠ k := (Finset.mem_erase.mp ht).1
        have htj : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
        simp [x, hti, htj, htk]
      rw [hrest, add_zero]; ring
    rw [hsum]
    simp only [x, ↓reduceIte, hij.symm, hik.symm, hjk.symm]
    rw [h1, h2]
    have calc1 : c₁ ^ 2 * a k * (u / c₁) ^ 2 + c₂ ^ 2 * a k * (v / c₂) ^ 2 + a k * 1 ^ 2 =
        a k * (u ^ 2 + v ^ 2 + 1) := by
      field_simp [hc1, hc2]
    rw [calc1, huv]
    ring

/-- If `a` has two entries `i ≠ j` with `a i = - c^2 * a j`, then `a` is isotropic. -/
private lemma isIsotropic_of_neg_square_class
    {n : ℕ} (a : Fin n → F) {i j : Fin n} (hij : i ≠ j)
    {c : F} (_hc : c ≠ 0) (h : a i = -(c ^ 2) * a j) :
    IsIsotropic a := by
  let x : Fin n → F := fun t => if t = i then 1 else if t = j then c else 0
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have hxi : x i = 0 := congr_fun hx0 i
    simp [x] at hxi
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ t ∈ (Finset.univ.erase i).erase j, a t * (x t) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      have htj : t ≠ j := (Finset.mem_erase.mp ht).1
      have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp [x, hti, htj]
    rw [hrest, add_zero]
    simp only [x, ↓reduceIte, hij.symm, h]
    ring

/-- If `a` has three entries `i, j, k` (pairwise distinct) all in `{± c^2 * a k}` and
`-1 = u^2 + v^2`, then `a` is isotropic. -/
private lemma isIsotropic_of_three_pm_square_class
    (hneg : ∃ u v : F, u ^ 2 + v ^ 2 = -1)
    {n : ℕ} (a : Fin n → F) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {ε₁ ε₂ : F} (hε1 : ε₁ = 1 ∨ ε₁ = -1) (hε2 : ε₂ = 1 ∨ ε₂ = -1)
    {c₁ c₂ : F} (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (h1 : a i = ε₁ * c₁ ^ 2 * a k) (h2 : a j = ε₂ * c₂ ^ 2 * a k) :
    IsIsotropic a := by
  rcases hε1 with rfl | rfl
  · rcases hε2 with rfl | rfl
    · simp only [one_mul] at h1 h2
      exact isIsotropic_of_three_same_square_class hneg a hij hik hjk hc1 hc2 h1 h2
    · have h2' : a j = -(c₂ ^ 2) * a k := by rw [h2]; ring
      exact isIsotropic_of_neg_square_class a hjk hc2 h2'
  · have h1' : a i = -(c₁ ^ 2) * a k := by rw [h1]; ring
    exact isIsotropic_of_neg_square_class a hik hc1 h1'

/-- **Kaplansky's theorem (`u`-invariant `≤ 4`)**: if `F` has at most `4` square classes
(`Fintype.card (Fˣ ⧸ squareSubgroup F) ≤ 4`) and level `s(F) ≤ 2` (`∃ u v : F, u^2 + v^2 = -1`),
then every `5`-dimensional diagonal quadratic form over `F` is isotropic. -/
theorem kaplansky_u_invariant_le_four
    [Fintype (Fˣ ⧸ squareSubgroup F)]
    (hcard : Fintype.card (Fˣ ⧸ squareSubgroup F) ≤ 4)
    (hneg : ∃ u v : F, u ^ 2 + v ^ 2 = -1)
    (a : Fin 5 → F) : IsIsotropic a := by
  classical
  -- If any `a i = 0`, then `e_i` is an isotropic vector.
  by_cases hzero : ∃ i : Fin 5, a i = 0
  · rcases hzero with ⟨i, hi⟩
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 i
      simp at this
    · simp [Pi.single_apply, hi]
  push Not at hzero
  let au : Fin 5 → Fˣ := fun i => Units.mk0 (a i) (hzero i)
  let q : Fin 5 → (Fˣ ⧸ squareSubgroup F) := fun i => QuotientGroup.mk (au i)
  let m : Fˣ ⧸ squareSubgroup F := QuotientGroup.mk (-1 : Fˣ)
  -- Case 1: `-1` is a square (`m = 1`).
  by_cases hm : m = 1
  · have hnot_inj : ¬ Function.Injective q := by
      intro hinj
      have hle := Fintype.card_le_of_injective q hinj
      simp only [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hij_eq, hij_ne⟩
    have hm1 : (-1 : Fˣ) ∈ squareSubgroup F := by
      have h1 : QuotientGroup.mk (1 : Fˣ) = QuotientGroup.mk (-1 : Fˣ) := hm.symm
      simpa using QuotientGroup.eq.mp h1
    have hmem : (au j)⁻¹ * au i ∈ squareSubgroup F := QuotientGroup.eq.mp hij_eq.symm
    have hneg_mem : (au j)⁻¹ * (-au i) ∈ squareSubgroup F := by
      have : (au j)⁻¹ * (-au i) = (-1 : Fˣ) * ((au j)⁻¹ * au i) := by
        simp [mul_comm]
      rw [this]
      exact (squareSubgroup F).mul_mem hm1 hmem
    rcases hneg_mem with ⟨c, hc⟩
    have hval := congrArg Units.val hc
    simp only [Units.val_pow_eq_pow_val, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_neg] at hval
    have haij : a i = -(c : F) ^ 2 * a j := by
      have : -a i = a j * (c : F) ^ 2 := by
        calc -a i = (au j : F) * ((au j : F)⁻¹ * -(au i : F)) := by simp [au, hzero j]
          _ = a j * (c : F) ^ 2 := by rw [← hval]; rfl
      linear_combination -this
    exact isIsotropic_of_neg_square_class a hij_ne c.ne_zero haij
  -- Case 2: `-1` is not a square (`m ≠ 1`), so `m` acts as a fixed-point-free involution.
  · have hm2 : m * m = 1 := by
      change QuotientGroup.mk ((-1 : Fˣ) * (-1 : Fˣ)) = 1
      simp
    have hone : ∀ z : Fˣ ⧸ squareSubgroup F, 1 * z = z := fun z =>
      Quotient.inductionOn z fun x => by
        change QuotientGroup.mk (1 : Fˣ) * QuotientGroup.mk x = QuotientGroup.mk x
        rw [← QuotientGroup.mk_mul, one_mul]
    have h_three_in_pm : ∀ g : Fˣ ⧸ squareSubgroup F,
        ∀ S : Finset (Fin 5), 3 ≤ S.card → (∀ i ∈ S, q i = g ∨ q i = m * g) →
        IsIsotropic a := by
      intro g S hScard hS
      have h1 : ∃ i ∈ S, True := Finset.card_pos.mp (by omega) |> fun ⟨i, hi⟩ => ⟨i, hi, trivial⟩
      rcases h1 with ⟨i, hi, _⟩
      have hS2 : 2 ≤ (S.erase i).card := by
        rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i).card)
      have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hS3 : 1 ≤ ((S.erase i).erase j).card := by
        rw [Finset.card_erase_of_mem hj]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i).erase j).card)
      have hkS : k ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      have hpm : ∀ t ∈ S, ∃ (ε : F) (c : F), (ε = 1 ∨ ε = -1) ∧ c ≠ 0 ∧ a t = ε * c ^ 2 * a k := by
        intro t ht
        rcases hS t ht with hqt | hqt <;> rcases hS k hkS with hqk | hqk
        · have hmem : (au k)⁻¹ * au t ∈ squareSubgroup F := QuotientGroup.eq.mp (hqk.trans hqt.symm)
          rcases hmem with ⟨c, hc⟩
          have hval := congrArg Units.val hc
          simp only [Units.val_pow_eq_pow_val, Units.val_mul,
            Units.val_inv_eq_inv_val] at hval
          refine ⟨1, (c : F), Or.inl rfl, c.ne_zero, ?_⟩
          calc a t = (au k : F) * ((au k : F)⁻¹ * (au t : F)) := by simp [au, hzero k]
            _ = a k * (c : F) ^ 2 := by rw [← hval]; rfl
            _ = 1 * (c : F) ^ 2 * a k := by ring
        · have hmem : (-au k)⁻¹ * au t ∈ squareSubgroup F := by
            apply QuotientGroup.eq.mp
            have hneg_k : QuotientGroup.mk (-au k) = m * q k := by
              have : (-au k) = (-1 : Fˣ) * au k := by simp
              rw [this, QuotientGroup.mk_mul]
            rw [hneg_k, hqk, ← mul_assoc m m g, hm2, hone]
            exact hqt.symm
          rcases hmem with ⟨c, hc⟩
          have hval := congrArg Units.val hc
          simp only [Units.val_pow_eq_pow_val, Units.val_mul,
            Units.val_inv_eq_inv_val, Units.val_neg] at hval
          refine ⟨-1, (c : F), Or.inr rfl, c.ne_zero, ?_⟩
          calc a t = -(au k : F) * ((-(au k : F))⁻¹ * (au t : F)) := by simp [au, hzero k]
            _ = -a k * (c : F) ^ 2 := by rw [← hval]; rfl
            _ = -1 * (c : F) ^ 2 * a k := by ring
        · have hmem : (au k)⁻¹ * (-au t) ∈ squareSubgroup F := by
            apply QuotientGroup.eq.mp
            have hneg_t : QuotientGroup.mk (-au t) = m * q t := by
              have : (-au t) = (-1 : Fˣ) * au t := by simp
              rw [this, QuotientGroup.mk_mul]
            rw [hneg_t, hqt, ← mul_assoc m m g, hm2, hone]
            exact hqk
          rcases hmem with ⟨c, hc⟩
          have hval := congrArg Units.val hc
          simp only [Units.val_pow_eq_pow_val, Units.val_mul,
            Units.val_inv_eq_inv_val, Units.val_neg] at hval
          refine ⟨-1, (c : F), Or.inr rfl, c.ne_zero, ?_⟩
          have hneg_t : -a t = a k * (c : F) ^ 2 := by
            calc -a t = (au k : F) * ((au k : F)⁻¹ * -(au t : F)) := by simp [au, hzero k]
              _ = a k * (c : F) ^ 2 := by rw [← hval]; rfl
          calc a t = -(-a t) := (neg_neg _).symm
            _ = -(a k * (c : F) ^ 2) := by rw [hneg_t]
            _ = -1 * (c : F) ^ 2 * a k := by ring
        · have hmem : (au k)⁻¹ * au t ∈ squareSubgroup F := by
            apply QuotientGroup.eq.mp
            exact hqk.trans hqt.symm
          rcases hmem with ⟨c, hc⟩
          have hval := congrArg Units.val hc
          simp only [Units.val_pow_eq_pow_val, Units.val_mul,
            Units.val_inv_eq_inv_val] at hval
          refine ⟨1, (c : F), Or.inl rfl, c.ne_zero, ?_⟩
          calc a t = (au k : F) * ((au k : F)⁻¹ * (au t : F)) := by simp [au, hzero k]
            _ = a k * (c : F) ^ 2 := by rw [← hval]; rfl
            _ = 1 * (c : F) ^ 2 * a k := by ring
      rcases hpm i hi with ⟨ε₁, c₁, hε1, hc1, h1'⟩
      rcases hpm j hjS with ⟨ε₂, c₂, hε2, hc2, h2'⟩
      exact isIsotropic_of_three_pm_square_class hneg a hij hik hjk hε1 hε2 hc1 hc2 h1' h2'
    -- Now partition `Fin 5` into `S₀ = {i | q i = q 0 ∨ q i = m * q 0}` and `S₀ᶜ`.
    let g₀ := q 0
    let S₀ : Finset (Fin 5) := Finset.univ.filter (fun i => q i = g₀ ∨ q i = m * g₀)
    by_cases hS₀ : 3 ≤ S₀.card
    · exact h_three_in_pm g₀ S₀ hS₀ (fun i hi => (Finset.mem_filter.mp hi).2)
    · have hSc : 3 ≤ (Finset.univ \ S₀).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S₀).card)
      let g₂ := q i₂
      have hg2_ne1 : g₂ ≠ g₀ := by
        intro h; apply (Finset.mem_sdiff.mp hi₂).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
      have hg2_ne2 : g₂ ≠ m * g₀ := by
        intro h; apply (Finset.mem_sdiff.mp hi₂).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩
      have hmg2_ne1 : m * g₂ ≠ g₀ := by
        intro h; apply hg2_ne2
        have h1 : m * (m * g₂) = m * g₀ := congrArg (m * ·) h
        rw [← mul_assoc m m g₂, hm2, hone] at h1
        exact h1
      have hmg2_ne2 : m * g₂ ≠ m * g₀ := by
        intro h; apply hg2_ne1
        have h1 : m * (m * g₂) = m * (m * g₀) := congrArg (m * ·) h
        rw [← mul_assoc m m g₂, ← mul_assoc m m g₀, hm2, hone, hone] at h1
        exact h1
      have hg0_ne : g₀ ≠ m * g₀ := fun h => hm (by
        simpa [mul_assoc] using congrArg (· * g₀⁻¹) h.symm)
      have hg2_ne : g₂ ≠ m * g₂ := fun h => hm (by
        simpa [mul_assoc] using congrArg (· * g₂⁻¹) h.symm)
      -- All 4 elements `{g₀, m * g₀, g₂, m * g₂}` are distinct, so they exhaust `Fˣ ⧸ squareSubgroup F`!
      have hexhaust : ∀ x : Fˣ ⧸ squareSubgroup F, x = g₀ ∨ x = m * g₀ ∨ x = g₂ ∨ x = m * g₂ := by
        intro x
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h1, h2, h3, h4⟩
        let T : Finset (Fˣ ⧸ squareSubgroup F) := {g₀, m * g₀, g₂, m * g₂, x}
        have hTcard : T.card = 5 := by
          dsimp only [T]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [hg0_ne, hg2_ne, hg2_ne1.symm, hg2_ne2.symm, hmg2_ne1.symm, hmg2_ne2.symm,
              h1, h2, h3, h4, eq_comm]
        have hle : T.card ≤ Fintype.card (Fˣ ⧸ squareSubgroup F) := Finset.card_le_univ T
        omega
      refine h_three_in_pm g₂ (Finset.univ \ S₀) hSc fun i hi => ?_
      have hi_nS : i ∉ S₀ := (Finset.mem_sdiff.mp hi).2
      dsimp only [S₀] at hi_nS
      rcases hexhaust (q i) with h | h | h | h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h⟩) hi_nS
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h⟩) hi_nS
      · exact Or.inl h
      · exact Or.inr h

end KaplanskyQuadraticForms

end
