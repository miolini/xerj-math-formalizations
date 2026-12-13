module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Common

@[expose] public section

namespace DeBruijnBrick

/-!
# de Bruijn's Theorem (Brick Packing)

Formalization of de Bruijn's 1969 harmonic brick packing theorem (`Q5244285`):

1. `card_dvd_box_le`: For any `k`-dimensional box `A` tiled by axis-aligned
   rotations of a brick `d` (`A i > 0`, `d i > 0`) and any `m ≥ 2`,
   `#{ j | m ∣ d j } ≤ #{ i | m ∣ A i }`.
2. `debruijn_harmonic_brick`: If `d` is harmonic (`i ≤ j → d i ∣ d j`) and
   tiles `A`, then there exists `σ : Equiv.Perm (Fin k)` with `∀ j, d j ∣ A (σ j)`.
3. `debruijn_2d_iff`: An `A × B` rectangle (`A, B > 0`) is tiled by `a × b` bricks
   (`0 < a`, `a ∣ b`) iff `a ∣ A ∧ a ∣ B ∧ (b ∣ A ∨ b ∣ B)`.
4. `square_tiling_2d_iff`: An `A × B` rectangle (`A, B > 0`) is tiled by `a × a`
   squares (`0 < a`) iff `a ∣ A ∧ a ∣ B`.
-/

section TilingDef

/-- A `k`-dimensional axis-aligned box `∏ i, [0, A i)`. -/
def Box {k : ℕ} (A : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => Finset.range (A i)

lemma mem_box {k : ℕ} {A : Fin k → ℕ} {x : Fin k → ℕ} :
    x ∈ Box A ↔ ∀ i, x i < A i := by
  simp [Box]

/-- An axis-aligned placement of a brick `d` at corner `c` with orientation `π`. -/
structure BrickTile {k : ℕ} (d : Fin k → ℕ) where
  corner : Fin k → ℕ
  orient : Equiv.Perm (Fin k)

/-- The set of lattice points occupied by a `BrickTile`. -/
def BrickTile.cells {k : ℕ} {d : Fin k → ℕ} (T : BrickTile d) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => Finset.Ico (T.corner i) (T.corner i + d (T.orient i))

/-- A finite collection of `BrickTile`s tiles `Box A` if their cell sets are
pairwise disjoint and their union is `Box A`. -/
def IsTiling {k : ℕ} (A d : Fin k → ℕ) (tiles : List (BrickTile d)) : Prop :=
  (∀ t ∈ tiles, t.cells ⊆ Box A) ∧
  tiles.Pairwise (fun t₁ t₂ => Disjoint t₁.cells t₂.cells) ∧
  ∀ x ∈ Box A, ∃ t ∈ tiles, x ∈ t.cells

end TilingDef

section RootOfUnity

/-- Primitive `m`-th root of unity `exp(2πi / m)`. -/
noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / m)

lemma zeta_pow_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    zeta m ^ n = 1 ↔ m ∣ n := by
  rw [zeta, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (n : ℂ) * (2 * Real.pi * Complex.I / m) = k * (2 * Real.pi * Complex.I) := hk
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h1 : (n : ℂ) / m = k := by
      apply mul_right_cancel₀ hpi
      calc ((n : ℂ) / m) * (2 * Real.pi * Complex.I)
          = (n : ℂ) * (2 * Real.pi * Complex.I / m) := by ring
        _ = k * (2 * Real.pi * Complex.I) := hmul
    have h2 : (n : ℂ) = (k : ℂ) * m := by
      rw [← h1]
      field_simp [hm_c]
    have h3 : (n : ℤ) = k * m := by exact_mod_cast h2
    have h4 : (m : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
    exact Int.natCast_dvd_natCast.mp h4
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast
    field_simp [hm_c]

lemma zeta_ne_one {m : ℕ} (hm : 2 ≤ m) : zeta m ≠ 1 := by
  intro h
  have h1 : zeta m ^ 1 = 1 := by simpa using h
  rw [zeta_pow_eq_one_iff hm 1] at h1
  have : m ≤ 1 := Nat.le_of_dvd (by omega) h1
  omega

lemma sum_zeta_range_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (A : ℕ) :
    (∑ u ∈ Finset.range A, zeta m ^ u) = 0 ↔ m ∣ A := by
  have hne : zeta m - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hm)
  have hgeom : (∑ u ∈ Finset.range A, zeta m ^ u) * (zeta m - 1) = zeta m ^ A - 1 :=
    geom_sum_mul (zeta m) A
  constructor
  · intro hsum
    rw [hsum, zero_mul] at hgeom
    have heq : zeta m ^ A = 1 := sub_eq_zero.mp hgeom.symm
    exact (zeta_pow_eq_one_iff hm A).mp heq
  · intro hdvd
    have heq : zeta m ^ A = 1 := (zeta_pow_eq_one_iff hm A).mpr hdvd
    rw [heq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right hne

lemma sum_zeta_Ico_eq_zero_of_dvd {m : ℕ} (hm : 2 ≤ m) {c d : ℕ} (hd : m ∣ d) :
    (∑ u ∈ Finset.Ico c (c + d), zeta m ^ u) = 0 := by
  have hbij : (∑ u ∈ Finset.Ico c (c + d), zeta m ^ u) =
      zeta m ^ c * ∑ u ∈ Finset.range d, zeta m ^ u := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp [pow_add, ← Finset.mul_sum]
  rw [hbij, (sum_zeta_range_eq_zero_iff hm d).mpr hd, mul_zero]

end RootOfUnity

section HarmonicBrick

private lemma sum_tiles_partition {k : ℕ} {A d : Fin k → ℕ} {tiles : List (BrickTile d)}
    (htil : IsTiling A d tiles) (w : (Fin k → ℕ) → ℂ) :
    (∑ x ∈ Box A, w x) = (tiles.map fun t => ∑ x ∈ t.cells, w x).sum := by
  have hsub := htil.1
  have hpair := htil.2.1
  have hcov := htil.2.2
  have hmem_fold : ∀ (ts : List (BrickTile d)) (x : Fin k → ℕ),
      x ∈ ts.foldr (fun t acc => t.cells ∪ acc) ∅ ↔ ∃ t ∈ ts, x ∈ t.cells := by
    intro ts x
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨t', ht', hxt'⟩)
        · exact ⟨t, Or.inl rfl, h⟩
        · exact ⟨t', Or.inr ht', hxt'⟩
      · rintro ⟨t', rfl | ht', hxt'⟩
        · exact Or.inl hxt'
        · exact Or.inr ⟨t', ht', hxt'⟩
  have hunion : Box A = tiles.foldr (fun t acc => t.cells ∪ acc) ∅ := by
    ext x
    rw [hmem_fold]
    constructor
    · exact hcov x
    · rintro ⟨t, ht, hxt⟩
      exact hsub t ht hxt
  -- Actually, prove by induction on `tiles` for any `S = tiles.foldr (· ∪ ·) ∅` with Pairwise Disjoint
  have hsum_fold : ∀ (ts : List (BrickTile d)),
      ts.Pairwise (fun t₁ t₂ => Disjoint t₁.cells t₂.cells) →
      (∑ x ∈ ts.foldr (fun t acc => t.cells ∪ acc) ∅, w x) =
        (ts.map fun t => ∑ x ∈ t.cells, w x).sum := by
    intro ts hpw
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [List.pairwise_cons] at hpw
      have hdisj : Disjoint t.cells (ts.foldr (fun t' acc => t'.cells ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxt hxacc
        have hxacc' : ∃ t' ∈ ts, x ∈ t'.cells := by
          clear hpw ih hxt
          induction ts with
          | nil => simp at hxacc
          | cons u us ihu =>
            simp only [List.foldr_cons, Finset.mem_union] at hxacc
            rcases hxacc with h | h
            · exact ⟨u, by simp, h⟩
            · obtain ⟨t', ht', hxt'⟩ := ihu h
              exact ⟨t', by simp [ht'], hxt'⟩
        rcases hxacc' with ⟨t', ht', hxt'⟩
        exact Finset.disjoint_left.mp (hpw.1 t' ht') hxt hxt'
      rw [Finset.sum_union hdisj, ih hpw.2]
  rw [hunion]
  exact hsum_fold tiles hpair

/-- Key counting lemma: for any `m ≥ 2` and any tiling of `Box A` (`A i > 0`) by
rotations of brick `d` (`d i > 0`), at least as many dimensions of `A` are divisible
by `m` as dimensions of `d`. -/
theorem card_dvd_box_le {k : ℕ} {A d : Fin k → ℕ} {tiles : List (BrickTile d)}
    (hA : ∀ i, 0 < A i) (htil : IsTiling A d tiles) {m : ℕ} (hm : 2 ≤ m) :
    (Finset.univ.filter (fun j : Fin k => m ∣ d j)).card ≤
    (Finset.univ.filter (fun i : Fin k => m ∣ A i)).card := by
  let I : Finset (Fin k) := Finset.univ.filter (fun i => ¬ (m ∣ A i))
  by_contra hlt
  push Not at hlt
  -- Weight `w x = ∏ i ∈ I, zeta m ^ x i`
  let w : (Fin k → ℕ) → ℂ := fun x => ∏ i ∈ I, zeta m ^ x i
  have hsum_box_ne : (∑ x ∈ Box A, w x) ≠ 0 := by
    let f : Fin k → ℕ → ℂ := fun i u => if i ∈ I then zeta m ^ u else 1
    have hw : ∀ x, w x = ∏ i : Fin k, f i (x i) := by
      intro x
      simp only [w, f, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hw]
    rw [Box, ← Finset.prod_univ_sum]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ I
    · simp only [f, hi, ↓reduceIte]
      intro h0
      rw [sum_zeta_range_eq_zero_iff hm (A i)] at h0
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi h0
    · simp only [f, hi, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_ne_zero]
      exact (hA i).ne'
  have hsum_tile_zero : ∀ t ∈ tiles, (∑ x ∈ t.cells, w x) = 0 := by
    intro t _
    -- By pigeonhole, `∃ i ∈ I, m ∣ d (t.orient i)`
    have hpig : ∃ i ∈ I, m ∣ d (t.orient i) := by
      let S_d := Finset.univ.filter (fun j : Fin k => m ∣ d j)
      let S_d' := S_d.map ⟨t.orient.symm, t.orient.symm.injective⟩
      have hcard_sum : I.card + S_d'.card > k := by
        rw [Finset.card_map]
        dsimp only [S_d]
        have hcomp : I.card + (Finset.univ.filter (fun i : Fin k => m ∣ A i)).card = k := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
            (p := fun i => m ∣ A i)
          simpa [I, add_comm] using this
        omega
      have hinter : (I ∩ S_d').Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hunion_le : (I ∪ S_d').card ≤ k := by
          simpa using Finset.card_le_univ (I ∪ S_d')
        rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty)] at hunion_le
        omega
      rcases hinter with ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      refine ⟨i, hi.1, ?_⟩
      simp only [S_d', S_d, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi.2 with ⟨j, hj, rfl⟩
      simpa using hj
    rcases hpig with ⟨i₀, hi₀, hdvd⟩
    let f : Fin k → ℕ → ℂ := fun i u => if i ∈ I then zeta m ^ u else 1
    have hw : ∀ x, w x = ∏ i : Fin k, f i (x i) := by
      intro x
      simp only [w, f, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hw]
    rw [BrickTile.cells, ← Finset.prod_univ_sum]
    rw [Finset.prod_eq_zero_iff]
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    simp only [f, hi₀, ↓reduceIte]
    exact sum_zeta_Ico_eq_zero_of_dvd hm hdvd
  have hsum_box_zero : (∑ x ∈ Box A, w x) = 0 := by
    rw [sum_tiles_partition htil w]
    have hzero : ∀ s ∈ tiles.map (fun t => ∑ x ∈ t.cells, w x), s = 0 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      exact hsum_tile_zero t ht
    exact List.sum_eq_zero hzero
  exact hsum_box_ne hsum_box_zero

/-- **de Bruijn's Harmonic Brick Theorem**: If a box `A` (`A i > 0`) is tiled by
rotations of a harmonic brick `d` (`0 < d i` and `i ≤ j → d i ∣ d j`), then
there exists a permutation `σ` such that `∀ j, d j ∣ A (σ j)`. -/
theorem debruijn_harmonic_brick {k : ℕ} {A d : Fin k → ℕ} {tiles : List (BrickTile d)}
    (hA : ∀ i, 0 < A i) (hd_pos : ∀ i, 0 < d i)
    (hd_harm : ∀ i j : Fin k, i ≤ j → d i ∣ d j)
    (htil : IsTiling A d tiles) :
    ∃ σ : Equiv.Perm (Fin k), ∀ j : Fin k, d j ∣ A (σ j) := by
  -- For each `n ≤ k`, build an injection `Fin n → Fin k` on the top `n` indices `k - n .. k - 1`
  -- Easier: build a list/partial injection from `k - 1` down to `0` by induction on `m`
  have hbuild : ∀ (m : ℕ), m ≤ k →
      ∃ (used : Finset (Fin k)) (f : ∀ j : Fin k, k - m ≤ j.val → Fin k),
        used.card = m ∧
        (∀ j hj, f j hj ∈ used) ∧
        (∀ j₁ hj₁ j₂ hj₂, f j₁ hj₁ = f j₂ hj₂ → j₁ = j₂) ∧
        (∀ j hj, d j ∣ A (f j hj)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, fun j hj => absurd hj (by omega), rfl, fun j hj => absurd hj (by omega),
        fun j₁ hj₁ => absurd hj₁ (by omega), fun j hj => absurd hj (by omega)⟩
    | succ m ih =>
      intro hmk
      obtain ⟨used, f, hcard, hmem, hinj, hdvd⟩ := ih (by omega)
      let j₀ : Fin k := ⟨k - (m + 1), by omega⟩
      have hcard_lt : used.card < k := by omega
      -- Find `i₀ ∉ used` with `d j₀ ∣ A i₀`
      have hex : ∃ i₀ : Fin k, i₀ ∉ used ∧ d j₀ ∣ A i₀ := by
        by_cases hd1 : d j₀ = 1
        · obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := used) (t := Finset.univ) (by simpa using hcard_lt)
          exact ⟨i₀, hi₀.2, by rw [hd1]; exact one_dvd _⟩
        · have hm2 : 2 ≤ d j₀ := by have := hd_pos j₀; omega
          have hle := card_dvd_box_le hA htil hm2
          have hsub_d : (Finset.univ.filter (fun j : Fin k => j₀ ≤ j)).card ≤
              (Finset.univ.filter (fun j : Fin k => d j₀ ∣ d j)).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hd_harm j₀ j hj
          have hcard_ge : m + 1 ≤ (Finset.univ.filter (fun j : Fin k => j₀ ≤ j)).card := by
            have hbij : (Finset.univ.filter (fun j : Fin k => j₀ ≤ j)) =
                (Finset.Ico (k - (m + 1)) k).attach.map
                  ⟨fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩, by
                    intro x y h
                    exact Subtype.ext (congrArg Fin.val h)⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
              constructor
              · intro hj
                exact ⟨j.val, ⟨hj, j.isLt⟩, Fin.ext rfl⟩
              · rintro ⟨v, ⟨hv1, _⟩, heq⟩
                cases heq
                exact hv1
            rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
            omega
          have hbox_ge : m + 1 ≤ (Finset.univ.filter (fun i : Fin k => d j₀ ∣ A i)).card :=
            le_trans hcard_ge (le_trans hsub_d hle)
          have hlt_used : used.card < (Finset.univ.filter (fun i : Fin k => d j₀ ∣ A i)).card := by
            omega
          obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_used
          rw [Finset.mem_filter] at hi₀
          exact ⟨i₀, hi₀.2, hi₀.1.2⟩
      rcases hex with ⟨i₀, hi₀_not, hi₀_dvd⟩
      refine ⟨insert i₀ used,
        fun j hj => if hj0 : j = j₀ then i₀ else f j (by
          have : j.val ≠ k - (m + 1) := fun h => hj0 (Fin.ext h)
          omega),
        ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi₀_not, hcard]
      · intro j hj
        dsimp only
        split_ifs with hj0
        · exact Finset.mem_insert_self i₀ used
        · exact Finset.mem_insert_of_mem (hmem j _)
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        split_ifs at heq with h1 h2
        · rw [h1, h2]
        · exfalso; exact hi₀_not (heq ▸ hmem j₂ _)
        · exfalso; exact hi₀_not (heq.symm ▸ hmem j₁ _)
        · exact hinj j₁ _ j₂ _ heq
      · intro j hj
        dsimp only
        split_ifs with hj0
        · rw [hj0]; exact hi₀_dvd
        · exact hdvd j _
  obtain ⟨used, f, _, _, hinj, hdvd⟩ := hbuild k (le_refl k)
  let g : Fin k → Fin k := fun j => f j (by simp)
  have hg_inj : Function.Injective g := fun j₁ j₂ h => hinj j₁ _ j₂ _ h
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun j => hdvd j _⟩

end HarmonicBrick

section TwoDim

/-- **2D de Bruijn / Klarner Theorem**: An `A × B` rectangle (`A, B > 0`) can be
tiled by `a × b` bricks (`0 < a`, `a ∣ b`) iff `a ∣ A`, `a ∣ B`, and (`b ∣ A` or `b ∣ B`). -/
theorem debruijn_2d_iff {A B a b : ℕ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    (∃ tiles : List (BrickTile ![a, b]), IsTiling ![A, B] ![a, b] tiles) ↔
      a ∣ A ∧ a ∣ B ∧ (b ∣ A ∨ b ∣ B) := by
  constructor
  · rintro ⟨tiles, htil⟩
    have hA_pos : ∀ i : Fin 2, 0 < ![A, B] i := fun i => by fin_cases i <;> assumption
    have hd_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i => by fin_cases i <;> assumption
    have hd_harm : ∀ i j : Fin 2, i ≤ j → ![a, b] i ∣ ![a, b] j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hσ⟩ := debruijn_harmonic_brick hA_pos hd_pos hd_harm htil
    have h0 := hσ 0
    have h1 := hσ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    match hσ0 : σ 0, hσ1 : σ 1 with
    | 0, 0 =>
      have : (0 : Fin 2) = 1 := σ.injective (hσ0.trans hσ1.symm)
      cases this
    | 0, 1 =>
      rw [hσ0] at h0; rw [hσ1] at h1
      exact ⟨h0, dvd_trans hab h1, Or.inr h1⟩
    | 1, 0 =>
      rw [hσ0] at h0; rw [hσ1] at h1
      exact ⟨dvd_trans hab h1, h0, Or.inl h1⟩
    | 1, 1 =>
      have : (0 : Fin 2) = 1 := σ.injective (hσ0.trans hσ1.symm)
      cases this
  · rintro ⟨haA, haB, hbAB⟩
    -- Helper to construct a grid tiling of `A × B` by `w × h` tiles when `w ∣ A` and `h ∣ B`
    have mk_grid : ∀ (w h : ℕ) (π : Equiv.Perm (Fin 2)),
        ![a, b] (π 0) = w → ![a, b] (π 1) = h → w ∣ A → h ∣ B →
        ∃ tiles : List (BrickTile ![a, b]), IsTiling ![A, B] ![a, b] tiles := by
      rintro w h π hw hh ⟨qA, rfl⟩ ⟨qB, rfl⟩
      let tiles : List (BrickTile ![a, b]) :=
        (List.range qA).flatMap fun r =>
          (List.range qB).map fun c =>
            ⟨![r * w, c * h], π⟩
      refine ⟨tiles, ?_, ?_, ?_⟩
      · intro t ht
        simp only [tiles, List.mem_flatMap, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨r, hr, c, hc, rfl⟩
        intro x hx
        rw [BrickTile.cells, Fintype.mem_piFinset] at hx
        rw [mem_box]
        intro i
        have hx0 := hx 0
        have hx1 := hx 1
        simp only [Finset.mem_Ico, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hw, hh] at hx0 hx1
        rcases (match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [Matrix.cons_val_zero]; nlinarith
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
      · -- Pairwise disjointness
        have hdisj_rc : ∀ {r₁ c₁ r₂ c₂ : ℕ}, (r₁ < r₂ ∨ (r₁ = r₂ ∧ c₁ < c₂)) →
            Disjoint (BrickTile.cells (d := ![a, b]) ⟨![r₁ * w, c₁ * h], π⟩)
              (BrickTile.cells (d := ![a, b]) ⟨![r₂ * w, c₂ * h], π⟩) := by
          intro r₁ c₁ r₂ c₂ hrc
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [BrickTile.cells, Fintype.mem_piFinset] at hx1 hx2
          rcases hrc with hr | ⟨rfl, hc⟩
          · have h1 := hx1 0; have h2 := hx2 0
            simp only [Finset.mem_Ico, Matrix.cons_val_zero, hw] at h1 h2
            have : r₁ * w + w ≤ r₂ * w := by nlinarith
            omega
          · have h1 := hx1 1; have h2 := hx2 1
            simp only [Finset.mem_Ico, Matrix.cons_val_one, Matrix.cons_val_fin_one, hh] at h1 h2
            have : c₁ * h + h ≤ c₂ * h := by nlinarith
            omega
        rw [List.pairwise_flatMap]
        refine ⟨fun r _ => ?_, ?_⟩
        · rw [List.pairwise_map]
          exact List.pairwise_lt_range.imp fun {c₁ c₂} hc => hdisj_rc (Or.inr ⟨rfl, hc⟩)
        · exact List.pairwise_lt_range.imp fun {r₁ r₂} hr t₁ ht₁ t₂ ht₂ => by
            simp only [List.mem_map] at ht₁ ht₂
            rcases ht₁ with ⟨c₁, _, rfl⟩
            rcases ht₂ with ⟨c₂, _, rfl⟩
            exact hdisj_rc (Or.inl hr)
      · -- Coverage
        intro x hx
        rw [mem_box] at hx
        have hx0 := hx 0
        have hx1 := hx 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1
        have hw_pos : 0 < w := by
          rw [← hw]
          rcases (match π 0 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : π 0 = 0 ∨ π 0 = 1) with hπ | hπ <;>
            simp [hπ, ha, hb]
        have hh_pos : 0 < h := by
          rw [← hh]
          rcases (match π 1 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : π 1 = 0 ∨ π 1 = 1) with hπ | hπ <;>
            simp [hπ, ha, hb]
        let r := x 0 / w
        let c := x 1 / h
        have hr : r < qA := Nat.div_lt_of_lt_mul (by linarith)
        have hc : c < qB := Nat.div_lt_of_lt_mul (by linarith)
        refine ⟨⟨![r * w, c * h], π⟩, ?_, ?_⟩
        · simp only [tiles, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨r, hr, c, hc, rfl⟩
        · rw [BrickTile.cells, Fintype.mem_piFinset]
          intro i
          rcases (match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : i = 0 ∨ i = 1) with rfl | rfl
          · simp only [Finset.mem_Ico, Matrix.cons_val_zero, hw]
            have := Nat.div_add_mod (x 0) w
            have := Nat.mod_lt (x 0) hw_pos
            exact ⟨Nat.div_mul_le_self _ _, by dsimp only [r]; nlinarith⟩
          · simp only [Finset.mem_Ico, Matrix.cons_val_one, Matrix.cons_val_fin_one, hh]
            have := Nat.div_add_mod (x 1) h
            have := Nat.mod_lt (x 1) hh_pos
            exact ⟨Nat.div_mul_le_self _ _, by dsimp only [c]; nlinarith⟩
    rcases hbAB with hbA | hbB
    · exact mk_grid b a (Equiv.swap 0 1) rfl rfl hbA haB
    · exact mk_grid a b (Equiv.refl _) rfl rfl haA hbB

/-- **2D Square Tiling Corollary**: An `A × B` rectangle (`A, B > 0`) is tiled by
`a × a` squares (`0 < a`) iff `a ∣ A ∧ a ∣ B`. -/
theorem square_tiling_2d_iff {A B a : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) :
    (∃ tiles : List (BrickTile ![a, a]), IsTiling ![A, B] ![a, a] tiles) ↔
      a ∣ A ∧ a ∣ B := by
  rw [debruijn_2d_iff hA hB ha ha (dvd_refl a)]
  tauto

end TwoDim

end DeBruijnBrick
