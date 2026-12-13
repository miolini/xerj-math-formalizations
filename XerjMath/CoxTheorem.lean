module

public import Mathlib

/-!
# Cox's Theorem

Formalization of Cox's theorem (1946) on the foundations of probability:
1. `product_rule`: Any continuous, strictly increasing, associative plausibility
   conjunction `F : (0, 1] × (0, 1] → (0, 1]` with `F(x, 1) = x` admits a
   continuous, strictly increasing rescaling `w : (0, 1] → (0, 1]` such that
   `w(F(x, y)) = w(x) * w(y)`.
2. `sum_rule`: Any continuous, strictly decreasing involution `S : [0, 1] → [0, 1]`
   (with `S 0 = 1`, `S 1 = 0`, `C¹` on `(0, 1)`) satisfying Cox's compatibility
   equation `x * S(S(y) / x) = y * S(S(x) / y)` for `0 < y, x ≤ 1` with `S(y) ≤ x`
   satisfies `S(x)^r + x^r = 1` for some `r > 0`.
3. `cox_theorem`: Combining both rules yields a rescaling `p = w^r` obeying both
   `p(F(x, y)) = p(x) * p(y)` and `p(S_p(x)) = 1 - p(x)`.
-/

public section

namespace CoxTheorem

section ProductRule

private noncomputable def powF (F : ℝ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => F (powF F x n) x

private lemma powF_mem {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    powF F x n ∈ Set.Ioc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨zero_lt_one, le_rfl⟩
  | succ n ih => exact hF_mem _ ih _ hx

private lemma one_left {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) : F 1 y = y := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hmem : F 1 y ∈ Set.Ioc (0 : ℝ) 1 := hF_mem 1 h1 y hy
  have h_eq : F 1 (F 1 y) = F 1 y := by
    rw [hF_assoc 1 h1 1 h1 y hy, hF_one 1 h1]
  exact (hF_mono_right 1 h1).injOn hmem hy h_eq

private lemma powF_one {F : ℝ → ℝ → ℝ}
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x) (n : ℕ) :
    powF F 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [powF]
      rw [ih]
      exact hF_one 1 ⟨zero_lt_one, le_rfl⟩

private lemma powF_succ_left {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    powF F x (n + 1) = F x (powF F x n) := by
  induction n with
  | zero =>
      dsimp only [powF]
      rw [one_left hF_mem hF_assoc hF_mono_right hF_one hx, hF_one x hx]
  | succ n ih =>
      calc powF F x (n + 2)
          = F (powF F x (n + 1)) x := rfl
        _ = F (F x (powF F x n)) x := by rw [ih]
        _ = F x (F (powF F x n) x) := (hF_assoc x hx (powF F x n) (powF_mem hF_mem hx n) x hx).symm
        _ = F x (powF F x (n + 1)) := rfl

private lemma powF_add {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (m n : ℕ) :
    powF F x (m + n) = F (powF F x m) (powF F x n) := by
  induction n with
  | zero =>
      dsimp only [powF]
      rw [Nat.add_zero, hF_one _ (powF_mem hF_mem hx m)]
  | succ n ih =>
      rw [← Nat.add_assoc]
      calc powF F x (m + n + 1)
          = F (powF F x (m + n)) x := rfl
        _ = F (F (powF F x m) (powF F x n)) x := by rw [ih]
        _ = F (powF F x m) (F (powF F x n) x) :=
            (hF_assoc _ (powF_mem hF_mem hx m) _ (powF_mem hF_mem hx n) _ hx).symm
        _ = F (powF F x m) (powF F x (n + 1)) := rfl

private lemma powF_mul {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (m n : ℕ) :
    powF F (powF F x m) n = powF F x (m * n) := by
  induction n with
  | zero => simp [powF]
  | succ n ih =>
      rw [Nat.mul_succ, powF_add hF_mem hF_assoc hF_one hx (m * n) m]
      dsimp only [powF]
      rw [ih]

private lemma powF_strictMono {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_mono_left : ∀ y ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun x => F x y) (Set.Ioc 0 1))
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x => powF F x n) (Set.Ioc 0 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · intro x hx y hy hxy
        dsimp only [powF]
        rw [one_left hF_mem hF_assoc hF_mono_right hF_one hx,
          one_left hF_mem hF_assoc hF_mono_right hF_one hy]
        exact hxy
      · intro x hx y hy hxy
        dsimp only [powF]
        have h1 : F (powF F x n) x < F (powF F y n) x :=
          hF_mono_left x hx (powF_mem hF_mem hx n) (powF_mem hF_mem hy n) (ih hn' hx hy hxy)
        have h2 : F (powF F y n) x < F (powF F y n) y :=
          hF_mono_right (powF F y n) (powF_mem hF_mem hy n) hx hy hxy
        exact lt_trans h1 h2

private lemma powF_continuousOn {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1))
    (n : ℕ) :
    ContinuousOn (fun x => powF F x n) (Set.Ioc 0 1) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
      dsimp only [powF]
      have hpair : ContinuousOn (fun x => (powF F x n, x)) (Set.Ioc 0 1) :=
        ih.prodMk continuousOn_id
      refine hF_cont.comp hpair fun x hx => ?_
      exact ⟨powF_mem hF_mem hx n, hx⟩

private lemma powF_le_self {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    powF F x n ≤ x := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · dsimp only [powF]
        rw [one_left hF_mem hF_assoc hF_mono_right hF_one hx]
      · calc powF F x (n + 1)
            = F (powF F x n) x := rfl
          _ ≤ F (powF F x n) 1 := by
              rcases eq_or_lt_of_le hx.2 with hx1 | hx1
              · rw [hx1]
              · exact le_of_lt (hF_mono_right _ (powF_mem hF_mem hx n) hx ⟨zero_lt_one, le_rfl⟩ hx1)
          _ = powF F x n := hF_one _ (powF_mem hF_mem hx n)
          _ ≤ x := ih hn'

private lemma powF_strictAnti_nat {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAnti (powF F a) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  dsimp only [powF]
  have ha_mem : a ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self ha
  have hn_mem := powF_mem hF_mem ha_mem n
  calc F (powF F a n) a
      < F (powF F a n) 1 := hF_mono_right _ hn_mem ha_mem ⟨zero_lt_one, le_rfl⟩ ha.2
    _ = powF F a n := hF_one _ hn_mem

private lemma powF_tendsto_zero {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1))
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (powF F a) Filter.atTop (nhds 0) := by
  have hanti : Antitone (powF F a) := (powF_strictAnti_nat hF_mem hF_mono_right hF_one ha).antitone
  have hbdd : BddBelow (Set.range (powF F a)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_lt (powF_mem hF_mem (Set.Ioo_subset_Ioc_self ha) n).1
  have hconv : Filter.Tendsto (powF F a) Filter.atTop (nhds (⨅ n, powF F a n)) :=
    tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, powF F a n
  have hL0 : 0 ≤ L := le_ciInf fun n => le_of_lt (powF_mem hF_mem (Set.Ioo_subset_Ioc_self ha) n).1
  have hL1 : L < 1 := by
    calc L ≤ powF F a 1 := ciInf_le hbdd 1
      _ < powF F a 0 := powF_strictAnti_nat hF_mem hF_mono_right hF_one ha zero_lt_one
      _ = 1 := rfl
  rcases eq_or_lt_of_le hL0 with h0 | hpos
  · rw [h0]; exact hconv
  · exfalso
    have hL_mem : L ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos, le_of_lt hL1⟩
    have ha_mem : a ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self ha
    have hF_lim : Filter.Tendsto (fun n => F (powF F a n) a) Filter.atTop (nhds (F L a)) := by
      have hpair : Filter.Tendsto (fun n => (powF F a n, a)) Filter.atTop (nhds (L, a)) :=
        hconv.prodMk_nhds tendsto_const_nhds
      have hcontAt : ContinuousWithinAt (fun p : ℝ × ℝ => F p.1 p.2)
          (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) (L, a) :=
        hF_cont (L, a) ⟨hL_mem, ha_mem⟩
      exact hcontAt.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpair,
        Filter.Eventually.of_forall fun n => ⟨powF_mem hF_mem ha_mem n, ha_mem⟩⟩)
    have hshift : Filter.Tendsto (fun n => powF F a (n + 1)) Filter.atTop (nhds L) :=
      hconv.comp (Filter.tendsto_add_atTop_nat 1)
    have heq : F L a = L := tendsto_nhds_unique hF_lim hshift
    have hlt : F L a < L := by
      calc F L a < F L 1 := hF_mono_right L hL_mem ha_mem ⟨zero_lt_one, le_rfl⟩ ha.2
        _ = L := hF_one L hL_mem
    exact ne_of_lt hlt heq

private lemma exists_rootF {F : ℝ → ℝ → ℝ}
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1))
    (hF_mono_left : ∀ y ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun x => F x y) (Set.Ioc 0 1))
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃! z, z ∈ Set.Ioc (0 : ℝ) 1 ∧ powF F z n = y := by
  have hy_mem : powF F y n ≤ y := powF_le_self hF_mem hF_mono_right hF_assoc hF_one hy hn
  have h1_mem : powF F 1 n = 1 := powF_one hF_one n
  have hIcc_sub : Set.Icc y 1 ⊆ Set.Ioc 0 1 := fun z hz => ⟨lt_of_lt_of_le hy.1 hz.1, hz.2⟩
  have hcont : ContinuousOn (fun z => powF F z n) (Set.Icc y 1) :=
    (powF_continuousOn hF_mem hF_cont n).mono hIcc_sub
  have hy_in : y ∈ Set.Icc (powF F y n) (powF F 1 n) := ⟨hy_mem, by rw [h1_mem]; exact hy.2⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hy.2 hcont hy_in
  refine ⟨z, ⟨hIcc_sub hz_mem, hz_eq⟩, ?_⟩
  rintro w ⟨hw_mem, hw_eq⟩
  exact (powF_strictMono hF_mem hF_mono_left hF_mono_right hF_assoc hF_one hn).injOn
    hw_mem (hIcc_sub hz_mem) (hw_eq.trans hz_eq.symm)

/-- **Cox's product rule (Aczél's representation on `(0, 1]`)**:
A continuous, strictly increasing, associative operation `F : (0, 1] × (0, 1] → (0, 1]`
with `F(x, 1) = x` admits a continuous strictly increasing rescaling `w : (0, 1] → (0, 1]`
such that `w(1) = 1` and `w(F(x, y)) = w(x) * w(y)`. -/
theorem product_rule (F : ℝ → ℝ → ℝ)
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1))
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_mono_left : ∀ y ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun x => F x y) (Set.Ioc 0 1))
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x) :
    ∃ w : ℝ → ℝ,
      ContinuousOn w (Set.Ioc 0 1) ∧
      StrictMonoOn w (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, w x ∈ Set.Ioc 0 1) ∧
      w 1 = 1 ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, w (F x y) = w x * w y) := by
  let a : ℝ := 1 / 2
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_mem : a ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self ha
  have h2pow_pos : ∀ k : ℕ, 1 ≤ 2 ^ k := fun k => Nat.one_le_pow k 2 (by norm_num)
  let b : ℕ → ℝ := fun k =>
    Classical.choose (exists_rootF hF_mem hF_cont hF_mono_left hF_mono_right hF_assoc hF_one
      ha_mem (h2pow_pos k)).exists
  have hb_mem : ∀ k, b k ∈ Set.Ioc (0 : ℝ) 1 := fun k =>
    (Classical.choose_spec (exists_rootF hF_mem hF_cont hF_mono_left hF_mono_right hF_assoc hF_one
      ha_mem (h2pow_pos k)).exists).1
  have hb_pow : ∀ k, powF F (b k) (2 ^ k) = a := fun k =>
    (Classical.choose_spec (exists_rootF hF_mem hF_cont hF_mono_left hF_mono_right hF_assoc hF_one
      ha_mem (h2pow_pos k)).exists).2
  have hb_lt_one : ∀ k, b k < 1 := by
    intro k
    rcases eq_or_lt_of_le (hb_mem k).2 with hk1 | hk1
    · exfalso
      have := hb_pow k
      rw [hk1, powF_one hF_one] at this
      linarith [ha.2]
    · exact hk1
  have hb_sq : ∀ k, powF F (b (k + 1)) 2 = b k := by
    intro k
    have huniq := exists_rootF hF_mem hF_cont hF_mono_left hF_mono_right hF_assoc hF_one
      ha_mem (h2pow_pos k)
    have hmem2 : powF F (b (k + 1)) 2 ∈ Set.Ioc (0 : ℝ) 1 := powF_mem hF_mem (hb_mem (k + 1)) 2
    have hpow2 : powF F (powF F (b (k + 1)) 2) (2 ^ k) = a := by
      rw [powF_mul hF_mem hF_assoc hF_one (hb_mem (k + 1)) 2 (2 ^ k), mul_comm, ← pow_succ]
      exact hb_pow (k + 1)
    exact (huniq.unique ⟨hmem2, hpow2⟩ ⟨hb_mem k, hb_pow k⟩)
  have hb_strictMono : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [← hb_sq k]
    have hb1 := hb_mem (k + 1)
    have hb1_lt := hb_lt_one (k + 1)
    calc powF F (b (k + 1)) 2
        = F (b (k + 1)) (b (k + 1)) := by
          dsimp only [powF]
          rw [one_left hF_mem hF_assoc hF_mono_right hF_one hb1]
      _ < F (b (k + 1)) 1 := hF_mono_right _ hb1 hb1 ⟨zero_lt_one, le_rfl⟩ hb1_lt
      _ = b (k + 1) := hF_one _ hb1
  have hb_tendsto_one : Filter.Tendsto b Filter.atTop (nhds 1) := by
    have hbdd : BddAbove (Set.range b) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hb_mem k).2⟩
    have hconv : Filter.Tendsto b Filter.atTop (nhds (⨆ k, b k)) :=
      tendsto_atTop_ciSup hb_strictMono.monotone hbdd
    set L := ⨆ k, b k
    have hL_mem : L ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨lt_of_lt_of_le (hb_mem 0).1 (le_ciSup hbdd 0), ciSup_le fun k => (hb_mem k).2⟩
    have hshift : Filter.Tendsto (fun k => b (k + 1)) Filter.atTop (nhds L) :=
      hconv.comp (Filter.tendsto_add_atTop_nat 1)
    have hF_lim : Filter.Tendsto (fun k => F (b (k + 1)) (b (k + 1))) Filter.atTop (nhds (F L L)) := by
      have hpair := hshift.prodMk_nhds hshift
      have hcontAt := hF_cont (L, L) ⟨hL_mem, hL_mem⟩
      exact hcontAt.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpair,
        Filter.Eventually.of_forall fun k => ⟨hb_mem (k + 1), hb_mem (k + 1)⟩⟩)
    have hsq_eq : ∀ k, F (b (k + 1)) (b (k + 1)) = b k := by
      intro k
      rw [← hb_sq k]
      dsimp only [powF]
      rw [one_left hF_mem hF_assoc hF_mono_right hF_one (hb_mem (k + 1))]
    simp_rw [hsq_eq] at hF_lim
    have hFLL : F L L = L := tendsto_nhds_unique hF_lim hconv
    rcases eq_or_lt_of_le hL_mem.2 with h1 | hlt1
    · rw [← h1]; exact hconv
    · exfalso
      have hlt : F L L < L := by
        calc F L L < F L 1 := hF_mono_right L hL_mem hL_mem ⟨zero_lt_one, le_rfl⟩ hlt1
          _ = L := hF_one L hL_mem
      exact ne_of_lt hlt hFLL
  let D : ℕ → ℕ → ℝ := fun k m => powF F (b k) m
  have hD_mem : ∀ k m, D k m ∈ Set.Ioc (0 : ℝ) 1 := fun k m => powF_mem hF_mem (hb_mem k) m
  have hD_add : ∀ k m₁ m₂, D k (m₁ + m₂) = F (D k m₁) (D k m₂) := fun k m₁ m₂ =>
    powF_add hF_mem hF_assoc hF_one (hb_mem k) m₁ m₂
  have hD_refine : ∀ k j m, D (k + j) (2 ^ j * m) = D k m := by
    intro k j m
    induction j generalizing m with
    | zero => simp [D]
    | succ j ih =>
        dsimp only [D]
        rw [pow_succ', mul_assoc, ← powF_mul hF_mem hF_assoc hF_one (hb_mem (k + (j + 1))) 2 (2 ^ j * m)]
        have hstep : powF F (b (k + (j + 1))) 2 = b (k + j) := by
          rw [← Nat.add_assoc]; exact hb_sq (k + j)
        rw [hstep]
        exact ih m
  have hD_strictAnti : ∀ k, StrictAnti (D k) := by
    intro k
    exact powF_strictAnti_nat hF_mem hF_mono_right hF_one ⟨(hb_mem k).1, hb_lt_one k⟩
  have hD_mono_cross : ∀ (k₁ m₁ k₂ m₂ : ℕ),
      (m₁ : ℝ) / 2 ^ k₁ ≤ (m₂ : ℝ) / 2 ^ k₂ → D k₂ m₂ ≤ D k₁ m₁ := by
    intro k₁ m₁ k₂ m₂ hle
    have hpow_le : m₁ * 2 ^ k₂ ≤ m₂ * 2 ^ k₁ := by
      have h1 : (0 : ℝ) < 2 ^ k₁ := by positivity
      have h2 : (0 : ℝ) < 2 ^ k₂ := by positivity
      have hreal : ((m₁ * 2 ^ k₂ : ℕ) : ℝ) ≤ (m₂ * 2 ^ k₁ : ℕ) := by
        push_cast
        exact (div_le_div_iff₀ h1 h2).mp hle
      exact_mod_cast hreal
    rw [← hD_refine k₁ k₂ m₁, ← hD_refine k₂ k₁ m₂, Nat.add_comm k₂ k₁]
    rw [mul_comm (2 ^ k₂) m₁, mul_comm (2 ^ k₁) m₂]
    exact (hD_strictAnti (k₁ + k₂)).antitone hpow_le
  have hD_strictAnti_cross : ∀ (k₁ m₁ k₂ m₂ : ℕ),
      (m₁ : ℝ) / 2 ^ k₁ < (m₂ : ℝ) / 2 ^ k₂ → D k₂ m₂ < D k₁ m₁ := by
    intro k₁ m₁ k₂ m₂ hlt
    have hpow_lt : m₁ * 2 ^ k₂ < m₂ * 2 ^ k₁ := by
      have h1 : (0 : ℝ) < 2 ^ k₁ := by positivity
      have h2 : (0 : ℝ) < 2 ^ k₂ := by positivity
      have hreal : ((m₁ * 2 ^ k₂ : ℕ) : ℝ) < (m₂ * 2 ^ k₁ : ℕ) := by
        push_cast
        exact (div_lt_div_iff₀ h1 h2).mp hlt
      exact_mod_cast hreal
    rw [← hD_refine k₁ k₂ m₁, ← hD_refine k₂ k₁ m₂, Nat.add_comm k₂ k₁]
    rw [mul_comm (2 ^ k₂) m₁, mul_comm (2 ^ k₁) m₂]
    exact hD_strictAnti (k₁ + k₂) hpow_lt
  let S_set : ℝ → Set ℝ := fun x =>
    { q : ℝ | ∃ m k : ℕ, q = (m : ℝ) / 2 ^ k ∧ D k m ≤ x }
  let L : ℝ → ℝ := fun x => sInf (S_set x)
  have hS_nonempty : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (S_set x).Nonempty := by
    intro x hx
    have ht := powF_tendsto_zero hF_mem hF_cont hF_mono_right hF_one ha
    obtain ⟨N, hN_all⟩ := Metric.tendsto_atTop.mp ht x hx.1
    have hN : powF F a N < x := by
      have := hN_all N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (powF_mem hF_mem ha_mem N).1] at this
      exact this
    refine ⟨(N : ℝ) / 2 ^ 0, N, 0, rfl, ?_⟩
    have hD0 : D 0 N = powF F a N := by
      dsimp only [D]
      have hb0 : b 0 = a := by simpa [powF, one_left hF_mem hF_assoc hF_mono_right hF_one (hb_mem 0)] using hb_pow 0
      rw [hb0]
    rw [hD0]
    exact le_of_lt hN
  have hS_bdd : ∀ x, BddBelow (S_set x) := by
    intro x
    refine ⟨0, ?_⟩
    rintro q ⟨m, k, rfl, _⟩
    positivity
  have hL_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ L x := by
    intro x hx
    refine le_csInf (hS_nonempty x hx) ?_
    rintro q ⟨m, k, rfl, _⟩
    positivity
  have hL_one : L 1 = 0 := by
    refine le_antisymm ?_ (hL_nonneg 1 ⟨zero_lt_one, le_rfl⟩)
    refine csInf_le (hS_bdd 1) ⟨0, 0, by simp, ?_⟩
    dsimp only [D, powF]
    exact le_rfl
  have hL_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < L x := by
    intro x hx
    obtain ⟨k, hk_all⟩ := Metric.tendsto_atTop.mp hb_tendsto_one (1 - x) (sub_pos.mpr hx.2)
    have hk : x < b k := by
      have := hk_all k le_rfl
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have hle : (1 : ℝ) / 2 ^ k ≤ L x := by
      refine le_csInf (hS_nonempty x (Set.Ioo_subset_Ioc_self hx)) ?_
      rintro q ⟨m, j, rfl, hD_le⟩
      by_contra! hlt
      have hD_lt : D k 1 < D j m := hD_strictAnti_cross j m k 1 (by simpa using hlt)
      have hDk1 : D k 1 = b k := by
        dsimp only [D, powF]
        exact one_left hF_mem hF_assoc hF_mono_right hF_one (hb_mem k)
      rw [hDk1] at hD_lt
      linarith
    exact lt_of_lt_of_le (by positivity) hle
  have hL_add : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      L (F x y) = L x + L y := by
    intro x hx y hy
    have hFxy := hF_mem x hx y hy
    have hle_sum : L (F x y) ≤ L x + L y := by
      have h_pair : ∀ q₁ ∈ S_set x, ∀ q₂ ∈ S_set y, L (F x y) ≤ q₁ + q₂ := by
        rintro q₁ ⟨m₁, k₁, rfl, hD₁⟩ q₂ ⟨m₂, k₂, rfl, hD₂⟩
        let k := max k₁ k₂
        let m₁' := m₁ * 2 ^ (k - k₁)
        let m₂' := m₂ * 2 ^ (k - k₂)
        have hk₁ : k₁ + (k - k₁) = k := Nat.add_sub_cancel' (le_max_left _ _)
        have hk₂ : k₂ + (k - k₂) = k := Nat.add_sub_cancel' (le_max_right _ _)
        have hD₁' : D k m₁' ≤ x := by
          have := hD_refine k₁ (k - k₁) m₁
          rw [hk₁, mul_comm (2 ^ (k - k₁)) m₁] at this
          rw [this]; exact hD₁
        have hD₂' : D k m₂' ≤ y := by
          have := hD_refine k₂ (k - k₂) m₂
          rw [hk₂, mul_comm (2 ^ (k - k₂)) m₂] at this
          rw [this]; exact hD₂
        have hF_le : D k (m₁' + m₂') ≤ F x y := by
          rw [hD_add]
          have h1 : F (D k m₁') (D k m₂') ≤ F x (D k m₂') := by
            rcases eq_or_lt_of_le hD₁' with heq | hlt
            · rw [heq]
            · exact le_of_lt (hF_mono_left _ (hD_mem k m₂') (hD_mem k m₁') hx hlt)
          have h2 : F x (D k m₂') ≤ F x y := by
            rcases eq_or_lt_of_le hD₂' with heq | hlt
            · rw [heq]
            · exact le_of_lt (hF_mono_right x hx (hD_mem k m₂') hy hlt)
          exact le_trans h1 h2
        have hq_eq : ((m₁' + m₂' : ℕ) : ℝ) / 2 ^ k = (m₁ : ℝ) / 2 ^ k₁ + (m₂ : ℝ) / 2 ^ k₂ := by
          push_cast [m₁', m₂']
          have hpow1 : (2 : ℝ) ^ k = 2 ^ k₁ * 2 ^ (k - k₁) := by rw [← pow_add, hk₁]
          have hpow2 : (2 : ℝ) ^ k = 2 ^ k₂ * 2 ^ (k - k₂) := by rw [← pow_add, hk₂]
          have h2k₁ : (2 : ℝ) ^ k₁ ≠ 0 := by positivity
          have h2k₁' : (2 : ℝ) ^ (k - k₁) ≠ 0 := by positivity
          have h2k₂ : (2 : ℝ) ^ k₂ ≠ 0 := by positivity
          have h2k₂' : (2 : ℝ) ^ (k - k₂) ≠ 0 := by positivity
          rw [add_div]
          congr 1
          · rw [hpow1, mul_div_mul_right _ _ h2k₁']
          · rw [hpow2, mul_div_mul_right _ _ h2k₂']
        rw [← hq_eq]
        exact csInf_le (hS_bdd (F x y)) ⟨m₁' + m₂', k, rfl, hF_le⟩
      have h1 : ∀ q₂ ∈ S_set y, L (F x y) - q₂ ≤ L x := by
        intro q₂ hq₂
        refine le_csInf (hS_nonempty x hx) ?_
        intro q₁ hq₁
        linarith [h_pair q₁ hq₁ q₂ hq₂]
      have h2 : ∀ q₂ ∈ S_set y, L (F x y) - L x ≤ q₂ := by
        intro q₂ hq₂
        linarith [h1 q₂ hq₂]
      linarith [le_csInf (hS_nonempty y hy) h2]
    have hge_sum : L x + L y ≤ L (F x y) := by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · rw [one_left hF_mem hF_assoc hF_mono_right hF_one hy, hL_one, zero_add]
      rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
      · rw [hF_one x hx, hL_one, add_zero]
      have hLx_pos : 0 < L x := hL_pos x ⟨hx.1, hx_lt⟩
      have hLy_pos : 0 < L y := hL_pos y ⟨hy.1, hy_lt⟩
      refine le_csInf (hS_nonempty (F x y) hFxy) ?_
      rintro q ⟨m, k, rfl, hD_le⟩
      by_contra! hlt
      have hδ : 0 < L x + L y - (m : ℝ) / 2 ^ k := sub_pos.mpr hlt
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (2 : ℝ) / 2 ^ j < L x + L y - (m : ℝ) / 2 ^ k := by
        obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / (L x + L y - (m : ℝ) / 2 ^ k)) one_lt_two
        refine ⟨j, ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ] at hj
        linarith
      let P₁ : ℕ → Prop := fun n => L x ≤ ((n + 1 : ℕ) : ℝ) / 2 ^ j
      have hP₁_ex : ∃ n : ℕ, P₁ n := by
        obtain ⟨n, hn⟩ := exists_nat_gt (L x * 2 ^ j)
        refine ⟨n, ?_⟩
        dsimp only [P₁]
        rw [le_div_iff₀ (by positivity)]
        push_cast
        linarith
      let m₁ := Nat.find hP₁_ex
      have hm₁_ub : L x ≤ ((m₁ + 1 : ℕ) : ℝ) / 2 ^ j := Nat.find_spec hP₁_ex
      have hm₁_lb : (m₁ : ℝ) / 2 ^ j < L x := by
        rcases Nat.eq_zero_or_pos m₁ with hm₁0 | hm₁_pos
        · rw [hm₁0]; simpa using hLx_pos
        · have hnot := Nat.find_min hP₁_ex (Nat.sub_lt hm₁_pos Nat.one_pos)
          dsimp only [P₁] at hnot
          push Not at hnot
          rwa [Nat.sub_add_cancel hm₁_pos] at hnot
      let P₂ : ℕ → Prop := fun n => L y ≤ ((n + 1 : ℕ) : ℝ) / 2 ^ j
      have hP₂_ex : ∃ n : ℕ, P₂ n := by
        obtain ⟨n, hn⟩ := exists_nat_gt (L y * 2 ^ j)
        refine ⟨n, ?_⟩
        dsimp only [P₂]
        rw [le_div_iff₀ (by positivity)]
        push_cast
        linarith
      let m₂ := Nat.find hP₂_ex
      have hm₂_ub : L y ≤ ((m₂ + 1 : ℕ) : ℝ) / 2 ^ j := Nat.find_spec hP₂_ex
      have hm₂_lb : (m₂ : ℝ) / 2 ^ j < L y := by
        rcases Nat.eq_zero_or_pos m₂ with hm₂0 | hm₂_pos
        · rw [hm₂0]; simpa using hLy_pos
        · have hnot := Nat.find_min hP₂_ex (Nat.sub_lt hm₂_pos Nat.one_pos)
          dsimp only [P₂] at hnot
          push Not at hnot
          rwa [Nat.sub_add_cancel hm₂_pos] at hnot
      have hx_lt_D : x < D j m₁ := by
        by_contra! hle
        have := csInf_le (hS_bdd x) ⟨m₁, j, rfl, hle⟩
        linarith
      have hy_lt_D : y < D j m₂ := by
        by_contra! hle
        have := csInf_le (hS_bdd y) ⟨m₂, j, rfl, hle⟩
        linarith
      have hq_lt_sum : (m : ℝ) / 2 ^ k < ((m₁ + m₂ : ℕ) : ℝ) / 2 ^ j := by
        push_cast
        have hsum_ub : L x + L y ≤ ((m₁ : ℝ) + (m₂ : ℝ) + 2) / 2 ^ j := by
          push_cast at hm₁_ub hm₂_ub
          linarith [add_le_add hm₁_ub hm₂_ub, show (((m₁ : ℝ) + 1) / 2 ^ j + ((m₂ : ℝ) + 1) / 2 ^ j = ((m₁ : ℝ) + (m₂ : ℝ) + 2) / 2 ^ j) by ring]
        linarith [show ((m₁ : ℝ) + (m₂ : ℝ) + 2) / 2 ^ j - 2 / 2 ^ j = ((m₁ : ℝ) + (m₂ : ℝ)) / 2 ^ j by ring]
      have hD_lt_D : D j (m₁ + m₂) < D k m := hD_strictAnti_cross k m j (m₁ + m₂) hq_lt_sum
      have hF_lt_D : F x y < D j (m₁ + m₂) := by
        rw [hD_add]
        have h1 : F x y < F (D j m₁) y := hF_mono_left y hy hx (hD_mem j m₁) hx_lt_D
        have h2 : F (D j m₁) y < F (D j m₁) (D j m₂) :=
          hF_mono_right (D j m₁) (hD_mem j m₁) hy (hD_mem j m₂) hy_lt_D
        exact lt_trans h1 h2
      linarith
    exact le_antisymm hle_sum hge_sum
  have hL_strictAnti : StrictAntiOn L (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [hL_one]; exact hL_pos x ⟨hx.1, hxy⟩
    · have hF_lt : F x y ≤ x := by
        rcases eq_or_lt_of_le hx.2 with hx1 | hx1
        · rw [hx1, one_left hF_mem hF_assoc hF_mono_right hF_one hy]; exact le_of_lt hy1
        · exact le_of_lt (lt_of_lt_of_le (hF_mono_right x hx hy ⟨zero_lt_one, le_rfl⟩ hy1) (le_of_eq (hF_one x hx)))
      have hF_x_lt : F x y < x := by
        calc F x y < F x 1 := hF_mono_right x hx hy ⟨zero_lt_one, le_rfl⟩ hy1
          _ = x := hF_one x hx
      have h1_eq : F 1 y = y := one_left hF_mem hF_assoc hF_mono_right hF_one hy
      have hIcc_sub : Set.Icc x 1 ⊆ Set.Ioc 0 1 := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, hz.2⟩
      have hcont_z : ContinuousOn (fun z => F z y) (Set.Icc x 1) := by
        refine hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ?_
        exact ⟨hIcc_sub hz, hy⟩
      have hx_in : x ∈ Set.Icc (F x y) (F 1 y) := ⟨le_of_lt hF_x_lt, by rw [h1_eq]; exact le_of_lt hxy⟩
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hx.2 hcont_z hx_in
      have hz_lt1 : z < 1 := by
        rcases eq_or_lt_of_le hz_mem.2 with rfl | hz1
        · dsimp only at hz_eq; rw [h1_eq] at hz_eq; linarith
        · exact hz1
      have hz_pos : 0 < L z := hL_pos z ⟨lt_of_lt_of_le hx.1 hz_mem.1, hz_lt1⟩
      have hLz_add : L x = L z + L y := by
        rw [← hz_eq]
        exact hL_add z (hIcc_sub hz_mem) y hy
      linarith
  have hL_cont : ContinuousOn L (Set.Ioc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / 2 ^ k < ε := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) one_lt_two
      refine ⟨k, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hk
      linarith
    have hLk : L (b k) = 1 / 2 ^ k := by
      refine le_antisymm ?_ ?_
      · refine csInf_le (hS_bdd (b k)) ⟨1, k, by simp, ?_⟩
        dsimp only [D, powF]
        rw [one_left hF_mem hF_assoc hF_mono_right hF_one (hb_mem k)]
      · refine le_csInf (hS_nonempty (b k) (hb_mem k)) ?_
        rintro q ⟨m, j, rfl, hD_le⟩
        by_contra! hlt
        have hD_lt : D k 1 < D j m := hD_strictAnti_cross j m k 1 (by simpa using hlt)
        have hDk1 : D k 1 = b k := by
          dsimp only [D, powF]
          exact one_left hF_mem hF_assoc hF_mono_right hF_one (hb_mem k)
        rw [hDk1] at hD_lt
        linarith
    have hF_lt : F x (b k) < x := by
      calc F x (b k) < F x 1 := hF_mono_right x hx (hb_mem k) ⟨zero_lt_one, le_rfl⟩ (hb_lt_one k)
        _ = x := hF_one x hx
    have hcont_left : ContinuousWithinAt (fun y => F y (b k)) (Set.Ioc 0 1) x := by
      have hcont_on : ContinuousOn (fun y => F y (b k)) (Set.Ioc 0 1) :=
        hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hb_mem k⟩
      exact hcont_on x hx
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont_left (x - F x (b k)) (sub_pos.mpr hF_lt)
    refine ⟨min δ₁ (x - F x (b k)), lt_min hδ₁_pos (sub_pos.mpr hF_lt), fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total y x with hyx | hxy
    · have hF_lt_y : F x (b k) < y := by
        linarith [abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))]
      have hLy_ge : L x ≤ L y := by
        rcases eq_or_lt_of_le hyx with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hL_strictAnti hy hx hlt)
      have hLy_lt : L y < L (F x (b k)) := hL_strictAnti (hF_mem x hx (b k) (hb_mem k)) hy hF_lt_y
      rw [hL_add x hx (b k) (hb_mem k), hLk] at hLy_lt
      rw [abs_lt]
      constructor <;> linarith
    · have hdist1 : dist y x < δ₁ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
      have hFy_dist := hδ₁ hy hdist1
      rw [Real.dist_eq] at hFy_dist
      have hFy_lt_x : F y (b k) < x := by
        linarith [(abs_lt.mp hFy_dist).2]
      have hLy_le : L y ≤ L x := by
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hL_strictAnti hx hy hlt)
      have hLx_lt : L x < L (F y (b k)) := hL_strictAnti (hF_mem y hy (b k) (hb_mem k)) hx hFy_lt_x
      rw [hL_add y hy (b k) (hb_mem k), hLk] at hLx_lt
      rw [abs_lt]
      constructor <;> linarith
  let w : ℝ → ℝ := fun x => Real.exp (-L x)
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.continuous_exp.comp_continuousOn hL_cont.neg
  · intro x hx y hy hxy
    exact Real.exp_strictMono (neg_lt_neg (hL_strictAnti hx hy hxy))
  · intro x hx
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hL_nonneg x hx)
  · dsimp only [w]
    rw [hL_one, neg_zero, Real.exp_zero]
  · intro x hx y hy
    dsimp only [w]
    rw [hL_add x hx y hy, neg_add, Real.exp_add]

end ProductRule

section SumRule

/-- **Cox's sum rule (negation equation)**:
If `S : [0, 1] → [0, 1]` is a continuous strictly decreasing involution (`S 0 = 1`, `S 1 = 0`,
`C¹` on `(0, 1)`) satisfying Cox's compatibility equation `x * S(S(y) / x) = y * S(S(x) / y)`
for `x, y ∈ (0, 1]` with `S(y) ≤ x`, then there exists `r > 0` such that `S(x)^r + x^r = 1`
for all `x ∈ [0, 1]`. -/
theorem sum_rule (S : ℝ → ℝ)
    (hS_cont : ContinuousOn S (Set.Icc 0 1))
    (hS_c1 : ContDiffOn ℝ 1 S (Set.Ioo 0 1))
    (hS_anti : StrictAntiOn S (Set.Icc 0 1))
    (hS_inv : ∀ x ∈ Set.Icc (0 : ℝ) 1, S (S x) = x)
    (hS_zero : S 0 = 1) (hS_one : S 1 = 0)
    (hS_compat : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      S y ≤ x → x * S (S y / x) = y * S (S x / y)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, (S x) ^ r + x ^ r = 1 := by
  have hS_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, S x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    have h1 : S 1 < S x := hS_anti (Set.Ioo_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2
    have h0 : S x < S 0 := hS_anti ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hx) hx.1
    rw [hS_one] at h1
    rw [hS_zero] at h0
    exact ⟨h1, h0⟩
  let f : ℝ → ℝ := fun u => -Real.log (S (Real.exp (-u)))
  have hf_pos : ∀ {u : ℝ}, 0 < u → 0 < f u := by
    intro u hu
    have hexp : Real.exp (-u) ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    have hS_in := hS_Ioo _ hexp
    dsimp only [f]
    exact neg_pos.mpr (Real.log_neg hS_in.1 hS_in.2)
  have hf_inv : ∀ {u : ℝ}, 0 < u → f (f u) = u := by
    intro u hu
    have hexp : Real.exp (-u) ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    have hS_in := hS_Ioo _ hexp
    dsimp only [f]
    rw [neg_neg, Real.exp_log hS_in.1, hS_inv _ (Set.Ioo_subset_Icc_self hexp), Real.log_exp, neg_neg]
  have hf_anti : StrictAntiOn f (Set.Ioi 0) := by
    intro u hu v hv huv
    have hexp_u : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (Real.exp_pos _), le_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))⟩
    have hexp_v : Real.exp (-v) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (Real.exp_pos _), le_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv))⟩
    have hS_u := hS_Ioo _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    have hS_v := hS_Ioo _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)⟩
    have hexp_lt : Real.exp (-v) < Real.exp (-u) := Real.exp_strictMono (neg_lt_neg huv)
    have hS_lt : S (Real.exp (-u)) < S (Real.exp (-v)) := hS_anti hexp_v hexp_u hexp_lt
    dsimp only [f]
    exact neg_lt_neg (Real.log_lt_log hS_u.1 hS_lt)
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) :=
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun u : ℝ => S (Real.exp (-u))) (Set.Ioi 0) := by
      refine hS_c1.comp h1 fun u hu => ?_
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    have h3 : ContDiffOn ℝ 1 (fun u : ℝ => Real.log (S (Real.exp (-u)))) (Set.Ioi 0) := by
      refine ContDiffOn.log h2 fun u hu => ?_
      have hexp : Real.exp (-u) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
      exact ne_of_gt (hS_Ioo _ hexp).1
    exact h3.neg
  have hf_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt f (deriv f u) u := by
    intro u hu
    have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c1.differentiableOn one_ne_zero
    exact (hdiff u hu).differentiableAt (Ioi_mem_nhds hu) |>.hasDerivAt
  have hf_deriv_cont : ContinuousOn (deriv f) (Set.Ioi 0) := by
    exact (hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
  have hf_deriv_neg : ∀ {u : ℝ}, 0 < u → deriv f u < 0 := by
    intro u hu
    have hchain : HasDerivAt (fun t => f (f t)) (deriv f (f u) * deriv f u) u :=
      (hf_deriv (hf_pos hu)).comp u (hf_deriv hu)
    have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have heq_on : (fun t => f (f t)) =ᶠ[nhds u] (fun t => t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact hf_inv ht
    have hmul1 : deriv f (f u) * deriv f u = 1 :=
      (hchain.congr_of_eventuallyEq heq_on.symm).unique hid
    have hne : deriv f u ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [mul_comm]; exact hmul1)
    have hle : deriv f u ≤ 0 := by
      refine le_of_tendsto (hf_deriv hu).tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < u + t := add_pos hu ht
      have hft : f (u + t) < f u := hf_anti hu ht_pos (lt_add_of_pos_right u ht)
      simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr (le_of_lt hft))
    exact lt_of_le_of_ne hle hne
  -- Functional equation for f: a + f b = f (a + b) + f (f a - f (a + b))
  have hf_eq : ∀ {a b : ℝ}, 0 < a → 0 < b →
      a + f b = f (a + b) + f (f a - f (a + b)) := by
    intro a b ha hb
    have hab : 0 < a + b := add_pos ha hb
    let x := Real.exp (-a)
    let y := Real.exp (-f (a + b))
    have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)⟩
    have hy_in : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hf_pos hab))⟩
    have hSy_eq : S y = Real.exp (-(a + b)) := by
      have := hf_inv hab
      dsimp only [f] at this
      have hpos : 0 < S y := (hS_Ioo y hy_in).1
      have hlog : Real.log (S y) = -(a + b) := by linarith
      rw [← Real.exp_log hpos, hlog]
    have hSx_eq : S x = Real.exp (-f a) := by
      have hpos : 0 < S x := (hS_Ioo x hx_in).1
      rw [← Real.exp_log hpos]
      congr 1
      dsimp only [f, x]
      rw [neg_neg]
    have hSy_le_x : S y ≤ x := by
      rw [hSy_eq]
      exact le_of_lt (Real.exp_strictMono (by linarith))
    have hcompat := hS_compat x (Set.Ioo_subset_Ioc_self hx_in) y (Set.Ioo_subset_Ioc_self hy_in) hSy_le_x
    have hSy_div_x : S y / x = Real.exp (-b) := by
      rw [hSy_eq, ← Real.exp_sub]
      congr 1; ring
    have hdiff_pos : 0 < f a - f (a + b) := sub_pos.mpr (hf_anti ha hab (by linarith))
    have hSx_div_y : S x / y = Real.exp (-(f a - f (a + b))) := by
      rw [hSx_eq, ← Real.exp_sub]
      congr 1; ring
    have hS1 : S (S y / x) = Real.exp (-f b) := by
      rw [hSy_div_x]
      have hpos : 0 < S (Real.exp (-b)) := (hS_Ioo _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)⟩).1
      rw [← Real.exp_log hpos]
      congr 1
      dsimp only [f]
      rw [neg_neg]
    have hS2 : S (S x / y) = Real.exp (-f (f a - f (a + b))) := by
      rw [hSx_div_y]
      have hpos : 0 < S (Real.exp (-(f a - f (a + b)))) :=
        (hS_Ioo _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hdiff_pos)⟩).1
      rw [← Real.exp_log hpos]
      congr 1
      dsimp only [f]
      rw [neg_neg]
    rw [hS1, hS2] at hcompat
    have hexp_eq : Real.exp (-(a + f b)) = Real.exp (-(f (a + b) + f (f a - f (a + b)))) := by
      rw [neg_add, Real.exp_add, neg_add, Real.exp_add]
      exact hcompat
    linarith [Real.exp_injective hexp_eq]
  -- Differentiate hf_eq wrt b and wrt a to get multiplicative equation for φ(u) = 1 - 1 / deriv f u
  let φ : ℝ → ℝ := fun u => 1 - 1 / deriv f u
  have hφ_gt_one : ∀ {u : ℝ}, 0 < u → 1 < φ u := by
    intro u hu
    have hd := hf_deriv_neg hu
    have hdiv : 1 / deriv f u < 0 := one_div_neg.mpr hd
    dsimp only [φ]; linarith
  have hφ_mul : ∀ {a b : ℝ}, 0 < a → 0 < b → φ (a + b) = φ a * φ b := by
    intro a b ha hb
    have hab : 0 < a + b := add_pos ha hb
    have hdiff_pos : 0 < f a - f (a + b) := sub_pos.mpr (hf_anti ha hab (by linarith))
    -- Differentiate wrt b at fixed a
    have hderiv_b : deriv f b = deriv f (a + b) * (1 - deriv f (f a - f (a + b))) := by
      have hL : HasDerivAt (fun s => a + f s) (deriv f b) b :=
        (hf_deriv hb).const_add a
      have hadd_b : HasDerivAt (fun s => a + s) 1 b :=
        (hasDerivAt_id b).const_add a
      have hf_ab : HasDerivAt (fun s => f (a + s)) (deriv f (a + b)) b := by
        convert (hf_deriv hab).comp b hadd_b using 1
        · rfl
        · ring
      have hsub_b : HasDerivAt (fun s => f a - f (a + s)) (-deriv f (a + b)) b :=
        hf_ab.const_sub (f a)
      have hf_comp_b : HasDerivAt (fun s => f (f a - f (a + s)))
          (deriv f (f a - f (a + b)) * (-deriv f (a + b))) b := by
        convert (hf_deriv hdiff_pos).comp b hsub_b using 1; rfl
      have hR := hf_ab.add hf_comp_b
      have heq_b : (fun s => a + f s) =ᶠ[nhds b] (fun s => f (a + s) + f (f a - f (a + s))) := by
        filter_upwards [Ioi_mem_nhds hb] with s hs
        exact hf_eq ha hs
      have huniq := (hL.congr_of_eventuallyEq heq_b.symm).unique hR
      linarith
    -- Differentiate wrt a at fixed b
    have hderiv_a : 1 = deriv f (a + b) + deriv f (f a - f (a + b)) * (deriv f a - deriv f (a + b)) := by
      have hL : HasDerivAt (fun s => s + f b) 1 a :=
        (hasDerivAt_id a).add_const (f b)
      have hadd_a : HasDerivAt (fun s => s + b) 1 a :=
        (hasDerivAt_id a).add_const b
      have hf_ab : HasDerivAt (fun s => f (s + b)) (deriv f (a + b)) a := by
        convert (hf_deriv hab).comp a hadd_a using 1
        · rfl
        · ring
      have hsub_a : HasDerivAt (fun s => f s - f (s + b)) (deriv f a - deriv f (a + b)) a :=
        (hf_deriv ha).sub hf_ab
      have hf_comp_a : HasDerivAt (fun s => f (f s - f (s + b)))
          (deriv f (f a - f (a + b)) * (deriv f a - deriv f (a + b))) a := by
        convert (hf_deriv hdiff_pos).comp a hsub_a using 1; rfl
      have hR := hf_ab.add hf_comp_a
      have heq_a : (fun s => s + f b) =ᶠ[nhds a] (fun s => f (s + b) + f (f s - f (s + b))) := by
        filter_upwards [Ioi_mem_nhds ha] with s hs
        exact hf_eq hs hb
      exact (hL.congr_of_eventuallyEq heq_a.symm).unique hR
    have hfa_ne : deriv f a ≠ 0 := ne_of_lt (hf_deriv_neg ha)
    have hfb_ne : deriv f b ≠ 0 := ne_of_lt (hf_deriv_neg hb)
    have hfab_ne : deriv f (a + b) ≠ 0 := ne_of_lt (hf_deriv_neg hab)
    have h_elim : deriv f (f a - f (a + b)) = 1 - deriv f b / deriv f (a + b) := by
      field_simp [hfab_ne] at hderiv_b ⊢
      linarith
    rw [h_elim] at hderiv_a
    dsimp only [φ]
    field_simp [hfa_ne, hfb_ne, hfab_ne] at hderiv_a ⊢
    linarith
  let r : ℝ := Real.log (φ 1)
  have hr_pos : 0 < r := Real.log_pos (hφ_gt_one zero_lt_one)
  have hφ_nat : ∀ n : ℕ, 1 ≤ n → φ n = Real.exp (r * n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn'
        · simp [r, Real.exp_log (lt_trans zero_lt_one (hφ_gt_one zero_lt_one))]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
          push_cast
          rw [hφ_mul hn_pos zero_lt_one, ih hn', mul_add, mul_one, Real.exp_add,
            Real.exp_log (lt_trans zero_lt_one (hφ_gt_one zero_lt_one))]
  have hφ_rat : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → φ ((p : ℝ) / q) = Real.exp (r * ((p : ℝ) / q)) := by
    intro p q hp hq
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hpow_eq : (φ ((p : ℝ) / q)) ^ q = (Real.exp (r * ((p : ℝ) / q))) ^ q := by
      have hmul_pow : ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 < x → φ (k * x) = (φ x) ^ k := by
        intro k hk x hx
        induction k with
        | zero => omega
        | succ k ihk =>
            rcases Nat.eq_zero_or_pos k with rfl | hk'
            · simp
            · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk'
              push_cast
              rw [add_mul, one_mul, hφ_mul (mul_pos hk_pos hx) hx, ihk hk', pow_succ]
      rw [← hmul_pow q hq ((p : ℝ) / q) (div_pos hp_pos hq_pos)]
      have hqx : (q : ℝ) * ((p : ℝ) / q) = p := mul_div_cancel₀ _ (ne_of_gt hq_pos)
      rw [hqx, hφ_nat p hp, ← Real.exp_natCast_mul]
      congr 1
      field_simp [ne_of_gt hq_pos]
    have h1 : 0 ≤ φ ((p : ℝ) / q) := le_of_lt (lt_trans zero_lt_one (hφ_gt_one (div_pos hp_pos hq_pos)))
    have h2 : 0 ≤ Real.exp (r * ((p : ℝ) / q)) := le_of_lt (Real.exp_pos _)
    exact (pow_left_inj₀ h1 h2 (by omega)).mp hpow_eq
  have hφ_eq : ∀ {u : ℝ}, 0 < u → φ u = Real.exp (r * u) := by
    intro u hu
    have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
      refine continuousOn_const.sub (continuousOn_const.div hf_deriv_cont fun v hv => ?_)
      exact ne_of_lt (hf_deriv_neg hv)
    have hexp_cont : ContinuousOn (fun v => Real.exp (r * v)) (Set.Ioi 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    -- Use sequence (⌈n * u⌉₊ / n) → u
    have hseq_lim : Filter.Tendsto (fun n : ℕ => ((Nat.ceil (n * u) : ℝ) / n)) Filter.atTop (nhds u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨max N 1, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hN_lt : (1 : ℝ) / ε < n := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have hceil_lb : (n : ℝ) * u ≤ Nat.ceil ((n : ℝ) * u) := Nat.le_ceil _
      have hceil_ub : (Nat.ceil ((n : ℝ) * u) : ℝ) < (n : ℝ) * u + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hn_pos) (le_of_lt hu))
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : u ≤ (Nat.ceil ((n : ℝ) * u) : ℝ) / n := by
          rw [le_div_iff₀ hn_pos]; linarith
        linarith
      · have : (Nat.ceil ((n : ℝ) * u) : ℝ) / n < u + 1 / n := by
          rw [div_lt_iff₀ hn_pos, add_mul, one_div_mul_cancel (ne_of_gt hn_pos), mul_comm u (n : ℝ)]
          exact hceil_ub
        have h1n : (1 : ℝ) / n < ε := by
          rw [div_lt_iff₀ hn_pos]
          rw [div_lt_iff₀ hε] at hN_lt
          linarith
        linarith
    have hL : Filter.Tendsto (fun n : ℕ => φ ((Nat.ceil (n * u) : ℝ) / n)) Filter.atTop (nhds (φ u)) := by
      refine (hφ_cont u hu).tendsto.comp ?_
      rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hu)]
      exact hseq_lim
    have hR : Filter.Tendsto (fun n : ℕ => Real.exp (r * ((Nat.ceil (n * u) : ℝ) / n)))
        Filter.atTop (nhds (Real.exp (r * u))) := by
      refine (hexp_cont u hu).tendsto.comp ?_
      rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hu)]
      exact hseq_lim
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        φ ((Nat.ceil (n * u) : ℝ) / n) = Real.exp (r * ((Nat.ceil (n * u) : ℝ) / n)) := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hp : 1 ≤ Nat.ceil ((n : ℝ) * u) := Nat.ceil_pos.mpr (mul_pos hn_pos hu)
      exact hφ_rat (Nat.ceil ((n : ℝ) * u)) n hp hn
    exact tendsto_nhds_unique (hL.congr' hev) hR
  -- Solve for f' and integrate
  let g : ℝ → ℝ := fun u => -(1 / r) * Real.log (1 - Real.exp (-r * u))
  have hf_deriv_eq_g : ∀ {u : ℝ}, 0 < u → HasDerivAt (fun t => f t - g t) 0 u := by
    intro u hu
    have h1m_pos : 0 < 1 - Real.exp (-r * u) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith
    have hexp_d : HasDerivAt (fun t => 1 - Real.exp (-r * t)) (r * Real.exp (-r * u)) u := by
      have hneg : HasDerivAt (fun t => -r * t) (-r) u := by
        simpa using (hasDerivAt_id u).const_mul (-r)
      have he := (Real.hasDerivAt_exp (-r * u)).comp u hneg
      exact ((hasDerivAt_const u (1 : ℝ)).sub he).congr_deriv (by ring)
    have hlog_d : HasDerivAt (fun t => Real.log (1 - Real.exp (-r * t)))
        ((r * Real.exp (-r * u)) / (1 - Real.exp (-r * u))) u :=
      hexp_d.log (ne_of_gt h1m_pos)
    have hg_d : HasDerivAt g (-(Real.exp (-r * u) / (1 - Real.exp (-r * u)))) u := by
      convert hlog_d.const_mul (-(1 / r)) using 1
      field_simp [ne_of_gt hr_pos]
    have hφu := hφ_eq hu
    have hf_d_eq : deriv f u = -(Real.exp (-r * u) / (1 - Real.exp (-r * u))) := by
      dsimp only [φ] at hφu
      have hru_ne : 1 - Real.exp (r * u) ≠ 0 := by
        have : 1 < Real.exp (r * u) := Real.one_lt_exp_iff.mpr (mul_pos hr_pos hu)
        linarith
      have hd_eq : deriv f u = 1 / (1 - Real.exp (r * u)) := by
        have hfa_ne : deriv f u ≠ 0 := ne_of_lt (hf_deriv_neg hu)
        field_simp [hfa_ne] at hφu
        rw [eq_div_iff hru_ne]
        linarith
      rw [hd_eq]
      have h_exp_prod : Real.exp (r * u) * Real.exp (-r * u) = 1 := by
        rw [← Real.exp_add, show r * u + -r * u = 0 by ring, Real.exp_zero]
      have h1m_ne : 1 - Real.exp (-r * u) ≠ 0 := ne_of_gt h1m_pos
      rw [← neg_div, div_eq_div_iff hru_ne h1m_ne]
      linear_combination -h_exp_prod
    convert (hf_deriv hu).sub hg_d using 1
    rw [hf_d_eq, sub_self]
  have hfg_const : ∀ {u v : ℝ}, 0 < u → 0 < v → f u - g u = f v - g v := by
    have h_lt : ∀ {a b : ℝ}, 0 < a → a < b → f a - g a = f b - g b := by
      intro a b ha hab
      have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le ha ht.1
      have hcont : ContinuousOn (fun t => f t - g t) (Set.Icc a b) := fun t ht =>
        (hf_deriv_eq_g (hsub ht)).continuousAt.continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => f s - g s) 0 t := fun t ht =>
        hf_deriv_eq_g (hsub (Set.Ioo_subset_Icc_self ht))
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => f s - g s) (fun _ => 0) hab hcont hderiv
      have hsub0 : (f b - g b) - (f a - g a) = 0 := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
        rw [← div_mul_cancel₀ ((f b - g b) - (f a - g a)) hne, ← hc, zero_mul]
      linarith
    intro u v hu hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact h_lt hu huv
    · rfl
    · exact (h_lt hv hvu).symm
  have hf_lim_zero : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hexp_lim : Filter.Tendsto (fun u : ℝ => Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hS_lim : Filter.Tendsto (fun u : ℝ => S (Real.exp (-u))) Filter.atTop (nhds (S 0)) := by
      have hcontAt : ContinuousWithinAt S (Set.Icc 0 1) 0 := hS_cont 0 ⟨le_rfl, zero_le_one⟩
      refine hcontAt.tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.mpr ⟨hexp_lim, by
        rw [Filter.eventually_atTop]
        refine ⟨0, fun u hu => ?_⟩
        exact ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩⟩
    rw [hS_zero] at hS_lim
    have hlog_lim : Filter.Tendsto (fun u : ℝ => Real.log (S (Real.exp (-u)))) Filter.atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hS_lim
    rw [Real.log_one] at hlog_lim
    simpa [f] using hlog_lim.neg
  have hg_lim_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hexp_lim : Filter.Tendsto (fun u : ℝ => 1 - Real.exp (-r * u)) Filter.atTop (nhds (1 - 0)) := by
      have hru : Filter.Tendsto (fun u : ℝ => -r * u) Filter.atTop Filter.atBot :=
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr_pos))
      exact tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hru)
    rw [sub_zero] at hexp_lim
    have hlog_lim : Filter.Tendsto (fun u : ℝ => Real.log (1 - Real.exp (-r * u))) Filter.atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_lim
    rw [Real.log_one] at hlog_lim
    simpa [g] using hlog_lim.const_mul (-(1 / r))
  have hf_eq_g : ∀ {u : ℝ}, 0 < u → f u = g u := by
    intro u hu
    have hconst_lim : Filter.Tendsto (fun v => f v - g v) Filter.atTop (nhds (0 - 0)) :=
      hf_lim_zero.sub hg_lim_zero
    rw [sub_zero] at hconst_lim
    have hev : ∀ᶠ v in Filter.atTop, f v - g v = f u - g u := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun v hv => hfg_const (lt_of_lt_of_le zero_lt_one hv) hu⟩
    have heq0 : f u - g u = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun v h => h.symm)) hconst_lim
    linarith
  refine ⟨r, hr_pos, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [hS_zero, Real.one_rpow, Real.zero_rpow (ne_of_gt hr_pos), add_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [hS_one, Real.zero_rpow (ne_of_gt hr_pos), Real.one_rpow, zero_add]
  let u : ℝ := -Real.log x
  have hu : 0 < u := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hx_eq : x = Real.exp (-u) := by dsimp only [u]; rw [neg_neg, Real.exp_log hx0]
  have hfg := hf_eq_g hu
  dsimp only [f, g] at hfg
  have hS_pos : 0 < S x := (hS_Ioo x ⟨hx0, hx1⟩).1
  have h1m_pos : 0 < 1 - Real.exp (-r * u) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have hlog_eq : Real.log (S x) = (1 / r) * Real.log (1 - Real.exp (-r * u)) := by
    rw [← hx_eq] at hfg; linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h_rlog : r * Real.log (S x) = Real.log (1 - Real.exp (-r * u)) := by
    rw [hlog_eq, ← mul_assoc, mul_one_div_cancel hr_ne, one_mul]
  have h_rpow_S : (S x) ^ r = 1 - Real.exp (-r * u) := by
    rw [Real.rpow_def_of_pos hS_pos, mul_comm (Real.log (S x)) r, h_rlog, Real.exp_log h1m_pos]
  have h_rpow_x : x ^ r = Real.exp (-r * u) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    dsimp only [u]
    ring
  rw [h_rpow_S, h_rpow_x, sub_add_cancel]

end SumRule

section CoxCombined

/-- **Cox's theorem**: Given a continuous strictly increasing associative conjunction
`F : (0, 1] × (0, 1] → (0, 1]` with `F(x, 1) = x`, and a continuous strictly decreasing
involution `S : [0, 1] → [0, 1]` (`S 0 = 1`, `S 1 = 0`, `C¹` on `(0, 1)`) satisfying Cox's
compatibility equation on `[0, 1]`, there exists a continuous strictly increasing
rescaling `w : (0, 1] → (0, 1]` and an exponent `r > 0` such that `p(x) := (w x)^r`
satisfies the product rule `p(F(x, y)) = p(x) * p(y)` and `S(u)^r + u^r = 1` on `[0, 1]`. -/
theorem cox_theorem (F : ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (hF_mem : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, F x y ∈ Set.Ioc (0 : ℝ) 1)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1))
    (hF_assoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      F x (F y z) = F (F x y) z)
    (hF_mono_left : ∀ y ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun x => F x y) (Set.Ioc 0 1))
    (hF_mono_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, StrictMonoOn (fun y => F x y) (Set.Ioc 0 1))
    (hF_one : ∀ x ∈ Set.Ioc (0 : ℝ) 1, F x 1 = x)
    (hS_cont : ContinuousOn S (Set.Icc 0 1))
    (hS_c1 : ContDiffOn ℝ 1 S (Set.Ioo 0 1))
    (hS_anti : StrictAntiOn S (Set.Icc 0 1))
    (hS_inv : ∀ x ∈ Set.Icc (0 : ℝ) 1, S (S x) = x)
    (hS_zero : S 0 = 1) (hS_one : S 1 = 0)
    (hS_compat : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      S y ≤ x → x * S (S y / x) = y * S (S x / y)) :
    ∃ (p : ℝ → ℝ) (r : ℝ),
      0 < r ∧
      ContinuousOn p (Set.Ioc 0 1) ∧
      StrictMonoOn p (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, p x ∈ Set.Ioc 0 1) ∧
      p 1 = 1 ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, p (F x y) = p x * p y) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, (S u) ^ r + u ^ r = 1) := by
  obtain ⟨w, hw_cont, hw_mono, hw_mem, hw_one, hw_mul⟩ :=
    product_rule F hF_mem hF_cont hF_assoc hF_mono_left hF_mono_right hF_one
  obtain ⟨r, hr_pos, hr_sum⟩ :=
    sum_rule S hS_cont hS_c1 hS_anti hS_inv hS_zero hS_one hS_compat
  let p : ℝ → ℝ := fun x => (w x) ^ r
  refine ⟨p, r, hr_pos, ?_, ?_, ?_, ?_, ?_, hr_sum⟩
  · refine ContinuousOn.rpow_const hw_cont fun x hx => ?_
    exact Or.inl (ne_of_gt (hw_mem x hx).1)
  · intro x hx y hy hxy
    exact Real.rpow_lt_rpow (le_of_lt (hw_mem x hx).1) (hw_mono hx hy hxy) hr_pos
  · intro x hx
    refine ⟨Real.rpow_pos_of_pos (hw_mem x hx).1 r, ?_⟩
    exact Real.rpow_le_one (le_of_lt (hw_mem x hx).1) (hw_mem x hx).2 (le_of_lt hr_pos)
  · dsimp only [p]
    rw [hw_one, Real.one_rpow]
  · intro x hx y hy
    dsimp only [p]
    rw [hw_mul x hx y hy, Real.mul_rpow (le_of_lt (hw_mem x hx).1) (le_of_lt (hw_mem y hy).1)]

end CoxCombined

end CoxTheorem

