module

public import Mathlib

/-!
# The Banach-Mazur Universality Theorem

Every separable real normed space `E` embeds linearly and isometrically into `C([0, 1], ℝ)`:
1. Evaluation `x ↦ (φ ↦ φ x)` embeds `E` linearly and isometrically into `C(B_{E^*}, ℝ)` by
   Hahn-Banach, where `B_{E^*}` is the closed unit ball of `WeakDual ℝ E` (compact by
   Banach-Alaoglu).
2. When `E` is separable, `B_{E^*}` embeds into `ℕ → [-1, 1]`, and a continuous retraction of
   nonempty closed subsets of Cantor space `ℕ → Bool` produces a continuous surjection
   `ℕ → Bool ↠ B_{E^*}`, giving `E →ₗᵢ[ℝ] C(ℕ → Bool, ℝ)`.
3. The middle-thirds Cantor embedding `ℕ → Bool ↪ [0, 1]` identifies `ℕ → Bool` with a closed
   subset `C ⊆ [0, 1]` containing `0` and `1`, and piecewise linear interpolation across the
   complementary gaps extends `C(C, ℝ)` linearly and isometrically to `C([0, 1], ℝ)`.
-/

@[expose]
public section

namespace BanachMazur

open scoped Topology

/-! ### Stage 1: Isometric embedding into `C(B_{E^*}, ℝ)` -/

/-- The closed unit ball in the weak-* dual `WeakDual ℝ E`. -/
noncomputable def dualBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (WeakDual ℝ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1

lemma dualBall_compact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsCompact (dualBall E) :=
  WeakDual.isCompact_closedBall 0 1

instance instCompactSpaceDualBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompactSpace (dualBall E) :=
  isCompact_iff_compactSpace.mp (dualBall_compact E)

instance instNonemptyDualBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Nonempty (dualBall E) :=
  ⟨⟨0, by simp [dualBall]⟩⟩

/-- Evaluation map from `E` into `C(dualBall E, ℝ)` as a linear isometry. -/
noncomputable def evalToDualBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] C(dualBall E, ℝ) where
  toFun x :=
    { toFun := fun φ => φ.1 x
      continuous_toFun := WeakDual.continuous_eval continuous_subtypeVal x }
  map_add' x y := by
    ext φ
    simp
  map_smul' c x := by
    ext φ
    simp
  norm_map' x := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg x)]
      intro φ
      have hφ : ‖WeakDual.toStrongDual φ.1‖ ≤ 1 := by
        simpa [dualBall, Metric.mem_closedBall, dist_zero_right] using φ.2
      calc
        ‖φ.1 x‖ = ‖(WeakDual.toStrongDual φ.1) x‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual φ.1‖ * ‖x‖ := (WeakDual.toStrongDual φ.1).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' ℝ x
      let φ : dualBall E := ⟨g.toWeakDual, by
        simpa [dualBall, Metric.mem_closedBall, dist_zero_right, g.toStrongDual_toWeakDual]
          using hg_norm⟩
      have h_le := ContinuousMap.norm_coe_le_norm
        ({ toFun := fun ψ : dualBall E => ψ.1 x
           continuous_toFun := WeakDual.continuous_eval continuous_subtypeVal x } :
          C(dualBall E, ℝ)) φ
      simpa [φ, hgx, abs_of_nonneg (norm_nonneg x)] using h_le

/-! ### Stage 2: Continuous surjection `ℕ → Bool ↠ [-1, 1]` and `ℕ → Bool ↠ dualBall E` -/

private lemma summable_half_pow : Summable fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) := by
  have h : Summable fun n : ℕ => ((2 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left (2 : ℝ)⁻¹

private lemma tsum_half_pow : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
  have hs : Summable fun n : ℕ => ((2 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h2 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ)⁻¹ * ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n := by
    rw [← hs.tsum_mul_left (2 : ℝ)⁻¹]
    congr 1
    ext n
    rw [pow_succ']
  rw [h2, h]
  norm_num

private noncomputable def binaryReal (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0

private lemma summable_binaryReal (b : ℕ → Bool) :
    Summable fun n : ℕ => if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) ?_ summable_half_pow
  intro n
  split_ifs
  · exact le_rfl
  · positivity

private lemma binaryReal_nonneg (b : ℕ → Bool) : 0 ≤ binaryReal b :=
  tsum_nonneg fun n => by split_ifs <;> positivity

private lemma binaryReal_le_one (b : ℕ → Bool) : binaryReal b ≤ 1 := by
  calc
    binaryReal b ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) :=
      (summable_binaryReal b).tsum_le_tsum
        (fun n => by split_ifs; exact le_rfl; positivity) summable_half_pow
    _ = 1 := tsum_half_pow

private lemma continuous_binaryReal : Continuous binaryReal := by
  refine continuous_tsum (f := fun n (b : ℕ → Bool) => if b n then (2 : ℝ)⁻¹ ^ (n + 1) else 0)
    (fun n => (continuous_of_discreteTopology (f := fun x : Bool =>
      if x then (2 : ℝ)⁻¹ ^ (n + 1) else 0)).comp (continuous_apply n))
    summable_half_pow (fun n b => ?_)
  split_ifs
  · exact (abs_of_nonneg (by positivity)).le
  · simp only [norm_zero]
    positivity

private lemma binaryReal_surjOn : Set.Icc (0 : ℝ) 1 ⊆ Set.range binaryReal := by
  intro y hy
  let greedy : ℕ → Bool × ℝ := fun n =>
    Nat.rec
      (if (2 : ℝ)⁻¹ ≤ y then (true, y - (2 : ℝ)⁻¹) else (false, y))
      (fun k ih =>
        if (2 : ℝ)⁻¹ ^ (k + 2) ≤ ih.2 then (true, ih.2 - (2 : ℝ)⁻¹ ^ (k + 2))
        else (false, ih.2))
      n
  have h_inv : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n + 1), if (greedy i).1 then (2 : ℝ)⁻¹ ^ (i + 1) else 0) + (greedy n).2 = y ∧
      0 ≤ (greedy n).2 ∧ (greedy n).2 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h0 : greedy 0 =
          if (2 : ℝ)⁻¹ ≤ y then (true, y - (2 : ℝ)⁻¹) else (false, y) := rfl
      rw [Finset.range_one, Finset.sum_singleton, pow_one, h0]
      by_cases h : (2 : ℝ)⁻¹ ≤ y
      · simp only [h, ↓reduceIte]
        exact ⟨by ring, sub_nonneg.mpr h, by linarith [hy.2]⟩
      · simp only [h, ↓reduceIte]
        exact ⟨by simp, hy.1, le_of_not_ge h⟩
    | succ k ih =>
      rcases ih with ⟨hsum, h0, hle⟩
      have h_step : greedy (k + 1) =
          if (2 : ℝ)⁻¹ ^ (k + 2) ≤ (greedy k).2 then (true, (greedy k).2 - (2 : ℝ)⁻¹ ^ (k + 2))
          else (false, (greedy k).2) := rfl
      rw [Finset.sum_range_succ, h_step]
      by_cases h : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (greedy k).2
      · simp only [h, ↓reduceIte]
        have hp : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) := by
          rw [pow_succ']
          ring
        exact ⟨by rw [← hsum]; ring, sub_nonneg.mpr h, by linarith⟩
      · simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero]
        exact ⟨hsum, h0, le_of_not_ge h⟩
  let b : ℕ → Bool := fun n => (greedy n).1
  refine ⟨b, ?_⟩
  have h_lim : Filter.Tendsto
      (fun n => ∑ i ∈ Finset.range (n + 1), if b i then (2 : ℝ)⁻¹ ^ (i + 1) else 0)
      Filter.atTop (𝓝 (binaryReal b)) := by
    have ht := (summable_binaryReal b).hasSum.tendsto_sum_nat
    exact ht.comp (Filter.tendsto_add_atTop_nat 1)
  have h_rem : Filter.Tendsto (fun n => (greedy n).2) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (summable_half_pow.tendsto_atTop_zero) (fun n => (h_inv n).2.1) (fun n => (h_inv n).2.2)
  have h_sum : Filter.Tendsto
      (fun n => (∑ i ∈ Finset.range (n + 1), if b i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) + (greedy n).2)
      Filter.atTop (𝓝 (binaryReal b + 0)) := h_lim.add h_rem
  have h_eq : (fun n => (∑ i ∈ Finset.range (n + 1), if b i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) + (greedy n).2) =
      fun _ => y := funext fun n => (h_inv n).1
  rw [h_eq, add_zero] at h_sum
  exact (tendsto_const_nhds_iff.mp h_sum).symm

private noncomputable def cantorToIcc (b : ℕ → Bool) : Set.Icc (-1 : ℝ) 1 :=
  ⟨-1 + 2 * binaryReal b, by linarith [binaryReal_nonneg b, binaryReal_le_one b],
    by linarith [binaryReal_nonneg b, binaryReal_le_one b]⟩

private lemma continuous_cantorToIcc : Continuous cantorToIcc :=
  (continuous_const.add (continuous_const.mul continuous_binaryReal)).subtype_mk _

private lemma surjective_cantorToIcc : Function.Surjective cantorToIcc := by
  rintro ⟨y, hy1, hy2⟩
  have hy' : (y + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨b, hb⟩ := binaryReal_surjOn hy'
  refine ⟨b, Subtype.ext ?_⟩
  change -1 + 2 * binaryReal b = y
  rw [hb]
  ring

private noncomputable def cantorToCube (b : ℕ → Bool) : ℕ → Set.Icc (-1 : ℝ) 1 :=
  fun i => cantorToIcc (fun j => b (Nat.pair i j))

private lemma continuous_cantorToCube : Continuous cantorToCube := by
  refine continuous_pi fun i => continuous_cantorToIcc.comp ?_
  exact continuous_pi fun j => continuous_apply (Nat.pair i j)

private lemma surjective_cantorToCube : Function.Surjective cantorToCube := by
  intro f
  choose g hg using fun i => surjective_cantorToIcc (f i)
  refine ⟨fun k => g (Nat.unpair k).1 (Nat.unpair k).2, ?_⟩
  ext i
  change (cantorToIcc (fun j => g (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2)).1 = (f i).1
  have h_eq : (fun j => g (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2) = g i := by
    ext j
    simp [Nat.unpair_pair]
  rw [h_eq, hg i]

/-- Every nonempty closed subset `C` of `ℕ → Bool` is a continuous image of `ℕ → Bool`. -/
lemma closed_subset_cantor_retract {C : Set (ℕ → Bool)} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) :
    ∃ r : (ℕ → Bool) → C, Continuous r ∧ Function.Surjective r := by
  classical
  have h_cyl_open : ∀ (x : ℕ → Bool) (n : ℕ), IsOpen {y : ℕ → Bool | ∀ i < n, y i = x i} := by
    intro x n
    have h_eq : {y : ℕ → Bool | ∀ i < n, y i = x i} = ⋂ i : Fin n, (fun y : ℕ → Bool => y i) ⁻¹' {x i} := by
      ext y
      simp [Fin.forall_iff]
    rw [h_eq]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.1)
  have h_not_mem_prefix : ∀ x ∉ C, ∃ n : ℕ, ∀ y ∈ C, ∃ i < n, y i ≠ x i := by
    intro x hx
    have hx_nhds : Cᶜ ∈ 𝓝 x := hC_closed.isOpen_compl.mem_nhds hx
    rw [nhds_pi, Filter.mem_pi] at hx_nhds
    obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hx_nhds
    let n : ℕ := (hI_fin.toFinset.sup id) + 1
    refine ⟨n, fun y hyC => ?_⟩
    by_contra h_agree
    push Not at h_agree
    have hy_mem : y ∈ Set.pi (I : Set ℕ) t := by
      intro i hi
      have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hi))
      rw [h_agree i hi_lt]
      exact mem_of_mem_nhds (ht_nhds i)
    exact ht_sub hy_mem hyC
  let prefixLen (x : ℕ → Bool) : ℕ :=
    if hx : x ∈ C then 0 else Nat.find (h_not_mem_prefix x hx)
  have h_prefix_pos : ∀ x ∉ C, 0 < prefixLen x := by
    intro x hx
    simp only [prefixLen, hx, ↓reduceDIte]
    by_contra h0
    have h_zero : Nat.find (h_not_mem_prefix x hx) = 0 := Nat.eq_zero_of_not_pos h0
    have hspec := Nat.find_spec (h_not_mem_prefix x hx)
    rw [h_zero] at hspec
    obtain ⟨y, hyC⟩ := hC_ne
    obtain ⟨i, hi, _⟩ := hspec y hyC
    exact Nat.not_lt_zero i hi
  let prefList (n : ℕ) (x : ℕ → Bool) : List Bool := List.ofFn fun i : Fin n => x i.1
  have h_prefList_eq : ∀ {n : ℕ} {x y : ℕ → Bool},
      (∀ i < n, y i = x i) → prefList n y = prefList n x := by
    intro n x y hxy
    simp only [prefList]
    congr 1
    ext i
    exact hxy i.1 i.2
  have h_pref_exists : ∀ (l : List Bool), (∃ y ∈ C, prefList l.length y = l) →
      {y : ℕ → Bool // y ∈ C ∧ prefList l.length y = l} :=
    fun l hl => ⟨Classical.choose hl, Classical.choose_spec hl⟩
  have h_prefix_prev_list : ∀ x (hx : x ∉ C),
      ∃ y ∈ C, prefList (prefixLen x - 1) y = prefList (prefixLen x - 1) x := by
    intro x hx
    have hlt : prefixLen x - 1 < Nat.find (h_not_mem_prefix x hx) := by
      have := h_prefix_pos x hx
      simp only [prefixLen, hx, ↓reduceDIte] at this ⊢
      omega
    have hnot := Nat.find_min (h_not_mem_prefix x hx) hlt
    push Not at hnot
    obtain ⟨y, hyC, hy_eq⟩ := hnot
    refine ⟨y, hyC, h_prefList_eq fun i hi => hy_eq i ?_⟩
    simpa [prefixLen, hx, ↓reduceDIte] using hi
  let rFun (x : ℕ → Bool) : C :=
    if hx : x ∈ C then ⟨x, hx⟩
    else
      let l := prefList (prefixLen x - 1) x
      let hl : ∃ y ∈ C, prefList l.length y = l := by
        simpa [l, prefList, List.length_ofFn] using h_prefix_prev_list x hx
      ⟨(h_pref_exists l hl).1, (h_pref_exists l hl).2.1⟩
  refine ⟨rFun, ?_, ?_⟩
  · rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ C
    · rw [ContinuousAt]
      have hr_x : (Subtype.val ∘ rFun) x = x := by simp [rFun, hx]
      rw [hr_x, tendsto_pi_nhds]
      intro N
      rw [Filter.tendsto_iff_eventually]
      intro U hU
      have h_nbhd : {y : ℕ → Bool | ∀ i < N + 1, y i = x i} ∈ 𝓝 x :=
        (h_cyl_open x (N + 1)).mem_nhds fun i _ => rfl
      refine Filter.mem_of_superset h_nbhd fun y hy => ?_
      have hyN : (rFun y : ℕ → Bool) N = x N := by
        by_cases hyC : y ∈ C
        · simp [rFun, hyC, hy N (Nat.lt_succ_self N)]
        · have h_spec := Nat.find_spec (h_not_mem_prefix y hyC)
          obtain ⟨i, hi_lt, hi_ne⟩ := h_spec x hx
          have hi_ge : N + 1 ≤ i := by
            by_contra hi_lt'
            exact hi_ne (hy i (Nat.lt_of_not_le hi_lt')).symm
          have hN_lt : N < prefixLen y - 1 := by
            simp only [prefixLen, hyC, ↓reduceDIte]
            omega
          let l := prefList (prefixLen y - 1) y
          have hl : ∃ z ∈ C, prefList l.length z = l := by
            simpa [l, prefList, List.length_ofFn] using h_prefix_prev_list y hyC
          have hr_eq : (rFun y : ℕ → Bool) = (h_pref_exists l hl).1 := by
            simp [rFun, hyC, l]
          have h_pref_match := (h_pref_exists l hl).2.2
          have h_get : (h_pref_exists l hl).1 N = y N := by
            have h_len : l.length = prefixLen y - 1 := by simp [l, prefList]
            have h_elem := congrArg (fun lst : List Bool => lst[N]?) h_pref_match
            dsimp only [l] at h_elem
            simp only [prefList, List.length_ofFn, List.getElem?_ofFn, hN_lt, ↓reduceDIte] at h_elem
            exact Option.some.inj h_elem
          rw [hr_eq, h_get]
          exact hy N (Nat.lt_succ_self N)
      change U ((rFun y : ℕ → Bool) N)
      rw [hyN]
      exact mem_of_mem_nhds hU
    · have h_nbhd : {y : ℕ → Bool | ∀ i < prefixLen x, y i = x i} ∈ 𝓝 x :=
        (h_cyl_open x (prefixLen x)).mem_nhds fun i _ => rfl
      have h_const : ∀ y ∈ {y : ℕ → Bool | ∀ i < prefixLen x, y i = x i},
          (Subtype.val ∘ rFun) y = (Subtype.val ∘ rFun) x := by
        intro y hy
        have hyC : y ∉ C := by
          intro hy_in
          obtain ⟨i, hi_lt, hi_ne⟩ := Nat.find_spec (h_not_mem_prefix x hx) y hy_in
          have hi_lt' : i < prefixLen x := by
            simpa only [prefixLen, hx, ↓reduceDIte] using hi_lt
          exact hi_ne (hy i hi_lt')
        have hlen_eq : prefixLen y = prefixLen x := by
          have hpy : prefixLen y = Nat.find (h_not_mem_prefix y hyC) := by
            simp only [prefixLen, hyC, ↓reduceDIte]
          have hpx : prefixLen x = Nat.find (h_not_mem_prefix x hx) := by
            simp only [prefixLen, hx, ↓reduceDIte]
          rw [hpy, hpx]
          apply le_antisymm
          · refine Nat.find_min' _ fun z hzC => ?_
            obtain ⟨i, hi_lt, hi_ne⟩ := Nat.find_spec (h_not_mem_prefix x hx) z hzC
            exact ⟨i, hi_lt, by rwa [hy i (by rwa [hpx])]⟩
          · by_contra hlt
            push Not at hlt
            have hnot := Nat.find_min (h_not_mem_prefix x hx) hlt
            push Not at hnot
            obtain ⟨z, hzC, hz_eq⟩ := hnot
            obtain ⟨i, hi_lt, hi_ne⟩ := Nat.find_spec (h_not_mem_prefix y hyC) z hzC
            have hi_px : i < prefixLen x := by
              rw [hpx]
              exact lt_trans hi_lt hlt
            exact hi_ne ((hz_eq i hi_lt).trans (hy i hi_px).symm)
        have h_list_eq : prefList (prefixLen y - 1) y = prefList (prefixLen x - 1) x := by
          rw [hlen_eq]
          refine h_prefList_eq fun i hi => hy i (lt_of_lt_of_le hi (Nat.sub_le _ _))
        have h_val : ∀ (l₁ l₂ : List Bool) h₁ h₂, l₁ = l₂ →
            (h_pref_exists l₁ h₁).1 = (h_pref_exists l₂ h₂).1 := by
          rintro l₁ l₂ h₁ h₂ rfl
          rfl
        change (rFun y : ℕ → Bool) = (rFun x : ℕ → Bool)
        simp only [rFun, hyC, hx, ↓reduceDIte]
        exact h_val _ _ _ _ h_list_eq
      exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem h_nbhd fun y hy => (h_const y hy).symm)
  · intro ⟨x, hx⟩
    exact ⟨x, Subtype.ext (by simp [rFun, hx])⟩

/-- Continuous surjection from `ℕ → Bool` onto `dualBall E` for separable `E`. -/
lemma dualBall_continuous_surj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ q : (ℕ → Bool) → dualBall E, Continuous q ∧ Function.Surjective q := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨d, hd_range⟩ := hD_count.exists_eq_range hD_dense.nonempty
  have hd_dense : DenseRange d := by
    rw [DenseRange, ← hd_range]
    exact hD_dense
  let ι : dualBall E → (ℕ → Set.Icc (-1 : ℝ) 1) := fun φ n =>
    ⟨φ.1 (d n) / (1 + ‖d n‖), by
      have hφ : ‖WeakDual.toStrongDual φ.1‖ ≤ 1 := by
        simpa [dualBall, Metric.mem_closedBall, dist_zero_right] using φ.2
      have h_le : |φ.1 (d n)| ≤ 1 + ‖d n‖ := by
        calc
          |φ.1 (d n)| = ‖(WeakDual.toStrongDual φ.1) (d n)‖ := rfl
          _ ≤ ‖WeakDual.toStrongDual φ.1‖ * ‖d n‖ := (WeakDual.toStrongDual φ.1).le_opNorm (d n)
          _ ≤ 1 * ‖d n‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
          _ ≤ 1 + ‖d n‖ := by linarith
      have h_pos : 0 < 1 + ‖d n‖ := by positivity
      rw [Set.mem_Icc, le_div_iff₀ h_pos, div_le_iff₀ h_pos]
      exact ⟨by linarith [neg_abs_le (φ.1 (d n))], by linarith [le_abs_self (φ.1 (d n))]⟩⟩
  have hι_cont : Continuous ι := by
    refine continuous_pi fun n => Continuous.subtype_mk ?_ _
    exact (WeakDual.continuous_eval continuous_subtypeVal (d n)).div_const _
  have hι_inj : Function.Injective ι := by
    intro φ ψ h
    have h_dn : ∀ n, φ.1 (d n) = ψ.1 (d n) := by
      intro n
      have hn := congrArg (fun f : ℕ → Set.Icc (-1 : ℝ) 1 => (f n).1) h
      have h_pos : (1 + ‖d n‖ : ℝ) ≠ 0 := by positivity
      exact div_left_inj₀ h_pos |>.mp hn
    have h_eq : (WeakDual.toStrongDual φ.1 : E → ℝ) = (WeakDual.toStrongDual ψ.1 : E → ℝ) :=
      hd_dense.equalizer (WeakDual.toStrongDual φ.1).continuous
        (WeakDual.toStrongDual ψ.1).continuous (funext h_dn)
    exact Subtype.ext (DFunLike.ext _ _ fun x => congrFun h_eq x)
  let S : Set (ℕ → Set.Icc (-1 : ℝ) 1) := Set.range ι
  have hS_closed : IsClosed S := (isCompact_range hι_cont).isClosed
  let ιEquiv : dualBall E ≃ S :=
    Equiv.ofBijective (fun φ => ⟨ι φ, Set.mem_range_self φ⟩)
      ⟨fun _ _ h => hι_inj (congrArg Subtype.val h), fun ⟨_, φ, rfl⟩ => ⟨φ, rfl⟩⟩
  have hι_homeo : dualBall E ≃ₜ S :=
    { toEquiv := ιEquiv
      continuous_toFun := hι_cont.subtype_mk _
      continuous_invFun :=
        (show Continuous ιEquiv from hι_cont.subtype_mk _).continuous_symm_of_equiv_compact_to_t2 }
  let C₀ : Set (ℕ → Bool) := cantorToCube ⁻¹' S
  have hC₀_closed : IsClosed C₀ := hS_closed.preimage continuous_cantorToCube
  have hC₀_ne : C₀.Nonempty := by
    obtain ⟨φ⟩ := instNonemptyDualBall E
    obtain ⟨b, hb⟩ := surjective_cantorToCube (ι φ)
    exact ⟨b, by simp [C₀, S, hb]⟩
  obtain ⟨r, hr_cont, hr_surj⟩ := closed_subset_cantor_retract hC₀_closed hC₀_ne
  let pS : C₀ → S := fun b => ⟨cantorToCube b.1, b.2⟩
  have hpS_cont : Continuous pS :=
    (continuous_cantorToCube.comp continuous_subtypeVal).subtype_mk _
  have hpS_surj : Function.Surjective pS := by
    rintro ⟨y, hy⟩
    obtain ⟨b, hb⟩ := surjective_cantorToCube y
    refine ⟨⟨b, by simpa [C₀, hb] using hy⟩, Subtype.ext hb⟩
  refine ⟨hι_homeo.symm ∘ pS ∘ r,
    hι_homeo.symm.continuous.comp (hpS_cont.comp hr_cont),
    hι_homeo.symm.surjective.comp (hpS_surj.comp hr_surj)⟩

/-- Linear isometric embedding of a separable normed space `E` into `C(ℕ → Bool, ℝ)`. -/
noncomputable def evalToCantor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    E →ₗᵢ[ℝ] C(ℕ → Bool, ℝ) :=
  let q := Classical.choose (dualBall_continuous_surj E)
  let hq := Classical.choose_spec (dualBall_continuous_surj E)
  { toFun := fun x => (evalToDualBall E x).comp ⟨q, hq.1⟩
    map_add' := fun x y => by ext b; simp
    map_smul' := fun c x => by ext b; simp
    norm_map' := fun x => by
      apply le_antisymm
      · rw [ContinuousMap.norm_le _ (norm_nonneg x)]
        intro b
        calc
          ‖(evalToDualBall E x) (q b)‖ ≤ ‖evalToDualBall E x‖ :=
            ContinuousMap.norm_coe_le_norm _ (q b)
          _ = ‖x‖ := (evalToDualBall E).norm_map x
      · rw [← (evalToDualBall E).norm_map x, ContinuousMap.norm_le _ (norm_nonneg _)]
        intro φ
        obtain ⟨b, hb⟩ := hq.2 φ
        rw [← hb]
        exact ContinuousMap.norm_coe_le_norm ((evalToDualBall E x).comp ⟨q, hq.1⟩) b }

/-! ### Stage 3: Middle-thirds Cantor embedding `ℕ → Bool ↪ [0, 1]` -/

private lemma summable_two_div_three_pow : Summable fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1) := by
  have h : Summable fun n : ℕ => ((3 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h2 := h.mul_left ((2 : ℝ) / 3)
  convert h2 using 1
  ext n
  rw [pow_succ, ← div_div, div_eq_mul_inv, inv_pow]
  ring

private lemma tsum_two_div_three_pow : ∑' n : ℕ, (2 : ℝ) / 3 ^ (n + 1) = 1 := by
  have h : ∑' n : ℕ, ((3 : ℝ)⁻¹) ^ n = 3 / 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hs : Summable fun n : ℕ => ((3 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h_eq : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n => (2 / 3) * ((3 : ℝ)⁻¹) ^ n := by
    ext n
    rw [pow_succ, ← div_div, div_eq_mul_inv, inv_pow]
    ring
  rw [h_eq, hs.tsum_mul_left, h]
  norm_num

noncomputable def cantorReal (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if b n then (2 : ℝ) / 3 ^ (n + 1) else 0

lemma summable_cantorReal (b : ℕ → Bool) :
    Summable fun n : ℕ => if b n then (2 : ℝ) / 3 ^ (n + 1) else 0 := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) ?_ summable_two_div_three_pow
  intro n
  split_ifs
  · exact le_rfl
  · positivity

lemma cantorReal_nonneg (b : ℕ → Bool) : 0 ≤ cantorReal b :=
  tsum_nonneg fun n => by split_ifs <;> positivity

lemma cantorReal_le_one (b : ℕ → Bool) : cantorReal b ≤ 1 := by
  calc
    cantorReal b ≤ ∑' n : ℕ, (2 : ℝ) / 3 ^ (n + 1) :=
      (summable_cantorReal b).tsum_le_tsum
        (fun n => by split_ifs; exact le_rfl; positivity) summable_two_div_three_pow
    _ = 1 := tsum_two_div_three_pow

lemma continuous_cantorReal : Continuous cantorReal := by
  refine continuous_tsum (f := fun n (b : ℕ → Bool) => if b n then (2 : ℝ) / 3 ^ (n + 1) else 0)
    (fun n => (continuous_of_discreteTopology (f := fun x : Bool =>
      if x then (2 : ℝ) / 3 ^ (n + 1) else 0)).comp (continuous_apply n))
    summable_two_div_three_pow (fun n b => ?_)
  split_ifs
  · exact (abs_of_nonneg (by positivity)).le
  · simp only [norm_zero]
    positivity

lemma cantorReal_injective : Function.Injective cantorReal := by
  classical
  intro b₁ b₂ h_eq
  by_contra h_ne
  have h_diff : ∃ n : ℕ, b₁ n ≠ b₂ n := by
    by_contra h_all
    push Not at h_all
    exact h_ne (funext h_all)
  let n := Nat.find h_diff
  have hn_ne : b₁ n ≠ b₂ n := Nat.find_spec h_diff
  have hn_lt : ∀ i < n, b₁ i = b₂ i := fun i hi => by
    by_contra h
    exact Nat.find_min h_diff hi h
  have h_split : ∀ b : ℕ → Bool,
      cantorReal b =
        (∑ i ∈ Finset.range n, if b i then (2 : ℝ) / 3 ^ (i + 1) else 0) +
        (if b n then (2 : ℝ) / 3 ^ (n + 1) else 0) +
        ∑' k : ℕ, if b (n + 1 + k) then (2 : ℝ) / 3 ^ (n + 1 + k + 1) else 0 := by
    intro b
    have hs := summable_cantorReal b
    rw [cantorReal, ← hs.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
    congr 1
    exact tsum_congr fun k => by rw [Nat.add_comm k (n + 1)]
  have h_pref : ∑ i ∈ Finset.range n, (if b₁ i then (2 : ℝ) / 3 ^ (i + 1) else 0) =
      ∑ i ∈ Finset.range n, (if b₂ i then (2 : ℝ) / 3 ^ (i + 1) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn_lt i (Finset.mem_range.mp hi)]
  have h_tail_bound : ∀ b : ℕ → Bool,
      0 ≤ (∑' k : ℕ, if b (n + 1 + k) then (2 : ℝ) / 3 ^ (n + 1 + k + 1) else 0) ∧
      (∑' k : ℕ, if b (n + 1 + k) then (2 : ℝ) / 3 ^ (n + 1 + k + 1) else 0) ≤ 1 / 3 ^ (n + 1) := by
    intro b
    have hs_tail : Summable fun k : ℕ => if b (n + 1 + k) then (2 : ℝ) / 3 ^ (n + 1 + k + 1) else 0 :=
      (summable_cantorReal b).comp_injective (fun _ _ h => by omega)
    have hs_geom : Summable fun k : ℕ => (2 : ℝ) / 3 ^ (n + 1 + k + 1) :=
      summable_two_div_three_pow.comp_injective (fun _ _ h => by omega)
    refine ⟨tsum_nonneg fun k => by split_ifs <;> positivity, ?_⟩
    calc
      ∑' k : ℕ, (if b (n + 1 + k) then (2 : ℝ) / 3 ^ (n + 1 + k + 1) else 0)
          ≤ ∑' k : ℕ, (2 : ℝ) / 3 ^ (n + 1 + k + 1) :=
        hs_tail.tsum_le_tsum (fun k => by split_ifs; exact le_rfl; positivity) hs_geom
      _ = (1 / 3 ^ (n + 1)) * ∑' k : ℕ, (2 : ℝ) / 3 ^ (k + 1) := by
        rw [← summable_two_div_three_pow.tsum_mul_left (1 / 3 ^ (n + 1))]
        congr 1
        ext k
        rw [show n + 1 + k + 1 = (n + 1) + (k + 1) by omega, pow_add]
        ring
      _ = 1 / 3 ^ (n + 1) := by rw [tsum_two_div_three_pow, mul_one]
  rw [h_split b₁, h_split b₂, h_pref] at h_eq
  rcases Bool.dichotomy (b₁ n) with h1 | h1 <;> rcases Bool.dichotomy (b₂ n) with h2 | h2
  · exact hn_ne (h1.trans h2.symm)
  · have h_b1 := h_tail_bound b₁
    have h_b2 := h_tail_bound b₂
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, add_zero] at h_eq
    have h_diff_pos : (0 : ℝ) < 1 / 3 ^ (n + 1) := by positivity
    have h_two : (2 : ℝ) / 3 ^ (n + 1) = 2 * (1 / 3 ^ (n + 1)) := by ring
    linarith [h_b1.2, h_b2.1, h_two]
  · have h_b1 := h_tail_bound b₁
    have h_b2 := h_tail_bound b₂
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, add_zero] at h_eq
    have h_diff_pos : (0 : ℝ) < 1 / 3 ^ (n + 1) := by positivity
    have h_two : (2 : ℝ) / 3 ^ (n + 1) = 2 * (1 / 3 ^ (n + 1)) := by ring
    linarith [h_b1.1, h_b2.2, h_two]
  · exact hn_ne (h1.trans h2.symm)

/-- The middle-thirds Cantor embedding `ℕ → Bool → [0, 1]`. -/
noncomputable def cantorEmbed (b : ℕ → Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨cantorReal b, cantorReal_nonneg b, cantorReal_le_one b⟩

/-- The middle-thirds Cantor set as a subset of `[0, 1]`. -/
noncomputable def cantorSet : Set (Set.Icc (0 : ℝ) 1) := Set.range cantorEmbed

lemma cantorSet_closed : IsClosed cantorSet :=
  (isCompact_range (continuous_cantorReal.subtype_mk _)).isClosed

instance instCompactSpaceCantorSet : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp cantorSet_closed.isCompact

lemma zero_mem_cantorSet : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ cantorSet := by
  refine ⟨fun _ => false, Subtype.ext ?_⟩
  simp [cantorEmbed, cantorReal]

lemma one_mem_cantorSet : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ cantorSet := by
  refine ⟨fun _ => true, Subtype.ext ?_⟩
  simpa [cantorEmbed, cantorReal] using tsum_two_div_three_pow

/-- Linear isometric equivalence between `C(ℕ → Bool, ℝ)` and `C(cantorSet, ℝ)`. -/
noncomputable def cantorToSubset : C(ℕ → Bool, ℝ) →ₗᵢ[ℝ] C(cantorSet, ℝ) :=
  let h_cont : Continuous cantorEmbed := continuous_cantorReal.subtype_mk _
  let h_inj : Function.Injective cantorEmbed := fun _ _ h =>
    cantorReal_injective (congrArg Subtype.val h)
  let cEquiv : (ℕ → Bool) ≃ cantorSet :=
    Equiv.ofBijective (fun b => ⟨cantorEmbed b, Set.mem_range_self b⟩)
      ⟨fun _ _ h => h_inj (congrArg Subtype.val h), fun ⟨_, b, rfl⟩ => ⟨b, rfl⟩⟩
  let h_homeo : (ℕ → Bool) ≃ₜ cantorSet :=
    { toEquiv := cEquiv
      continuous_toFun := h_cont.subtype_mk _
      continuous_invFun :=
        (show Continuous cEquiv from h_cont.subtype_mk _).continuous_symm_of_equiv_compact_to_t2 }
  { toFun := fun f => f.comp h_homeo.symm.toContinuousMap
    map_add' := fun f g => by ext x; simp
    map_smul' := fun c f => by ext x; simp
    norm_map' := fun f => by
      apply le_antisymm
      · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
        intro x
        exact ContinuousMap.norm_coe_le_norm f (h_homeo.symm x)
      · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro b
        have h_eq : (f.comp h_homeo.symm.toContinuousMap) (h_homeo b) = f b := by simp
        rw [← h_eq]
        exact ContinuousMap.norm_coe_le_norm (f.comp h_homeo.symm.toContinuousMap) (h_homeo b) }

/-! ### Stage 4: Linear isometric extension `C(cantorSet, ℝ) →ₗᵢ[ℝ] C([0, 1], ℝ)` -/

noncomputable def cantorSetR : Set ℝ := Subtype.val '' cantorSet

lemma cantorSetR_closed : IsClosed cantorSetR := by
  have h_comp : IsCompact cantorSetR :=
    (isCompact_range (continuous_cantorReal.subtype_mk _)).image continuous_subtypeVal
  exact h_comp.isClosed

lemma zero_mem_cantorSetR : (0 : ℝ) ∈ cantorSetR :=
  ⟨⟨0, le_rfl, zero_le_one⟩, zero_mem_cantorSet, rfl⟩

lemma one_mem_cantorSetR : (1 : ℝ) ∈ cantorSetR :=
  ⟨⟨1, zero_le_one, le_rfl⟩, one_mem_cantorSet, rfl⟩

lemma cantorSetR_subset_Icc : cantorSetR ⊆ Set.Icc 0 1 := by
  rintro t ⟨⟨t', ht'⟩, _, rfl⟩
  exact ht'

noncomputable def leftPt (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  sSup {t ∈ cantorSetR | t ≤ x.1}

noncomputable def rightPt (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  sInf {t ∈ cantorSetR | x.1 ≤ t}

lemma leftPt_mem (x : Set.Icc (0 : ℝ) 1) : leftPt x ∈ cantorSetR := by
  have h_ne : {t ∈ cantorSetR | t ≤ x.1}.Nonempty :=
    ⟨0, zero_mem_cantorSetR, x.2.1⟩
  have h_bdd : BddAbove {t ∈ cantorSetR | t ≤ x.1} := ⟨x.1, fun _ ht => ht.2⟩
  have h_closed : IsClosed {t ∈ cantorSetR | t ≤ x.1} :=
    cantorSetR_closed.inter isClosed_Iic
  exact (h_closed.csSup_mem h_ne h_bdd).1

lemma leftPt_le (x : Set.Icc (0 : ℝ) 1) : leftPt x ≤ x.1 := by
  have h_ne : {t ∈ cantorSetR | t ≤ x.1}.Nonempty :=
    ⟨0, zero_mem_cantorSetR, x.2.1⟩
  exact csSup_le h_ne fun _ ht => ht.2

lemma rightPt_mem (x : Set.Icc (0 : ℝ) 1) : rightPt x ∈ cantorSetR := by
  have h_ne : {t ∈ cantorSetR | x.1 ≤ t}.Nonempty :=
    ⟨1, one_mem_cantorSetR, x.2.2⟩
  have h_bdd : BddBelow {t ∈ cantorSetR | x.1 ≤ t} := ⟨x.1, fun _ ht => ht.2⟩
  have h_closed : IsClosed {t ∈ cantorSetR | x.1 ≤ t} :=
    cantorSetR_closed.inter isClosed_Ici
  exact (h_closed.csInf_mem h_ne h_bdd).1

lemma le_rightPt (x : Set.Icc (0 : ℝ) 1) : x.1 ≤ rightPt x := by
  have h_ne : {t ∈ cantorSetR | x.1 ≤ t}.Nonempty :=
    ⟨1, one_mem_cantorSetR, x.2.2⟩
  exact le_csInf h_ne fun _ ht => ht.2

noncomputable def leftPt_to_cantorSet (x : Set.Icc (0 : ℝ) 1) : cantorSet :=
  ⟨⟨leftPt x, cantorSetR_subset_Icc (leftPt_mem x)⟩, by
    obtain ⟨⟨t, ht⟩, htc, h_eq⟩ := leftPt_mem x
    simpa [← h_eq] using htc⟩

noncomputable def rightPt_to_cantorSet (x : Set.Icc (0 : ℝ) 1) : cantorSet :=
  ⟨⟨rightPt x, cantorSetR_subset_Icc (rightPt_mem x)⟩, by
    obtain ⟨⟨t, ht⟩, htc, h_eq⟩ := rightPt_mem x
    simpa [← h_eq] using htc⟩

lemma leftPt_eq_of_mem {x : Set.Icc (0 : ℝ) 1} (hx : x ∈ cantorSet) :
    leftPt x = x.1 := by
  apply le_antisymm (leftPt_le x)
  exact le_csSup ⟨x.1, fun _ ht => ht.2⟩ ⟨⟨x, hx, rfl⟩, le_rfl⟩

lemma rightPt_eq_of_mem {x : Set.Icc (0 : ℝ) 1} (hx : x ∈ cantorSet) :
    rightPt x = x.1 := by
  apply le_antisymm _ (le_rightPt x)
  exact csInf_le ⟨x.1, fun _ ht => ht.2⟩ ⟨⟨x, hx, rfl⟩, le_rfl⟩

lemma gap_disjoint (x : Set.Icc (0 : ℝ) 1) :
    ∀ t ∈ cantorSetR, ¬ (leftPt x < t ∧ t < rightPt x) := by
  intro t ht ⟨ht1, ht2⟩
  rcases le_or_gt t x.1 with hle | hgt
  · have : t ≤ leftPt x := le_csSup ⟨x.1, fun _ hs => hs.2⟩ ⟨ht, hle⟩
    linarith
  · have : rightPt x ≤ t := csInf_le ⟨x.1, fun _ hs => hs.2⟩ ⟨ht, hgt.le⟩
    linarith

lemma leftPt_const_on_gap {x₀ x : Set.Icc (0 : ℝ) 1}
    (hx1 : leftPt x₀ < x.1) (hx2 : x.1 < rightPt x₀) : leftPt x = leftPt x₀ := by
  apply le_antisymm
  · refine csSup_le ⟨0, zero_mem_cantorSetR, x.2.1⟩ ?_
    intro t ⟨ht, htx⟩
    by_contra h_gt
    push Not at h_gt
    exact gap_disjoint x₀ t ht ⟨h_gt, lt_of_le_of_lt htx hx2⟩
  · exact le_csSup ⟨x.1, fun _ hs => hs.2⟩ ⟨leftPt_mem x₀, hx1.le⟩

lemma rightPt_const_on_gap {x₀ x : Set.Icc (0 : ℝ) 1}
    (hx1 : leftPt x₀ < x.1) (hx2 : x.1 < rightPt x₀) : rightPt x = rightPt x₀ := by
  apply le_antisymm
  · exact csInf_le ⟨x.1, fun _ hs => hs.2⟩ ⟨rightPt_mem x₀, hx2.le⟩
  · refine le_csInf ⟨1, one_mem_cantorSetR, x.2.2⟩ ?_
    intro t ⟨ht, hxt⟩
    by_contra h_lt
    push Not at h_lt
    exact gap_disjoint x₀ t ht ⟨lt_of_lt_of_le hx1 hxt, h_lt⟩

noncomputable def extendVal (g : C(cantorSet, ℝ)) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if leftPt x = rightPt x then g (leftPt_to_cantorSet x)
  else
    ((rightPt x - x.1) / (rightPt x - leftPt x)) * g (leftPt_to_cantorSet x) +
      ((x.1 - leftPt x) / (rightPt x - leftPt x)) * g (rightPt_to_cantorSet x)

lemma extendVal_eq_of_mem (g : C(cantorSet, ℝ)) {x : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ cantorSet) : extendVal g x = g ⟨x, hx⟩ := by
  have hl : leftPt x = x.1 := leftPt_eq_of_mem hx
  have hr : rightPt x = x.1 := rightPt_eq_of_mem hx
  have h_eq : leftPt x = rightPt x := hl.trans hr.symm
  simp only [extendVal, h_eq, ↓reduceIte]
  congr 1
  ext
  exact hl

lemma extendVal_abs_le (g : C(cantorSet, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    |extendVal g x| ≤ ‖g‖ := by
  by_cases h_eq : leftPt x = rightPt x
  · simp only [extendVal, h_eq, ↓reduceIte]
    exact ContinuousMap.norm_coe_le_norm g (leftPt_to_cantorSet x)
  · have hl_le : leftPt x ≤ x.1 := leftPt_le x
    have hr_ge : x.1 ≤ rightPt x := le_rightPt x
    have h_lt : leftPt x < rightPt x := lt_of_le_of_ne (hl_le.trans hr_ge) h_eq
    have h_pos : 0 < rightPt x - leftPt x := sub_pos.mpr h_lt
    set θ : ℝ := (x.1 - leftPt x) / (rightPt x - leftPt x)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl_le) h_pos.le
    have h1θ0 : 0 ≤ 1 - θ := by
      rw [sub_nonneg, div_le_one h_pos]
      linarith
    have h_w1 : (rightPt x - x.1) / (rightPt x - leftPt x) = 1 - θ := by
      dsimp [θ]
      field_simp [h_pos.ne']
      ring
    simp only [extendVal, h_eq, ↓reduceIte, h_w1]
    have hg1 : |g (leftPt_to_cantorSet x)| ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g _
    have hg2 : |g (rightPt_to_cantorSet x)| ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g _
    calc
      |(1 - θ) * g (leftPt_to_cantorSet x) + θ * g (rightPt_to_cantorSet x)|
          ≤ |(1 - θ) * g (leftPt_to_cantorSet x)| + |θ * g (rightPt_to_cantorSet x)| :=
        abs_add_le _ _
      _ = (1 - θ) * |g (leftPt_to_cantorSet x)| + θ * |g (rightPt_to_cantorSet x)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * ‖g‖ + θ * ‖g‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hg1 h1θ0) (mul_le_mul_of_nonneg_left hg2 hθ0)
      _ = ‖g‖ := by ring

lemma continuous_extendVal (g : C(cantorSet, ℝ)) : Continuous (extendVal g) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  by_cases hx₀ : x₀ ∈ cantorSet
  · have hg_cont := Metric.continuous_iff.mp g.continuous ⟨x₀, hx₀⟩ (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_cont
    let δ' : ℝ := min (δ / 2) (ε * δ / (8 * (‖g‖ + 1)))
    have hδ'_pos : 0 < δ' := by
      refine lt_min (half_pos hδ_pos) ?_
      positivity
    refine ⟨δ', hδ'_pos, fun x hx_dist => ?_⟩
    have hx_abs : |x.1 - x₀.1| < δ' := by simpa [Subtype.dist_eq, Real.dist_eq] using hx_dist
    have hx_δ2 : |x.1 - x₀.1| < δ / 2 := lt_of_lt_of_le hx_abs (min_le_left _ _)
    have hx_δ : |x.1 - x₀.1| < δ := lt_trans hx_δ2 (half_lt_self hδ_pos)
    rw [Real.dist_eq, extendVal_eq_of_mem g hx₀]
    by_cases h_eq : leftPt x = rightPt x
    · have hx_mem : x ∈ cantorSet := by
        have h_lx : leftPt x = x.1 := le_antisymm (leftPt_le x) (h_eq ▸ le_rightPt x)
        obtain ⟨y, hy, hy_eq⟩ := leftPt_mem x
        convert hy using 1
        ext
        exact (hy_eq.trans h_lx).symm
      rw [extendVal_eq_of_mem g hx_mem]
      exact lt_trans (hδ ⟨x, hx_mem⟩ (by simpa [Subtype.dist_eq, Real.dist_eq] using hx_δ))
        (half_lt_self hε)
    · have hl_le : leftPt x ≤ x.1 := leftPt_le x
      have hr_ge : x.1 ≤ rightPt x := le_rightPt x
      have h_lt : leftPt x < rightPt x := lt_of_le_of_ne (hl_le.trans hr_ge) h_eq
      have h_pos : 0 < rightPt x - leftPt x := sub_pos.mpr h_lt
      set θ : ℝ := (x.1 - leftPt x) / (rightPt x - leftPt x)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl_le) h_pos.le
      have h1θ0 : 0 ≤ 1 - θ := by
        rw [sub_nonneg, div_le_one h_pos]
        linarith
      have h_w1 : (rightPt x - x.1) / (rightPt x - leftPt x) = 1 - θ := by
        dsimp [θ]
        field_simp [h_pos.ne']
        ring
      have h_diff : extendVal g x - g ⟨x₀, hx₀⟩ =
          (1 - θ) * (g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩) +
            θ * (g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩) := by
        simp only [extendVal, h_eq, ↓reduceIte, h_w1]
        ring
      rw [h_diff]
      have hx₀_not_in_gap : ¬ (leftPt x < x₀.1 ∧ x₀.1 < rightPt x) :=
        gap_disjoint x x₀.1 ⟨x₀, hx₀, rfl⟩
      rcases le_or_gt x₀.1 (leftPt x) with h_left | h_right
      · have h_l_dist : dist (leftPt_to_cantorSet x) ⟨x₀, hx₀⟩ < δ := by
          change |leftPt x - x₀.1| < δ
          rw [abs_of_nonneg (sub_nonneg.mpr h_left)]
          linarith [abs_lt.mp hx_δ]
        have hg_l : |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| < ε / 2 :=
          hδ (leftPt_to_cantorSet x) h_l_dist
        by_cases hr_near : rightPt x - x₀.1 < δ
        · have h_r_dist : dist (rightPt_to_cantorSet x) ⟨x₀, hx₀⟩ < δ := by
            change |rightPt x - x₀.1| < δ
            rw [abs_of_nonneg (sub_nonneg.mpr (h_left.trans h_lt.le))]
            exact hr_near
          have hg_r : |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| < ε / 2 :=
            hδ (rightPt_to_cantorSet x) h_r_dist
          calc
            |(1 - θ) * (g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩) +
                θ * (g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩)|
                ≤ (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| +
                  θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
            _ ≤ (1 - θ) * (ε / 2) + θ * (ε / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hg_l.le h1θ0)
                (mul_le_mul_of_nonneg_left hg_r.le hθ0)
            _ = ε / 2 := by ring
            _ < ε := half_lt_self hε
        · push Not at hr_near
          have h_denom : δ / 2 ≤ rightPt x - leftPt x := by
            linarith [abs_lt.mp hx_δ2]
          have h_num : x.1 - leftPt x < δ' := by
            linarith [abs_lt.mp hx_abs]
          have hθ_bound : θ ≤ ε / (4 * (‖g‖ + 1)) := by
            calc
              θ = (x.1 - leftPt x) / (rightPt x - leftPt x) := rfl
              _ ≤ δ' / (δ / 2) := div_le_div₀ hδ'_pos.le h_num.le (half_pos hδ_pos) h_denom
              _ ≤ (ε * δ / (8 * (‖g‖ + 1))) / (δ / 2) :=
                div_le_div_of_nonneg_right (min_le_right _ _) (half_pos hδ_pos).le
              _ = ε / (4 * (‖g‖ + 1)) := by
                field_simp [hδ_pos.ne']
                ring
          have hg_r_bound : |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| ≤ 2 * ‖g‖ := by
            calc
              |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩|
                  ≤ |g (rightPt_to_cantorSet x)| + |g ⟨x₀, hx₀⟩| := abs_sub _ _
              _ ≤ ‖g‖ + ‖g‖ := add_le_add (ContinuousMap.norm_coe_le_norm g _)
                  (ContinuousMap.norm_coe_le_norm g _)
              _ = 2 * ‖g‖ := by ring
          have h_term2 : θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| < ε / 2 := by
            calc
              θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩|
                  ≤ (ε / (4 * (‖g‖ + 1))) * (2 * ‖g‖) :=
                mul_le_mul hθ_bound hg_r_bound (abs_nonneg _) (by positivity)
              _ < (ε / (4 * (‖g‖ + 1))) * (2 * (‖g‖ + 1)) := by
                refine mul_lt_mul_of_pos_left (by linarith) (by positivity)
              _ = ε / 2 := by
                have hg1 : (‖g‖ + 1 : ℝ) ≠ 0 := by positivity
                field_simp [hg1]
                ring
          calc
            |(1 - θ) * (g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩) +
                θ * (g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩)|
                ≤ (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| +
                  θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
            _ < 1 * (ε / 2) + ε / 2 := by
              have h1 : (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| ≤ 1 * (ε / 2) :=
                mul_le_mul (by linarith) hg_l.le (abs_nonneg _) zero_le_one
              linarith
            _ = ε := by ring
      · have h_right_le : rightPt x ≤ x₀.1 := by
          by_contra h_gt
          push Not at h_gt
          exact hx₀_not_in_gap ⟨h_right, h_gt⟩
        have h_r_dist : dist (rightPt_to_cantorSet x) ⟨x₀, hx₀⟩ < δ := by
          change |rightPt x - x₀.1| < δ
          rw [abs_of_nonpos (sub_nonpos.mpr h_right_le)]
          linarith [abs_lt.mp hx_δ]
        have hg_r : |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| < ε / 2 :=
          hδ (rightPt_to_cantorSet x) h_r_dist
        by_cases hl_near : x₀.1 - leftPt x < δ
        · have h_l_dist : dist (leftPt_to_cantorSet x) ⟨x₀, hx₀⟩ < δ := by
            change |leftPt x - x₀.1| < δ
            rw [abs_of_nonpos (sub_nonpos.mpr (h_lt.le.trans h_right_le))]
            linarith
          have hg_l : |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| < ε / 2 :=
            hδ (leftPt_to_cantorSet x) h_l_dist
          calc
            |(1 - θ) * (g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩) +
                θ * (g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩)|
                ≤ (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| +
                  θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
            _ ≤ (1 - θ) * (ε / 2) + θ * (ε / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hg_l.le h1θ0)
                (mul_le_mul_of_nonneg_left hg_r.le hθ0)
            _ = ε / 2 := by ring
            _ < ε := half_lt_self hε
        · push Not at hl_near
          have h_denom : δ / 2 ≤ rightPt x - leftPt x := by
            linarith [abs_lt.mp hx_δ2]
          have h_num : rightPt x - x.1 < δ' := by
            linarith [abs_lt.mp hx_abs]
          have h1θ_bound : 1 - θ ≤ ε / (4 * (‖g‖ + 1)) := by
            have h_eq1 : 1 - θ = (rightPt x - x.1) / (rightPt x - leftPt x) := by
              dsimp [θ]
              field_simp [h_pos.ne']
              ring
            calc
              1 - θ = (rightPt x - x.1) / (rightPt x - leftPt x) := h_eq1
              _ ≤ δ' / (δ / 2) := div_le_div₀ hδ'_pos.le h_num.le (half_pos hδ_pos) h_denom
              _ ≤ (ε * δ / (8 * (‖g‖ + 1))) / (δ / 2) :=
                div_le_div_of_nonneg_right (min_le_right _ _) (half_pos hδ_pos).le
              _ = ε / (4 * (‖g‖ + 1)) := by
                field_simp [hδ_pos.ne']
                ring
          have hg_l_bound : |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| ≤ 2 * ‖g‖ := by
            calc
              |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩|
                  ≤ |g (leftPt_to_cantorSet x)| + |g ⟨x₀, hx₀⟩| := abs_sub _ _
              _ ≤ ‖g‖ + ‖g‖ := add_le_add (ContinuousMap.norm_coe_le_norm g _)
                  (ContinuousMap.norm_coe_le_norm g _)
              _ = 2 * ‖g‖ := by ring
          have h_term1 : (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| < ε / 2 := by
            calc
              (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩|
                  ≤ (ε / (4 * (‖g‖ + 1))) * (2 * ‖g‖) :=
                mul_le_mul h1θ_bound hg_l_bound (abs_nonneg _) (by positivity)
              _ < (ε / (4 * (‖g‖ + 1))) * (2 * (‖g‖ + 1)) := by
                refine mul_lt_mul_of_pos_left (by linarith) (by positivity)
              _ = ε / 2 := by
                have hg1 : (‖g‖ + 1 : ℝ) ≠ 0 := by positivity
                field_simp [hg1]
                ring
          calc
            |(1 - θ) * (g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩) +
                θ * (g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩)|
                ≤ (1 - θ) * |g (leftPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| +
                  θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
            _ < ε / 2 + 1 * (ε / 2) := by
              have h2 : θ * |g (rightPt_to_cantorSet x) - g ⟨x₀, hx₀⟩| ≤ 1 * (ε / 2) :=
                mul_le_mul (by linarith) hg_r.le (abs_nonneg _) zero_le_one
              linarith
            _ = ε := by ring
  · -- `x₀ ∉ cantorSet`
    have h_l_lt : leftPt x₀ < x₀.1 := by
      refine lt_of_le_of_ne (leftPt_le x₀) fun h_eq => hx₀ ?_
      obtain ⟨y, hy, hy_eq⟩ := leftPt_mem x₀
      convert hy using 1
      ext
      exact (hy_eq.trans h_eq).symm
    have h_r_gt : x₀.1 < rightPt x₀ := by
      refine lt_of_le_of_ne (le_rightPt x₀) fun h_eq => hx₀ ?_
      obtain ⟨y, hy, hy_eq⟩ := rightPt_mem x₀
      convert hy using 1
      ext
      exact (hy_eq.trans h_eq.symm).symm
    have h_denom_pos : 0 < rightPt x₀ - leftPt x₀ := sub_pos.mpr (h_l_lt.trans h_r_gt)
    let δ₀ : ℝ := min (x₀.1 - leftPt x₀) (rightPt x₀ - x₀.1)
    let δ : ℝ := min δ₀ (ε * (rightPt x₀ - leftPt x₀) / (2 * (‖g‖ + 1)))
    have hδ_pos : 0 < δ := by
      have hδ₀ : 0 < δ₀ := lt_min (sub_pos.mpr h_l_lt) (sub_pos.mpr h_r_gt)
      refine lt_min hδ₀ ?_
      positivity
    refine ⟨δ, hδ_pos, fun x hx_dist => ?_⟩
    have hx_abs : |x.1 - x₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hx_dist
    have hx_δ₀ : |x.1 - x₀.1| < δ₀ := lt_of_lt_of_le hx_abs (min_le_left _ _)
    have hx_gap1 : leftPt x₀ < x.1 := by linarith [abs_lt.mp hx_δ₀, min_le_left (x₀.1 - leftPt x₀) (rightPt x₀ - x₀.1)]
    have hx_gap2 : x.1 < rightPt x₀ := by linarith [abs_lt.mp hx_δ₀, min_le_right (x₀.1 - leftPt x₀) (rightPt x₀ - x₀.1)]
    have hl_eq : leftPt x = leftPt x₀ := leftPt_const_on_gap hx_gap1 hx_gap2
    have hr_eq : rightPt x = rightPt x₀ := rightPt_const_on_gap hx_gap1 hx_gap2
    have hl_set : leftPt_to_cantorSet x = leftPt_to_cantorSet x₀ := by
      ext
      exact hl_eq
    have hr_set : rightPt_to_cantorSet x = rightPt_to_cantorSet x₀ := by
      ext
      exact hr_eq
    have h_ne0 : leftPt x₀ ≠ rightPt x₀ := (h_l_lt.trans h_r_gt).ne
    have h_nex : leftPt x ≠ rightPt x := by rwa [hl_eq, hr_eq]
    rw [Real.dist_eq]
    simp only [extendVal, h_ne0, ↓reduceIte, hl_eq, hr_eq, hl_set, hr_set]
    have h_alg :
        ((rightPt x₀ - x.1) / (rightPt x₀ - leftPt x₀)) * g (leftPt_to_cantorSet x₀) +
          ((x.1 - leftPt x₀) / (rightPt x₀ - leftPt x₀)) * g (rightPt_to_cantorSet x₀) -
        (((rightPt x₀ - x₀.1) / (rightPt x₀ - leftPt x₀)) * g (leftPt_to_cantorSet x₀) +
          ((x₀.1 - leftPt x₀) / (rightPt x₀ - leftPt x₀)) * g (rightPt_to_cantorSet x₀)) =
        ((x.1 - x₀.1) / (rightPt x₀ - leftPt x₀)) *
          (g (rightPt_to_cantorSet x₀) - g (leftPt_to_cantorSet x₀)) := by
      field_simp [h_denom_pos.ne']
      ring
    rw [h_alg, abs_mul, abs_div, abs_of_pos h_denom_pos]
    have h_gdiff : |g (rightPt_to_cantorSet x₀) - g (leftPt_to_cantorSet x₀)| ≤ 2 * ‖g‖ := by
      calc
        |g (rightPt_to_cantorSet x₀) - g (leftPt_to_cantorSet x₀)|
            ≤ |g (rightPt_to_cantorSet x₀)| + |g (leftPt_to_cantorSet x₀)| := abs_sub _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (ContinuousMap.norm_coe_le_norm g _) (ContinuousMap.norm_coe_le_norm g _)
        _ = 2 * ‖g‖ := by ring
    have hx_bound : |x.1 - x₀.1| < ε * (rightPt x₀ - leftPt x₀) / (2 * (‖g‖ + 1)) :=
      lt_of_lt_of_le hx_abs (min_le_right _ _)
    calc
      |x.1 - x₀.1| / (rightPt x₀ - leftPt x₀) *
          |g (rightPt_to_cantorSet x₀) - g (leftPt_to_cantorSet x₀)|
          ≤ |x.1 - x₀.1| / (rightPt x₀ - leftPt x₀) * (2 * ‖g‖) :=
        mul_le_mul_of_nonneg_left h_gdiff (div_nonneg (abs_nonneg _) h_denom_pos.le)
      _ < (ε * (rightPt x₀ - leftPt x₀) / (2 * (‖g‖ + 1))) / (rightPt x₀ - leftPt x₀) * (2 * (‖g‖ + 1)) := by
        have h1 : |x.1 - x₀.1| / (rightPt x₀ - leftPt x₀) <
            (ε * (rightPt x₀ - leftPt x₀) / (2 * (‖g‖ + 1))) / (rightPt x₀ - leftPt x₀) :=
          div_lt_div_of_pos_right hx_bound h_denom_pos
        calc
          |x.1 - x₀.1| / (rightPt x₀ - leftPt x₀) * (2 * ‖g‖)
              ≤ |x.1 - x₀.1| / (rightPt x₀ - leftPt x₀) * (2 * (‖g‖ + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (abs_nonneg _) h_denom_pos.le)
          _ < (ε * (rightPt x₀ - leftPt x₀) / (2 * (‖g‖ + 1))) / (rightPt x₀ - leftPt x₀) * (2 * (‖g‖ + 1)) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε := by
        have hg1 : (‖g‖ + 1 : ℝ) ≠ 0 := by positivity
        field_simp [h_denom_pos.ne', hg1]

/-- Linear isometric extension from `C(cantorSet, ℝ)` to `C([0, 1], ℝ)`. -/
noncomputable def cantorExtend : C(cantorSet, ℝ) →ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun g :=
    { toFun := extendVal g
      continuous_toFun := continuous_extendVal g }
  map_add' g₁ g₂ := by
    ext x
    simp only [ContinuousMap.coe_mk, add_apply, extendVal]
    split_ifs <;> ring
  map_smul' c g := by
    ext x
    simp only [ContinuousMap.coe_mk, smul_apply, smul_eq_mul, RingHom.id_apply, extendVal]
    split_ifs <;> ring
  norm_map' g := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x
      exact extendVal_abs_le g x
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      rintro ⟨x, hx⟩
      rw [← extendVal_eq_of_mem g hx]
      exact ContinuousMap.norm_coe_le_norm
        ({ toFun := extendVal g, continuous_toFun := continuous_extendVal g } :
          C(Set.Icc (0 : ℝ) 1, ℝ)) x

/-- Explicit linear isometric embedding of any separable real normed space `E` into
`C([0, 1], ℝ)`. -/
noncomputable def banachMazurEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    E →ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  cantorExtend.comp (cantorToSubset.comp (evalToCantor E))

/-- **Banach-Mazur universality theorem**: every separable real normed space embeds linearly and
isometrically into `C([0, 1], ℝ)`. -/
theorem banach_mazur (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    Nonempty (E →ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  ⟨banachMazurEmbedding E⟩

end BanachMazur
