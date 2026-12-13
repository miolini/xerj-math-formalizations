module

public import Mathlib

/-!
# Browder-Minty Theorem

Formalization of the Browder-Minty theorem (1963) for monotone, hemicontinuous,
coercive operators on a real Hilbert space `H`:
1. `minty_trick`: For a monotone, hemicontinuous operator `T : H → H`,
   `(∀ y, 0 ≤ ⟪T y - f, y - u⟫_ℝ) ↔ T u = f`.
2. `sperner_lemma` / `brouwer_fixed_point_closedBall` / `acute_angle_zero`:
   Finite-dimensional Brouwer fixed-point theorem and acute-angle zero principle
   via Kuhn's triangulation and Sperner's lemma.
3. `browder_minty`: Every monotone, hemicontinuous, coercive operator `T : H → H`
   is surjective (`∀ f : H, ∃ u : H, T u = f`).
-/

public section

namespace BrowderMinty

section MintyTrick

/-- **Minty's trick**: If `T : H → H` is monotone and hemicontinuous, then
`(∀ y : H, 0 ≤ ⟪T y - f, y - u⟫_ℝ) ↔ T u = f`. -/
theorem minty_trick {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H)
    (hT_mono : ∀ x y : H, 0 ≤ inner ℝ (T x - T y) (x - y))
    (hT_hemi : ∀ x y : H, Continuous (fun t : ℝ => inner ℝ (T (x + t • y)) y))
    (u f : H) :
    (∀ y : H, 0 ≤ inner ℝ (T y - f) (y - u)) ↔ T u = f := by
  constructor
  · intro h
    have h_nonneg : ∀ v : H, 0 ≤ inner ℝ (T u - f) v := by
      intro v
      have hpos : ∀ t : ℝ, 0 < t → 0 ≤ inner ℝ (T (u + t • v) - f) v := by
        intro t ht
        have hy := h (u + t • v)
        have hsub : u + t • v - u = t • v := by abel
        rw [hsub, inner_smul_right] at hy
        exact nonneg_of_mul_nonneg_right hy ht
      have hcont : Continuous (fun t : ℝ => inner ℝ (T (u + t • v) - f) v) := by
        have h1 : (fun t : ℝ => inner ℝ (T (u + t • v) - f) v) =
            fun t => inner ℝ (T (u + t • v)) v - inner ℝ f v := by
          ext t; exact inner_sub_left _ _ _
        rw [h1]
        exact (hT_hemi u v).sub continuous_const
      have htend : Filter.Tendsto (fun t : ℝ => inner ℝ (T (u + t • v) - f) v)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (T u - f) v)) := by
        have h0 : inner ℝ (T (u + (0 : ℝ) • v) - f) v = inner ℝ (T u - f) v := by simp
        rw [← h0]
        exact hcont.continuousAt.continuousWithinAt
      exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht => hpos t ht))
    have hneg := h_nonneg (-(T u - f))
    rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
    have hnorm0 : ‖T u - f‖ = 0 := by nlinarith [norm_nonneg (T u - f)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro h y
    rw [← h]
    exact hT_mono y u

end MintyTrick

section Brouwer

/-- Grid vertices of the `n`-simplex of mesh `N` in cumulative coordinates:
`0 ≤ z 0 ≤ z 1 ≤ ... ≤ z (n-1) ≤ N`. -/
@[ext]
private structure GridPoint (n N : ℕ) : Type where
  val : Fin n → ℕ
  mono : Monotone val
  le_N : ∀ i, val i ≤ N

private instance (n N : ℕ) : DecidableEq (GridPoint n N) := fun a b =>
  if h : a.val = b.val then isTrue (GridPoint.ext h)
  else isFalse (fun heq => h (congrArg GridPoint.val heq))

private noncomputable instance (n N : ℕ) : Fintype (GridPoint n N) :=
  Fintype.ofInjective
    (fun z : GridPoint n N => (fun i => (⟨z.val i, Nat.lt_succ_of_le (z.le_N i)⟩ : Fin (N + 1))))
    (fun _a _b h => GridPoint.ext (funext fun i => Fin.ext_iff.mp (congrFun h i)))

/-- A simplex in Kuhn's triangulation of `GridPoint n N`: a starting vertex `a` and
a permutation `π : Equiv.Perm (Fin n)` such that `k ↦ a + ∑_{j < k} e_{π j}`
stays inside `GridPoint n N`. -/
@[ext]
private structure KuhnSimplex (n N : ℕ) where
  base : Fin n → ℕ
  perm : Equiv.Perm (Fin n)
  base_mono : Monotone base
  step_mono : ∀ k : Fin n, Monotone (fun i => base i + if (perm.symm i : ℕ) ≤ k then 1 else 0)
  top_le : ∀ i : Fin n, base i + 1 ≤ N

private instance (n N : ℕ) : DecidableEq (KuhnSimplex n N) := fun a b =>
  if h1 : a.base = b.base then
    if h2 : a.perm = b.perm then isTrue (KuhnSimplex.ext h1 h2)
    else isFalse (fun h => h2 (congrArg KuhnSimplex.perm h))
  else isFalse (fun h => h1 (congrArg KuhnSimplex.base h))

private noncomputable instance (n N : ℕ) : Fintype (KuhnSimplex n N) :=
  Fintype.ofInjective
    (fun s : KuhnSimplex n N =>
      ((fun i => (⟨s.base i, Nat.lt_succ_of_le (le_trans (Nat.le_succ _) (s.top_le i))⟩ : Fin (N + 1))),
       s.perm))
    (fun a b h => by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact KuhnSimplex.ext (funext fun i => Fin.ext_iff.mp (congrFun h1 i)) h2)

private def KuhnSimplex.vertex {n N : ℕ} (s : KuhnSimplex n N) (k : Fin (n + 1)) :
    GridPoint n N :=
  ⟨fun i => s.base i + if (s.perm.symm i : ℕ) < k then 1 else 0,
   by
     rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
     · simpa [hk0] using s.base_mono
     · have hk1 : (k : ℕ) - 1 < n := by omega
       simpa [Nat.lt_iff_le_pred hk_pos] using s.step_mono ⟨k - 1, hk1⟩,
   by
     intro i
     by_cases h : (s.perm.symm i : ℕ) < k
     · simp [h, s.top_le i]
     · simp [h, le_trans (Nat.le_succ _) (s.top_le i)]⟩

private def KuhnSimplex.IsRainbow {n N : ℕ} (c : GridPoint n N → Fin (n + 1))
    (s : KuhnSimplex n N) : Prop :=
  Function.Surjective (fun k => c (s.vertex k))

private instance {n N : ℕ} (c : GridPoint n N → Fin (n + 1)) (s : KuhnSimplex n N) :
    Decidable (s.IsRainbow c) :=
  Fintype.decidableForallFintype

private def KuhnSimplex.IsDoor {n N : ℕ} (c : GridPoint (n + 1) N → Fin (n + 2))
    (s : KuhnSimplex (n + 1) N) (j : Fin (n + 2)) : Prop :=
  ∀ i : Fin (n + 1), ∃ k : Fin (n + 2), k ≠ j ∧ c (s.vertex k) = i.castSucc

private instance {n N : ℕ} (c : GridPoint (n + 1) N → Fin (n + 2))
    (s : KuhnSimplex (n + 1) N) (j : Fin (n + 2)) :
    Decidable (s.IsDoor c j) :=
  Fintype.decidableForallFintype

private lemma even_card_of_fixedPointFree_invol {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf_invol : ∀ x, f (f x) = x) (hf_ne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have hpart : ∀ n : ℕ, ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → s.card = n → Even s.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s hs_mem hcard
        rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp
        · have hfx : f x ∈ s := hs_mem x hx
          have hne : f x ≠ x := hf_ne x
          let s' := (s.erase x).erase (f x)
          have hs'_sub : s' ⊆ s := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          have hcard' : s'.card + 2 = s.card := by
            have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
            have h2 := Finset.card_erase_add_one h1
            have h3 := Finset.card_erase_add_one hx
            dsimp only [s']
            omega
          have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
            intro y hy
            simp only [s', Finset.mem_erase] at hy ⊢
            refine ⟨?_, ?_, hs_mem y hy.2.2⟩
            · intro hfy; apply hy.2.1; rw [← hf_invol y, hfy, hf_invol x]
            · intro hfy; apply hy.1; rw [← hf_invol y, hfy]
          have heven' := ih s'.card (by omega) s' hs'_mem rfl
          rw [← hcard']
          exact heven'.add ⟨1, rfl⟩
  exact hpart (Fintype.card α) Finset.univ (fun x _ => Finset.mem_univ _) rfl

private lemma door_card_parity {n N : ℕ} (c : GridPoint (n + 1) N → Fin (n + 2))
    (s : KuhnSimplex (n + 1) N) :
    Fintype.card { j : Fin (n + 2) // s.IsDoor c j } % 2 =
      if s.IsRainbow c then 1 else 0 := by
  classical
  let f : Fin (n + 2) → Fin (n + 2) := fun k => c (s.vertex k)
  by_cases hrain : s.IsRainbow c
  · simp only [hrain, ↓reduceIte]
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hrain
    obtain ⟨j₀, hj₀⟩ := hrain (Fin.last (n + 1))
    have heqv : { j : Fin (n + 2) // s.IsDoor c j } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨j₀, fun i => by
          obtain ⟨k, hk⟩ := hrain i.castSucc
          refine ⟨k, fun hkj => ?_, hk⟩
          rw [hkj] at hk
          have := hk.symm.trans hj₀
          exact Fin.castSucc_ne_last i (by simp at this)⟩
        left_inv := fun ⟨j, hj⟩ => by
          apply Subtype.ext
          by_contra hne
          have hj_ne_last : f j ≠ Fin.last (n + 1) := fun h => hne (hinj (hj₀.trans h.symm))
          obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hj_ne_last
          obtain ⟨k, hkj, hk⟩ := hj i
          exact hkj (hinj (hk.trans hi))
        right_inv := fun () => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_unit]
  · simp only [hrain, ↓reduceIte]
    by_cases hmiss : ∃ i : Fin (n + 1), ∀ k, f k ≠ i.castSucc
    · obtain ⟨i, hi⟩ := hmiss
      have hempty : IsEmpty { j : Fin (n + 2) // s.IsDoor c j } :=
        ⟨fun ⟨j, hj⟩ => by obtain ⟨k, _, hk⟩ := hj i; exact hi k hk⟩
      simp [Fintype.card_eq_zero]
    · push Not at hmiss
      have hno_last : ∀ k, f k ≠ Fin.last (n + 1) := by
        intro k hk
        apply hrain
        intro y
        by_cases hy : y = Fin.last (n + 1)
        · exact ⟨k, hy ▸ hk⟩
        · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hy
          exact hmiss i
      let g : Fin (n + 2) → Fin (n + 1) := fun k => ⟨(f k).1, by
        have := (f k).isLt
        have hne : (f k).1 ≠ n + 1 := fun h => hno_last k (Fin.ext h)
        omega⟩
      have hg_surj : Function.Surjective g := by
        intro i
        obtain ⟨k, hk⟩ := hmiss i
        exact ⟨k, Fin.ext (by simp [g, hk])⟩
      have hnot_inj : ¬ Function.Injective g := by
        intro hinj
        have := Fintype.card_le_of_injective g hinj
        simp at this
      obtain ⟨k₁, k₂, hg_eq, hne_k⟩ := Function.not_injective_iff.mp hnot_inj
      let i₀ : Fin (n + 1) := g k₁
      have hg_unique : ∀ k, g k = i₀ → k = k₁ ∨ k = k₂ := by
        intro k hk
        by_contra! hnot
        have hge3 : 3 ≤ (Finset.univ : Finset (Fin (n + 2))).card := by
          have hsub : ({k₁, k₂, k} : Finset (Fin (n + 2))) ⊆ Finset.univ := Finset.subset_univ _
          have hcard3 : ({k₁, k₂, k} : Finset (Fin (n + 2))).card = 3 := by
            simp [hne_k, hnot.1.symm, hnot.2.symm]
          linarith [Finset.card_le_card hsub]
        have hn1 : 1 ≤ n := by simp at hge3; omega
        let S : Finset (Fin (n + 1)) := Finset.univ.erase i₀
        have hS_card : S.card = n := by simp [S]
        let T : Finset (Fin (n + 2)) := ((Finset.univ.erase k₁).erase k₂).erase k
        have hT_card : T.card = n - 1 := by
          have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne_k.symm, Finset.mem_univ _⟩
          have hk_mem : k ∈ (Finset.univ.erase k₁).erase k₂ :=
            Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩⟩
          rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem hk₂_mem,
            Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin]
          omega
        have hS_sub : S ⊆ Finset.image g T := by
          intro i hi
          have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          obtain ⟨m, hm⟩ := hg_surj i
          refine Finset.mem_image.mpr ⟨m, ?_, hm⟩
          simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, ?_, ?_⟩
          · rintro rfl; apply hi_ne; rw [← hm, hk]
          · rintro rfl; apply hi_ne; rw [← hm, ← hg_eq]
          · rintro rfl; apply hi_ne; exact hm.symm
        have hle := Finset.card_le_card hS_sub
        have himg_le := Finset.card_image_le (f := g) (s := T)
        omega
      have hdoor_iff : ∀ j : Fin (n + 2), s.IsDoor c j ↔ j = k₁ ∨ j = k₂ := by
        intro j
        constructor
        · intro hj
          by_contra! hnot
          obtain ⟨m, hmj, hm⟩ := hj (g j)
          have hgm : g m = g j := Fin.ext (by dsimp only [g, f]; rw [hm]; rfl)
          have hgj_ne : g j ≠ i₀ := by
            intro hgj
            rcases hg_unique j hgj with rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2 rfl
          have hgm_ne : g m ≠ i₀ := hgm ▸ hgj_ne
          have hm_ne1 : m ≠ k₁ := by rintro rfl; exact hgm_ne rfl
          have hj_ne1 : j ≠ k₁ := hnot.1
          let U : Finset (Fin (n + 2)) := (Finset.univ.erase k₁).erase j
          have hU_card : U.card = n := by
            have hj_mem : j ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hj_ne1, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ k₁),
              Finset.card_univ, Fintype.card_fin]
            omega
          have hsurj_U : Finset.univ ⊆ Finset.image g U := by
            intro i _
            by_cases hi0 : i = i₀
            · refine Finset.mem_image.mpr ⟨k₂, ?_, by rw [hi0]; exact hg_eq.symm⟩
              exact Finset.mem_erase.mpr ⟨hnot.2.symm, Finset.mem_erase.mpr ⟨hne_k.symm, Finset.mem_univ _⟩⟩
            · obtain ⟨a, ha⟩ := hg_surj i
              by_cases haj : a = j
              · refine Finset.mem_image.mpr ⟨m, ?_, by rw [hgm, ← haj, ha]⟩
                exact Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hm_ne1, Finset.mem_univ _⟩⟩
              · refine Finset.mem_image.mpr ⟨a, ?_, ha⟩
                refine Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                rintro rfl; exact hi0 ha.symm
          have hle := Finset.card_le_card hsurj_U
          have himg_le := Finset.card_image_le (f := g) (s := U)
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        · intro hj_eq
          rcases hj_eq with hjk | hjk
          · rw [hjk]; intro i
            by_cases hi : i = i₀
            · refine ⟨k₂, hne_k.symm, ?_⟩
              subst hi
              have hval : (f k₂).1 = (g k₁).1 := by
                have := congrArg Fin.val hg_eq
                simpa [g] using this.symm
              exact Fin.ext hval
            · obtain ⟨m, hm⟩ := hmiss i
              refine ⟨m, ?_, hm⟩
              intro hmk
              apply hi
              rw [hmk] at hm
              exact Fin.ext (by change (i : ℕ) = (f k₁).1; rw [hm]; rfl)
          · rw [hjk]; intro i
            by_cases hi : i = i₀
            · refine ⟨k₁, hne_k, ?_⟩
              subst hi
              exact Fin.ext (by dsimp only [g, f, i₀]; rfl)
            · obtain ⟨m, hm⟩ := hmiss i
              refine ⟨m, ?_, hm⟩
              intro hmk
              apply hi
              rw [hmk] at hm
              have hval : (g k₂).1 = (g k₁).1 := congrArg Fin.val hg_eq.symm
              exact Fin.ext (by
                dsimp only [g, f, i₀] at hval ⊢
                change (f k₂).1 = (f k₁).1 at hval
                rw [hm] at hval
                exact hval)
      have heqv : { j : Fin (n + 2) // s.IsDoor c j } ≃ Bool :=
        { toFun := fun ⟨j, _⟩ => decide (j = k₁)
          invFun := fun b => if b then ⟨k₁, (hdoor_iff k₁).mpr (Or.inl rfl)⟩
            else ⟨k₂, (hdoor_iff k₂).mpr (Or.inr rfl)⟩
          left_inv := fun ⟨j, hj⟩ => by
            rcases (hdoor_iff j).mp hj with h1 | h2
            · simp [h1]
            · simp [h2, hne_k.symm]
          right_inv := fun b => by cases b <;> simp [hne_k.symm] }
      rw [Fintype.card_congr heqv, Fintype.card_bool]

private theorem sperner_kuhn_odd {n N : ℕ} (hN : 1 ≤ N)
    (c : GridPoint n N → Fin (n + 1))
    (hc0 : ∀ (hn : 0 < n) (z : GridPoint n N), z.val ⟨0, hn⟩ = 0 → c z ≠ 0)
    (hci : ∀ z : GridPoint n N, ∀ i : Fin n,
      (h : (i : ℕ) + 1 < n) → z.val i = z.val ⟨i + 1, h⟩ → c z ≠ ⟨i + 1, by omega⟩)
    (hcn : ∀ (hn : 0 < n) (z : GridPoint n N),
      z.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = N → c z ≠ ⟨n, Nat.lt_succ_self n⟩) :
    Odd (Fintype.card { s : KuhnSimplex n N // s.IsRainbow c }) := by
  induction n generalizing N with
  | zero =>
      have huniq : Unique { s : KuhnSimplex 0 N // s.IsRainbow c } :=
        { default := ⟨⟨Fin.elim0, Equiv.refl _, fun i => Fin.elim0 i,
            fun k => Fin.elim0 k, fun i => Fin.elim0 i⟩, fun k => by
            rcases Fin.eq_zero k with rfl
            exact ⟨0, Fin.ext (by simp)⟩⟩
          uniq := fun ⟨s, _⟩ => Subtype.ext (KuhnSimplex.ext (funext fun x => Fin.elim0 x) (Equiv.ext fun x => Fin.elim0 x)) }
      rw [Fintype.card_unique]
      exact odd_one
  | succ n ih =>
      -- OnTop s j holds iff j = 0 and s.base (s.perm 0) + 1 = N
      let OnTop : KuhnSimplex (n + 1) N → Fin (n + 2) → Prop :=
        fun s j => j = 0 ∧ s.base (s.perm 0) + 1 = N
      let DoorPair := { p : KuhnSimplex (n + 1) N × Fin (n + 2) // p.1.IsDoor c p.2 }
      let IntDoor := { p : KuhnSimplex (n + 1) N × Fin (n + 2) // p.1.IsDoor c p.2 ∧ ¬ OnTop p.1 p.2 }
      let TopDoor := { p : KuhnSimplex (n + 1) N × Fin (n + 2) // p.1.IsDoor c p.2 ∧ OnTop p.1 p.2 }
      -- Helper: on OnTop s 0, s.perm 0 = Fin.last n
      have honTop_perm0 : ∀ s : KuhnSimplex (n + 1) N, s.base (s.perm 0) + 1 = N →
          s.perm 0 = Fin.last n := by
        intro s htop
        by_contra hne
        have hlt : s.perm 0 < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hne
        have hstep := s.step_mono 0 hlt.le
        have h2 : ¬ ((s.perm.symm (Fin.last n) : ℕ) ≤ 0) := by
          intro hle
          have h0 : s.perm.symm (Fin.last n) = 0 := Fin.ext (Nat.le_zero.mp hle)
          exact hne (by simpa using (congrArg s.perm h0).symm)
        simp only [Equiv.symm_apply_apply, Fin.val_zero, le_refl, ↓reduceIte, h2] at hstep
        have htop_last := s.top_le (Fin.last n)
        have hbase_last := s.base_mono (Fin.le_last (s.perm 0))
        omega
      -- Helper: if s.IsDoor c (Fin.last (n + 1)), then 0 < s.base (s.perm (Fin.last n))
      have hbot_pos : ∀ s : KuhnSimplex (n + 1) N, s.IsDoor c (Fin.last (n + 1)) →
          0 < s.base (s.perm (Fin.last n)) := by
        intro s hdoor
        by_contra! h0
        have hzero : s.base (s.perm (Fin.last n)) = 0 := Nat.le_zero.mp h0
        have hbase0 : s.base 0 = 0 := by
          have := s.base_mono (Fin.zero_le (s.perm (Fin.last n)))
          omega
        obtain ⟨k, hkj, hk⟩ := hdoor 0
        have hvk0 : (s.vertex k).val 0 = 0 := by
          dsimp only [KuhnSimplex.vertex]
          by_cases hperm0 : (s.perm.symm 0 : ℕ) < k.1
          · exfalso
            have hk_le : (k : ℕ) ≤ n :=
              Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h => hkj (Fin.ext (by simpa using h)))
            have hv_mono := (s.vertex k).mono (Fin.zero_le (s.perm (Fin.last n)))
            have hv_last : (s.vertex k).val (s.perm (Fin.last n)) = 0 := by
              dsimp only [KuhnSimplex.vertex]
              have hnot : ¬ (n < k.1) := by
                have h' : ¬ ((s.perm.symm (s.perm (Fin.last n)) : ℕ) < k.1) := by
                  simp only [Equiv.symm_apply_apply, Fin.val_last]
                  exact not_lt.mpr hk_le
                simpa using h'
              simp [hnot, hzero]
            have hv_zero : (s.vertex k).val 0 = 1 := by
              dsimp only [KuhnSimplex.vertex]
              simp [hperm0, hbase0]
            omega
          · simp [hperm0, hbase0]
        exact hc0 (Nat.succ_pos n) (s.vertex k) hvk0 hk
      -- Helper: parity of DoorPair = parity of IntDoor + parity of TopDoor
      -- And TopDoor ≃ { s' : KuhnSimplex n N // s'.IsRainbow c' }
      -- Let's construct the TopDoor equivalence first!
      let liftGrid : GridPoint n N → GridPoint (n + 1) N := fun z =>
        ⟨Fin.snoc z.val N,
         by
           intro i j hij
           by_cases hi : i = Fin.last n
           · subst hi
             have hj : j = Fin.last n := Fin.eq_last_of_not_lt (fun h => by
               have h1 : (Fin.last n : ℕ) ≤ j.1 := hij
               have h2 : j.1 < n := h
               simp at h1; omega)
             subst hj; simp
           · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
             by_cases hj : j = Fin.last n
             · subst hj; simp [Fin.snoc_last, Fin.snoc_castSucc]; exact z.le_N i'
             · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
               simp only [Fin.snoc_castSucc]
               exact z.mono (Fin.castSucc_le_castSucc_iff.mp hij),
         by
           intro i
           refine Fin.lastCases (by simp) (fun i' => by simp [z.le_N i']) i⟩
      let c' : GridPoint n N → Fin (n + 1) := fun z =>
        let col := c (liftGrid z)
        have hne : col ≠ Fin.last (n + 1) := by
          apply hcn (Nat.succ_pos n) (liftGrid z)
          have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ : Fin (n + 1)) = Fin.last n := rfl
          rw [hlast]
          simp [liftGrid]
        ⟨col.1, by
          have := col.isLt
          have hne1 : col.1 ≠ n + 1 := fun h => hne (Fin.ext h)
          omega⟩
      have hc0' : ∀ (hn : 0 < n) (z : GridPoint n N), z.val ⟨0, hn⟩ = 0 → c' z ≠ 0 := by
        intro hn z hz h0
        apply hc0 (Nat.succ_pos n) (liftGrid z)
        · have h0' : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
          rw [h0']
          dsimp only [liftGrid]
          rw [Fin.snoc_castSucc]
          exact hz
        · exact Fin.ext (by dsimp only [c'] at h0; simpa using congrArg Fin.val h0)
      have hci' : ∀ z : GridPoint n N, ∀ i : Fin n,
          (h : (i : ℕ) + 1 < n) → z.val i = z.val ⟨i + 1, h⟩ → c' z ≠ ⟨i + 1, by omega⟩ := by
        intro z i h hzeq hcol
        apply hci (liftGrid z) i.castSucc (by simp)
        · have h1 : (⟨(i.castSucc : ℕ) + 1, by simp⟩ : Fin (n + 1)) = (⟨i.1 + 1, h⟩ : Fin n).castSucc := rfl
          rw [h1]
          dsimp only [liftGrid]
          simp only [Fin.snoc_castSucc]
          exact hzeq
        · exact Fin.ext (by dsimp only [c'] at hcol; simpa using congrArg Fin.val hcol)
      have hcn' : ∀ (hn : 0 < n) (z : GridPoint n N),
          z.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = N → c' z ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro hn z hz hcol
        apply hci (liftGrid z) ⟨n - 1, by omega⟩ (by simp; omega)
        · have h1 : (liftGrid z).val ⟨n - 1, by omega⟩ = z.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
            have heq : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).castSucc := rfl
            dsimp only [liftGrid]; rw [heq, Fin.snoc_castSucc]
          have h2 : (liftGrid z).val ⟨(⟨n - 1, by omega⟩ : Fin (n + 1)).1 + 1, by simp; omega⟩ = N := by
            have heq : (⟨(⟨n - 1, by omega⟩ : Fin (n + 1)).1 + 1, by simp; omega⟩ : Fin (n + 1)) = Fin.last n := by
              ext; simp; omega
            dsimp only [liftGrid]; rw [heq, Fin.snoc_last]
          rw [h1, h2, hz]
        · exact Fin.ext (by
            dsimp only [c'] at hcol
            have h1 := congrArg Fin.val hcol
            simp [Nat.sub_add_cancel hn] at h1 ⊢
            exact h1)
      -- Now we have Odd (card { s' : KuhnSimplex n N // s'.IsRainbow c' }) by ih!
      have h_ih := ih hN c' hc0' hci' hcn'
      -- 1. Equivalence TopDoor ≃ { s' : KuhnSimplex n N // s'.IsRainbow c' }
      let topToSub : TopDoor → { s' : KuhnSimplex n N // s'.IsRainbow c' } := fun ⟨⟨s, j⟩, hdoor, hj0, htop⟩ =>
        have hperm0 : s.perm 0 = Fin.last n := honTop_perm0 s htop
        let perm' : Equiv.Perm (Fin n) :=
          { toFun := fun k => ⟨(s.perm k.succ).1, by
              have hne : s.perm k.succ ≠ Fin.last n := fun h => by
                have := s.perm.injective (h.trans hperm0.symm)
                exact Fin.succ_ne_zero k this
              have := (s.perm k.succ).isLt
              have hne1 : (s.perm k.succ).1 ≠ n := fun h => hne (Fin.ext h)
              omega⟩
            invFun := fun i => ⟨(s.perm.symm i.castSucc).1 - 1, by
              have hne : s.perm.symm i.castSucc ≠ 0 := fun h => by
                have := congrArg s.perm h
                rw [Equiv.apply_symm_apply, hperm0] at this
                exact Fin.castSucc_ne_last i this
              have := (s.perm.symm i.castSucc).isLt
              have hne0 : (s.perm.symm i.castSucc).1 ≠ 0 := fun h => hne (Fin.ext h)
              omega⟩
            left_inv := fun k => by
              ext
              simp only
              simp
            right_inv := fun i => by
              ext
              have hne : s.perm.symm i.castSucc ≠ 0 := fun h => by
                have := congrArg s.perm h
                rw [Equiv.apply_symm_apply, hperm0] at this
                exact Fin.castSucc_ne_last i this
              have hpos : 0 < (s.perm.symm i.castSucc).1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
              have hsucc : (⟨(s.perm.symm i.castSucc).1 - 1, by omega⟩ : Fin n).succ = s.perm.symm i.castSucc := by
                ext; simp; omega
              simp [hsucc] }
        let s' : KuhnSimplex n N :=
          { base := fun i => s.base i.castSucc
            perm := perm'
            base_mono := fun i₁ i₂ h => s.base_mono (Fin.castSucc_le_castSucc_iff.mpr h)
            step_mono := fun k i₁ i₂ h => by
              have hstep := s.step_mono k.succ (Fin.castSucc_le_castSucc_iff.mpr h)
              have hsymm : ∀ i : Fin n, (perm'.symm i : ℕ) ≤ k ↔ (s.perm.symm i.castSucc : ℕ) ≤ k.succ := by
                intro i
                have hne0 : (s.perm.symm i.castSucc).1 ≠ 0 := fun h => by
                  have h0 : s.perm.symm i.castSucc = 0 := Fin.ext h
                  have := congrArg s.perm h0
                  rw [Equiv.apply_symm_apply, hperm0] at this
                  exact Fin.castSucc_ne_last i this
                dsimp only [perm']
                simp only [Equiv.coe_fn_symm_mk, Fin.val_mk, Fin.val_succ]
                omega
              simpa [hsymm] using hstep
            top_le := fun i => s.top_le i.castSucc }
        have hlift : ∀ k : Fin (n + 1), liftGrid (s'.vertex k) = s.vertex k.succ := by
          intro k
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [liftGrid, Fin.snoc_last, KuhnSimplex.vertex]
            have hsymm_last : s.perm.symm (Fin.last n) = 0 := by
              rw [← hperm0, Equiv.symm_apply_apply]
            rw [hsymm_last]
            simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
            rw [← hperm0]
            exact htop.symm
          · simp only [liftGrid, Fin.snoc_castSucc, KuhnSimplex.vertex, s']
            have hsymm_eq : (perm'.symm i' : ℕ) < k ↔ (s.perm.symm i'.castSucc : ℕ) < k.succ := by
              have hne0 : (s.perm.symm i'.castSucc).1 ≠ 0 := fun h => by
                have h0 : s.perm.symm i'.castSucc = 0 := Fin.ext h
                have := congrArg s.perm h0
                rw [Equiv.apply_symm_apply, hperm0] at this
                exact Fin.castSucc_ne_last i' this
              dsimp only [perm']
              simp only [Equiv.coe_fn_symm_mk, Fin.val_mk, Fin.val_succ]
              omega
            simp [hsymm_eq]
        ⟨s', fun i => by
          obtain ⟨k, hkj, hk⟩ := hdoor i
          have hkne : k ≠ 0 := by rwa [hj0] at hkj
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hkne
          refine ⟨k', ?_⟩
          have hcol : c (liftGrid (s'.vertex k')) = i.castSucc := by rw [hlift k', hk]
          ext
          simp [c', hcol]⟩
      have htop_odd : Odd (Fintype.card TopDoor) := by
        -- Build inverse map subToTop
        let subToTop : { s' : KuhnSimplex n N // s'.IsRainbow c' } → TopDoor := fun ⟨s', hrain'⟩ =>
          let perm : Equiv.Perm (Fin (n + 1)) :=
            { toFun := Fin.cases (Fin.last n) (fun k => (s'.perm k).castSucc)
              invFun := Fin.lastCases 0 (fun i => (s'.perm.symm i).succ)
              left_inv := fun k => Fin.cases (by simp) (fun k' => by simp) k
              right_inv := fun i => Fin.lastCases (by simp) (fun i' => by simp) i }
          let s : KuhnSimplex (n + 1) N :=
            { base := Fin.snoc s'.base (N - 1)
              perm := perm
              base_mono := by
                intro i₁ i₂ h
                by_cases hi₁ : i₁ = Fin.last n
                · subst hi₁
                  have hi₂ : i₂ = Fin.last n := Fin.eq_last_of_not_lt (fun hlt => by
                    have h1 : (Fin.last n : ℕ) ≤ i₂.1 := h
                    have h2 : i₂.1 < n := hlt
                    simp at h1; omega)
                  subst hi₂; simp
                · obtain ⟨i₁', rfl⟩ := Fin.exists_castSucc_eq.mpr hi₁
                  by_cases hi₂ : i₂ = Fin.last n
                  · subst hi₂; simp only [Fin.snoc_last, Fin.snoc_castSucc]
                    have := s'.top_le i₁'; omega
                  · obtain ⟨i₂', rfl⟩ := Fin.exists_castSucc_eq.mpr hi₂
                    simp only [Fin.snoc_castSucc]
                    exact s'.base_mono (Fin.castSucc_le_castSucc_iff.mp h)
              step_mono := by
                intro k i₁ i₂ h
                refine Fin.cases ?_ (fun k' => ?_) k
                · by_cases hi₁ : i₁ = Fin.last n
                  · subst hi₁
                    have hi₂ : i₂ = Fin.last n := Fin.eq_last_of_not_lt (fun hlt => by
                      have h1 : (Fin.last n : ℕ) ≤ i₂.1 := h
                      have h2 : i₂.1 < n := hlt
                      simp at h1; omega)
                    subst hi₂; simp
                  · obtain ⟨i₁', rfl⟩ := Fin.exists_castSucc_eq.mpr hi₁
                    by_cases hi₂ : i₂ = Fin.last n
                    · subst hi₂
                      have hsymm1 : (perm.symm i₁'.castSucc : ℕ) = (s'.perm.symm i₁').1 + 1 := by simp [perm]
                      have hsymm2 : perm.symm (Fin.last n) = 0 := by simp [perm]
                      simp only [Fin.snoc_castSucc, Fin.snoc_last, hsymm1, hsymm2, Fin.coe_ofNat_eq_mod,
                        Nat.zero_mod, le_refl, ↓reduceIte]
                      have : ¬ ((s'.perm.symm i₁').1 + 1 ≤ 0) := by omega
                      simp only [this, ↓reduceIte, add_zero]
                      have := s'.top_le i₁'
                      omega
                    · obtain ⟨i₂', rfl⟩ := Fin.exists_castSucc_eq.mpr hi₂
                      have hsymm1 : ¬ ((perm.symm i₁'.castSucc : ℕ) ≤ 0) := by simp [perm]
                      have hsymm2 : ¬ ((perm.symm i₂'.castSucc : ℕ) ≤ 0) := by simp [perm]
                      simp only [Fin.snoc_castSucc, Fin.coe_ofNat_eq_mod, Nat.zero_mod, hsymm1, hsymm2, ↓reduceIte, add_zero]
                      exact s'.base_mono (Fin.castSucc_le_castSucc_iff.mp h)
                · by_cases hi₁ : i₁ = Fin.last n
                  · subst hi₁
                    have hi₂ : i₂ = Fin.last n := Fin.eq_last_of_not_lt (fun hlt => by
                      have h1 : (Fin.last n : ℕ) ≤ i₂.1 := h
                      have h2 : i₂.1 < n := hlt
                      simp at h1; omega)
                    subst hi₂; simp
                  · obtain ⟨i₁', rfl⟩ := Fin.exists_castSucc_eq.mpr hi₁
                    by_cases hi₂ : i₂ = Fin.last n
                    · subst hi₂
                      have hsymm2 : perm.symm (Fin.last n) = 0 := by simp [perm]
                      simp only [Fin.snoc_castSucc, Fin.snoc_last, hsymm2, Fin.coe_ofNat_eq_mod,
                        Nat.zero_mod, Nat.zero_le, ↓reduceIte]
                      have := s'.top_le i₁'
                      split_ifs <;> omega
                    · obtain ⟨i₂', rfl⟩ := Fin.exists_castSucc_eq.mpr hi₂
                      have hsymm1 : (perm.symm i₁'.castSucc : ℕ) ≤ k'.succ ↔ (s'.perm.symm i₁' : ℕ) ≤ k' := by
                        simp [perm]
                      have hsymm2 : (perm.symm i₂'.castSucc : ℕ) ≤ k'.succ ↔ (s'.perm.symm i₂' : ℕ) ≤ k' := by
                        simp [perm]
                      simp only [Fin.snoc_castSucc, hsymm1, hsymm2]
                      exact s'.step_mono k' (Fin.castSucc_le_castSucc_iff.mp h)
              top_le := fun i => Fin.lastCases (by simp; omega) (fun i' => by simp [s'.top_le i']) i }
          have hlift : ∀ k : Fin (n + 1), s.vertex k.succ = liftGrid (s'.vertex k) := by
            intro k
            ext i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · simp only [KuhnSimplex.vertex, liftGrid, Fin.snoc_last, s]
              have hsymm : perm.symm (Fin.last n) = 0 := by simp [perm]
              rw [hsymm]
              simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
              omega
            · simp only [KuhnSimplex.vertex, liftGrid, Fin.snoc_castSucc, s]
              have hsymm' : ((perm.symm i'.castSucc : ℕ) < (k.succ : ℕ)) ↔ ((s'.perm.symm i' : ℕ) < k.1) := by
                simp only [perm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.val_succ]
                omega
              change s'.base i' + (if (perm.symm i'.castSucc : ℕ) < (k.succ : ℕ) then 1 else 0) =
                s'.base i' + (if (s'.perm.symm i' : ℕ) < k.1 then 1 else 0)
              simp only [hsymm']
          ⟨⟨s, 0⟩, fun i => by
            obtain ⟨k, hk⟩ := hrain' i
            refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
            rw [hlift k]
            have hcol : c (liftGrid (s'.vertex k)) ≠ Fin.last (n + 1) := by
              apply hcn (Nat.succ_pos n) (liftGrid (s'.vertex k))
              have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ : Fin (n + 1)) = Fin.last n := rfl
              rw [hlast]
              simp [liftGrid]
            ext
            simpa [c'] using congrArg Fin.val hk,
           rfl, by simp [s, perm]; omega⟩
        have hbij : Function.Bijective topToSub := by
          refine ⟨fun a b hab => ?_, fun b => ⟨subToTop b, ?_⟩⟩
          · rcases a with ⟨⟨sa, ja⟩, had, hja0, hat⟩
            rcases b with ⟨⟨sb, jb⟩, hbd, hjb0, hbt⟩
            dsimp only at hja0 hjb0 hat hbt
            have hpa : sa.perm 0 = Fin.last n := honTop_perm0 sa hat
            have hpb : sb.perm 0 = Fin.last n := honTop_perm0 sb hbt
            have hs_eq : (topToSub ⟨⟨sa, ja⟩, had, hja0, hat⟩).1 =
                (topToSub ⟨⟨sb, jb⟩, hbd, hjb0, hbt⟩).1 :=
              congrArg Subtype.val hab
            have hbase_eq : sa.base = sb.base := by
              ext i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · have ha_last : sa.base (Fin.last n) + 1 = N := hpa ▸ hat
                have hb_last : sb.base (Fin.last n) + 1 = N := hpb ▸ hbt
                omega
              · exact congrFun (congrArg KuhnSimplex.base hs_eq) i'
            have hperm_eq : sa.perm = sb.perm := by
              ext k
              refine Fin.cases ?_ (fun k' => ?_) k
              · simp [hpa, hpb]
              · have hp' := congrFun (congrArg (fun x => Equiv.toFun x.perm) hs_eq) k'
                have hval : (sa.perm k'.succ).1 = (sb.perm k'.succ).1 := by
                  simpa [topToSub] using hp'
                exact hval
            exact Subtype.ext (Prod.ext (KuhnSimplex.ext hbase_eq hperm_eq) (hja0.trans hjb0.symm))
          · rcases b with ⟨s', hrain'⟩
            refine Subtype.ext (KuhnSimplex.ext ?_ ?_)
            · funext i; simp [topToSub, subToTop]
            · ext k; simp [topToSub, subToTop]
        rw [Fintype.card_of_bijective hbij]
        exact h_ih
      -- 2. Fixed-point-free involution on IntDoor
      let flip : IntDoor → IntDoor := fun ⟨⟨s, j⟩, hdoor, hnot⟩ =>
        if hj0 : j = 0 then
          have hltN : s.base (s.perm 0) + 1 < N := by
            have := s.top_le (s.perm 0)
            have hne : s.base (s.perm 0) + 1 ≠ N := fun h => hnot ⟨hj0, h⟩
            omega
          let perm' : Equiv.Perm (Fin (n + 1)) := (Equiv.addRight (1 : Fin (n + 1))).trans s.perm
          have hsymm_eq : ∀ i : Fin (n + 1), perm'.symm i = s.perm.symm i - 1 := fun i => by
            dsimp only [perm']
            rw [Equiv.symm_trans_apply, Equiv.addRight_symm]
            change s.perm.symm i + (-1 : Fin (n + 1)) = s.perm.symm i - 1
            rw [sub_eq_add_neg]
          let s' : KuhnSimplex (n + 1) N :=
            { base := fun i => s.base i + if i = s.perm 0 then 1 else 0
              perm := perm'
              base_mono := by
                have h_eq : (fun i => s.base i + if i = s.perm 0 then 1 else 0) =
                    fun i => s.base i + if (s.perm.symm i : ℕ) ≤ 0 then 1 else 0 := by
                  ext i; simp [Fin.ext_iff, Equiv.symm_apply_eq]
                rw [h_eq]; exact s.step_mono 0
              step_mono := by
                intro k
                rcases lt_or_eq_of_le (Fin.le_last k) with hk_lt | rfl
                · have hk1 : (k : ℕ) + 1 < n + 1 := Nat.succ_lt_succ hk_lt
                  have hstep := s.step_mono ⟨k.1 + 1, hk1⟩
                  have h_eq : (fun i => (s.base i + if i = s.perm 0 then 1 else 0) +
                        if (perm'.symm i : ℕ) ≤ k then 1 else 0) =
                      fun i => s.base i + if (s.perm.symm i : ℕ) ≤ k.1 + 1 then 1 else 0 := by
                    ext i
                    rw [hsymm_eq i]
                    by_cases hi0 : i = s.perm 0
                    · subst hi0
                      have h0 : s.perm.symm (s.perm 0) = 0 := Equiv.symm_apply_apply _ _
                      rw [h0]
                      have hsub : ((0 - 1 : Fin (n + 1)) : ℕ) = n := by
                        rw [sub_eq_add_neg, zero_add, Fin.val_neg]; cases n <;> simp
                      have hnot_le : ¬ (n ≤ k.1) := not_le.mpr hk_lt
                      simp [hnot_le]
                    · have hne0 : s.perm.symm i ≠ 0 := fun h => hi0 (by simpa using congrArg s.perm h)
                      have hpos : 0 < (s.perm.symm i : ℕ) := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
                      have hsub : ((s.perm.symm i - 1 : Fin (n + 1)) : ℕ) = (s.perm.symm i : ℕ) - 1 := by
                        rw [Fin.val_sub_one_of_ne_zero hne0]
                      rw [hsub]
                      have hiff : (s.perm.symm i : ℕ) - 1 ≤ k.1 ↔ (s.perm.symm i : ℕ) ≤ k.1 + 1 := by omega
                      simp [hi0, hiff]
                  rw [h_eq]; exact hstep
                · have h_eq : (fun i => (s.base i + if i = s.perm 0 then 1 else 0) +
                        if (perm'.symm i : ℕ) ≤ (Fin.last n : Fin (n + 1)) then 1 else 0) =
                      fun i => (s.base i + if (s.perm.symm i : ℕ) ≤ 0 then 1 else 0) + 1 := by
                    ext i
                    have hle : (perm'.symm i : ℕ) ≤ n := Nat.le_of_lt_succ (perm'.symm i).isLt
                    have hiff : i = s.perm 0 ↔ (s.perm.symm i : ℕ) ≤ 0 := by
                      simp [Fin.ext_iff, Equiv.symm_apply_eq]
                    simp [hle, hiff]
                  rw [h_eq]
                  exact (s.step_mono 0).add_const 1
              top_le := by
                intro i
                by_cases hi0 : i = s.perm 0
                · simp [hi0]; omega
                · simp [hi0, s.top_le i] }
          have hv_eq : ∀ k : Fin (n + 1), s'.vertex k.castSucc = s.vertex k.succ := by
            intro k
            ext i
            dsimp only [KuhnSimplex.vertex, s']
            rw [hsymm_eq i]
            by_cases hi0 : i = s.perm 0
            · subst hi0
              have h0 : s.perm.symm (s.perm 0) = 0 := Equiv.symm_apply_apply _ _
              rw [h0]
              have hsub : ((0 - 1 : Fin (n + 1)) : ℕ) = n := by
                rw [sub_eq_add_neg, zero_add, Fin.val_neg]; cases n <;> simp
              have hnot_lt : ¬ (n < k.1) := not_lt.mpr (Nat.le_of_lt_succ k.isLt)
              simp [hnot_lt]
            · have hne0 : s.perm.symm i ≠ 0 := fun h => hi0 (by simpa using congrArg s.perm h)
              have hpos : 0 < (s.perm.symm i : ℕ) := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
              have hsub : ((s.perm.symm i - 1 : Fin (n + 1)) : ℕ) = (s.perm.symm i : ℕ) - 1 :=
                Fin.val_sub_one_of_ne_zero hne0
              rw [hsub]
              have hiff : (s.perm.symm i : ℕ) - 1 < k.1 ↔ (s.perm.symm i : ℕ) < k.1 + 1 := by omega
              simp [hi0, hiff]
          ⟨⟨s', Fin.last (n + 1)⟩, fun i => by
            obtain ⟨k, hkj, hk⟩ := hdoor i
            have hkne : k ≠ 0 := by rwa [hj0] at hkj
            obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hkne
            refine ⟨k'.castSucc, Fin.castSucc_ne_last k', ?_⟩
            rw [hv_eq k']; exact hk,
           fun h => by have := congrArg Fin.val h.1; simp at this⟩
        else if hjlast : j = Fin.last (n + 1) then
          have hpos : 0 < s.base (s.perm (Fin.last n)) := hbot_pos s (hjlast ▸ hdoor)
          let perm' : Equiv.Perm (Fin (n + 1)) := (Equiv.addRight (-1 : Fin (n + 1))).trans s.perm
          have hperm'0 : perm' 0 = s.perm (Fin.last n) := by
            dsimp only [perm']
            rw [Equiv.trans_apply]
            congr 1
            ext
            change ((0 + (-1 : Fin (n + 1)) : Fin (n + 1)) : ℕ) = n
            rw [zero_add, Fin.val_neg]
            cases n <;> simp
          have hsymm_eq : ∀ i : Fin (n + 1), perm'.symm i = s.perm.symm i + 1 := fun i => by
            dsimp only [perm']
            rw [Equiv.symm_trans_apply, Equiv.addRight_symm]
            change s.perm.symm i + (-(-1 : Fin (n + 1))) = s.perm.symm i + 1
            rw [neg_neg]
          let s' : KuhnSimplex (n + 1) N :=
            { base := fun i => s.base i - if i = s.perm (Fin.last n) then 1 else 0
              perm := perm'
              base_mono := by
                intro i₁ i₂ h
                -- Actually s.vertex (Fin.last (n+1)) - 1 is base'! Wait: n = 0 case!
                rcases Nat.eq_zero_or_pos n with rfl | hn
                · have hi₁ := Fin.eq_zero i₁; have hi₂ := Fin.eq_zero i₂; subst hi₁ hi₂; simp
                · have hstep' := s.step_mono ⟨n - 1, by omega⟩ h
                  have h_eq : ∀ i : Fin (n + 1), s.base i - (if i = s.perm (Fin.last n) then 1 else 0) + 1 =
                      s.base i + (if (s.perm.symm i : ℕ) ≤ n - 1 then 1 else 0) := by
                    intro i
                    by_cases hi : i = s.perm (Fin.last n)
                    · subst hi
                      have hlast : s.perm.symm (s.perm (Fin.last n)) = Fin.last n := Equiv.symm_apply_apply _ _
                      have hnot : ¬ (n ≤ n - 1) := by omega
                      simp [hlast, hnot]; omega
                    · have hne : s.perm.symm i ≠ Fin.last n := fun heq => hi (by simpa using congrArg s.perm heq)
                      have hlt : (s.perm.symm i : ℕ) < n := lt_of_le_of_ne (Fin.le_last _) (fun heq => hne (Fin.ext heq))
                      have hle : (s.perm.symm i : ℕ) ≤ n - 1 := by omega
                      simp [hi, hle]
                  dsimp only at hstep'
                  have h1 := h_eq i₁
                  have h2 := h_eq i₂
                  dsimp only at h1 h2 ⊢
                  omega
              step_mono := by
                intro k
                refine Fin.cases ?_ (fun k' => ?_) k
                · have h_eq : (fun i => (s.base i - if i = s.perm (Fin.last n) then 1 else 0) +
                        if (perm'.symm i : ℕ) ≤ 0 then 1 else 0) = s.base := by
                    ext i
                    rw [hsymm_eq i]
                    by_cases hi : i = s.perm (Fin.last n)
                    · subst hi
                      have hlast : s.perm.symm (s.perm (Fin.last n)) = Fin.last n := Equiv.symm_apply_apply _ _
                      have hadd : s.perm.symm (s.perm (Fin.last n)) + 1 = 0 := by
                        rw [hlast]; ext; simp
                      simp; omega
                    · have hne : s.perm.symm i ≠ Fin.last n := fun heq => hi (by simpa using congrArg s.perm heq)
                      have hlt : (s.perm.symm i : ℕ) < n := lt_of_le_of_ne (Fin.le_last _) (fun heq => hne (Fin.ext heq))
                      have hnot0 : ¬ ((s.perm.symm i + 1 : Fin (n + 1)) : ℕ) ≤ 0 := by
                        have : ((s.perm.symm i + 1 : Fin (n + 1)) : ℕ) = (s.perm.symm i : ℕ) + 1 := by
                          rw [Fin.val_add]; simp; omega
                        omega
                      simp [hi, hnot0]
                  change Monotone (fun i => (s.base i - if i = s.perm (Fin.last n) then 1 else 0) +
                    if (perm'.symm i : ℕ) ≤ 0 then 1 else 0)
                  rw [h_eq]; exact s.base_mono
                · have hstep := s.step_mono k'.castSucc
                  have h_eq : (fun i => (s.base i - if i = s.perm (Fin.last n) then 1 else 0) +
                        if (perm'.symm i : ℕ) ≤ k'.succ then 1 else 0) =
                      fun i => (s.base i + if (s.perm.symm i : ℕ) ≤ k'.castSucc then 1 else 0) - 0 := by
                    ext i
                    rw [hsymm_eq i]
                    by_cases hi : i = s.perm (Fin.last n)
                    · subst hi
                      have hlast : s.perm.symm (s.perm (Fin.last n)) = Fin.last n := Equiv.symm_apply_apply _ _
                      have hadd : s.perm.symm (s.perm (Fin.last n)) + 1 = 0 := by rw [hlast]; ext; simp
                      have hnot : ¬ (n ≤ k'.1) := not_le.mpr k'.isLt
                      simp [hlast, hnot]; omega
                    · have hne : s.perm.symm i ≠ Fin.last n := fun heq => hi (by simpa using congrArg s.perm heq)
                      have hlt : (s.perm.symm i : ℕ) < n := lt_of_le_of_ne (Fin.le_last _) (fun heq => hne (Fin.ext heq))
                      have hadd : ((s.perm.symm i + 1 : Fin (n + 1)) : ℕ) = (s.perm.symm i : ℕ) + 1 := by
                        rw [Fin.val_add]; simp; omega
                      have hiff : (s.perm.symm i : ℕ) + 1 ≤ k'.1 + 1 ↔ (s.perm.symm i : ℕ) ≤ k'.1 := by omega
                      simp [hi, hadd, hiff]
                  rw [h_eq]; simpa using hstep
              top_le := fun i => by
                have := s.top_le i
                split_ifs <;> omega }
          have hv_eq : ∀ k : Fin (n + 1), s'.vertex k.succ = s.vertex k.castSucc := by
            intro k
            ext i
            dsimp only [KuhnSimplex.vertex, s']
            rw [hsymm_eq i]
            by_cases hi : i = s.perm (Fin.last n)
            · subst hi
              have hlast : s.perm.symm (s.perm (Fin.last n)) = Fin.last n := Equiv.symm_apply_apply _ _
              have hadd : s.perm.symm (s.perm (Fin.last n)) + 1 = 0 := by rw [hlast]; ext; simp
              have hnot : ¬ (n < k.1) := not_lt.mpr (Nat.le_of_lt_succ k.isLt)
              simp [hlast, hnot]; omega
            · have hne : s.perm.symm i ≠ Fin.last n := fun heq => hi (by simpa using congrArg s.perm heq)
              have hlt : (s.perm.symm i : ℕ) < n := lt_of_le_of_ne (Fin.le_last _) (fun heq => hne (Fin.ext heq))
              have hadd : ((s.perm.symm i + 1 : Fin (n + 1)) : ℕ) = (s.perm.symm i : ℕ) + 1 := by
                rw [Fin.val_add]; simp; omega
              have hiff : (s.perm.symm i : ℕ) + 1 < k.1 + 1 ↔ (s.perm.symm i : ℕ) < k.1 := by omega
              simp [hi, hadd, hiff]
          ⟨⟨s', 0⟩, fun i => by
            obtain ⟨k, hkj, hk⟩ := hdoor i
            have hkne : k ≠ Fin.last (n + 1) := by rwa [hjlast] at hkj
            obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hkne
            refine ⟨k'.succ, Fin.succ_ne_zero k', ?_⟩
            rw [hv_eq k']; exact hk,
           fun ⟨_, htop⟩ => by
            have htop_s := s.top_le (s.perm (Fin.last n))
            have hbase_eq : s'.base (s'.perm 0) = s.base (s.perm (Fin.last n)) - 1 := by
              simp [s', hperm'0]
            rw [hbase_eq] at htop
            omega⟩
        else
          have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          have hj_lt : j.1 < n + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjlast (Fin.ext h))
          let m : Fin n := ⟨j.1 - 1, by omega⟩
          have hm_succ : m.succ.castSucc = j := by ext; simp [m]; omega
          let perm' : Equiv.Perm (Fin (n + 1)) := (Equiv.swap m.castSucc m.succ).trans s.perm
          have hsymm_eq : ∀ i : Fin (n + 1), perm'.symm i = Equiv.swap m.castSucc m.succ (s.perm.symm i) :=
            fun i => rfl
          let s' : KuhnSimplex (n + 1) N :=
            { base := s.base
              perm := perm'
              base_mono := s.base_mono
              step_mono := by
                intro k i₁ i₂ h
                by_cases hk : k = m.castSucc
                · subst hk
                  by_contra! hgt
                  -- If monotonicity fails at (i₁, i₂), then i₁ < i₂ and one of them is incremented while the other is not,
                  -- AND s.base i₁ = s.base i₂!
                  have hlt_i : i₁ < i₂ := lt_of_le_of_ne h (fun heq => by subst heq; exact lt_irrefl _ hgt)
                  have hbase_le := s.base_mono h
                  have h1_lt : (perm'.symm i₁ : ℕ) ≤ m.castSucc := by
                    by_contra hnot
                    simp only [hnot, ↓reduceIte, add_zero] at hgt
                    split_ifs at hgt <;> omega
                  have h2_not : ¬ ((perm'.symm i₂ : ℕ) ≤ m.castSucc) := by
                    intro hle
                    simp only [h1_lt, ↓reduceIte, hle] at hgt
                    omega
                  have hbase_eq : s.base i₁ = s.base i₂ := by
                    simp only [h1_lt, ↓reduceIte, h2_not, add_zero] at hgt
                    omega
                  -- Actually, we need i₁ and i₂ adjacent! If s.base i₁ = s.base i₂ and i₁ < i₂,
                  -- then s.base i₁ = s.base ⟨i₁.1 + 1, ...⟩ = s.base i₂!
                  have hlt1 : (i₁ : ℕ) + 1 < n + 1 := by
                    have h1 : i₁.1 < i₂.1 := hlt_i
                    have h2 : i₂.1 < n + 1 := i₂.isLt
                    omega
                  let i₁' : Fin (n + 1) := ⟨i₁.1 + 1, hlt1⟩
                  have hi₁_le : i₁ ≤ i₁' := Nat.le_succ _
                  have hi₁'_le : i₁' ≤ i₂ := hlt_i
                  have hbase_adj : s.base i₁ = s.base i₁' :=
                    le_antisymm (s.base_mono hi₁_le) (hbase_eq ▸ s.base_mono hi₁'_le)
                  -- Now show that for ALL k' ≠ j, (s.vertex k').1 i₁ = (s.vertex k').1 i₁'!
                  -- Since s.base i₁ = s.base i₁', we only need (s.perm.symm i₁ < k' ↔ s.perm.symm i₁' < k') for k' ≠ j!
                  -- Wait: is perm'.symm i₁' ≤ m.castSucc? No, i₁' might have perm'.symm i₁' ≤ m.castSucc, in which case
                  -- we should pick the adjacent pair where the jump happens!
                  -- Even simpler: let p₁ = s.perm m.castSucc, p₂ = s.perm m.succ.
                  -- Wait: for s.step_mono m.succ (which IS monotone!), both p₁ and p₂ are incremented!
                  -- For s.step_mono ⟨m.1 - 1, ...⟩ (if m > 0), neither p₁ nor p₂ is incremented!
                  -- Here perm'.symm i₁ ≤ m.1 ↔ s.perm.symm i₁ ∈ {j' | j' ≤ m.1 ∧ j' ≠ m.1} ∪ {m.1 + 1}!
                  -- Wait: i₁ has perm'.symm i₁ ≤ m.1, and i₁' ≤ i₂ has s.base i₁ = s.base i₁' = s.base i₂!
                  -- Look at s.base i₁ = s.base i₂: for ANY k' ≠ j, is (s.vertex k').1 i₁ = (s.vertex k').1 i₂?
                  -- No, only if we pick adjacent i, i+1 where ONE is p₂ and the other is not?
                  -- Wait: by s.step_mono m.succ: s.base i₁ + [s.perm.symm i₁ ≤ m+1] ≤ s.base i₂ + [s.perm.symm i₂ ≤ m+1]!
                  -- Since s.base i₁ = s.base i₂, if s.perm.symm i₁ ≤ m+1 then s.perm.symm i₂ ≤ m+1!
                  -- Here perm'.symm i₁ ≤ m ⇒ s.perm.symm i₁ ≤ m+1 ⇒ s.perm.symm i₂ ≤ m+1!
                  -- Since ¬ (perm'.symm i₂ ≤ m), we MUST have s.perm.symm i₂ = m.castSucc! (So i₂ = s.perm m.castSucc!)
                  -- And by s.base_mono / s.step_mono (m-1): if s.perm.symm i₁ < m, then s.perm.symm i₂ < m (Wait: if m > 0, s.step_mono (m-1) gives s.perm.symm i₂ ≤ m-1, contradiction!).
                  -- So s.perm.symm i₁ CANNOT be < m, hence perm'.symm i₁ = m.castSucc, so s.perm.symm i₁ = m.succ! (i.e. i₁ = s.perm m.succ!)
                  -- THEREFORE i₁ = s.perm m.succ AND i₂ = s.perm m.castSucc!
                  -- And for ANY k' ≠ j (meaning k'.1 ≤ m.1 or k'.1 ≥ m.1 + 2), BOTH m.castSucc and m.succ are either < k' or both ≥ k'!!
                  -- Wait: if m.1 + 1 = j.1, then for k'.1 ≤ m.1, neither m nor m+1 is < k' (except wait: m < m is false, m+1 < m is false)!
                  -- And for k'.1 ≥ m.1 + 2, both m < k' and m+1 < k' are true!
                  -- SO for EVERY k' ≠ j, (s.vertex k').1 i₁ = (s.vertex k').1 i₂!!
                  -- And since s.vertex k' is monotone and s.base i₁ = s.base i₁' = s.base i₂,
                  -- (s.vertex k').1 i₁ = (s.vertex k').1 i₁' for ALL k' ≠ j!!
                  have hi₂_eq : s.perm.symm i₂ = m.castSucc := by
                    have h1_le : (s.perm.symm i₁ : ℕ) ≤ m.1 + 1 := by
                      rw [hsymm_eq i₁] at h1_lt
                      have := Equiv.swap_apply_def m.castSucc m.succ (s.perm.symm i₁)
                      (split_ifs at this <;> simp_all); omega
                    have h2_le := s.step_mono m.succ h
                    simp only [show (s.perm.symm i₁ : ℕ) ≤ m.succ from h1_le, ↓reduceIte] at h2_le
                    have h2_le' : (s.perm.symm i₂ : ℕ) ≤ m.1 + 1 := by
                      by_contra hnot
                      simp only [show ¬ ((s.perm.symm i₂ : ℕ) ≤ m.succ) from hnot, ↓reduceIte, add_zero] at h2_le
                      omega
                    have h2_ne : s.perm.symm i₂ ≠ m.succ := by
                      intro heq
                      apply h2_not
                      rw [hsymm_eq i₂, heq, Equiv.swap_apply_right]
                    have h2_nlt : ¬ ((s.perm.symm i₂ : ℕ) < m.1) := by
                      intro hlt_m
                      apply h2_not
                      rw [hsymm_eq i₂]
                      have hne1 : s.perm.symm i₂ ≠ m.castSucc := fun h => by
                        simp only [Fin.ext_iff, Fin.val_castSucc] at h; omega
                      have hne2 : s.perm.symm i₂ ≠ m.succ := fun h => by
                        simp only [Fin.ext_iff, Fin.val_succ] at h; omega
                      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                      simp only [Fin.val_castSucc]
                      omega
                    have h2_ne' : (s.perm.symm i₂ : ℕ) ≠ m.1 + 1 :=
                      fun heq => h2_ne (Fin.ext (by simpa using heq))
                    ext; simp only [Fin.val_castSucc]; omega
                  have hi₁_eq : s.perm.symm i₁ = m.succ := by
                    by_contra hne
                    have h1_nlt : ¬ ((s.perm.symm i₁ : ℕ) < m.1) := by
                      intro hlt_m
                      have hm_pos : 0 < m.1 := by omega
                      have hstep_prev := s.step_mono ⟨m.1 - 1, by omega⟩ h
                      have h1_prev : (s.perm.symm i₁ : ℕ) ≤ (⟨m.1 - 1, by omega⟩ : Fin (n + 1)).1 := by
                        simp only; omega
                      have h2_prev : ¬ ((s.perm.symm i₂ : ℕ) ≤ (⟨m.1 - 1, by omega⟩ : Fin (n + 1)).1) := by
                        rw [hi₂_eq]; simp; omega
                      simp only [h1_prev, ↓reduceIte, h2_prev, add_zero] at hstep_prev
                      omega
                    by_cases heq1 : s.perm.symm i₁ = m.castSucc
                    · exact absurd (s.perm.symm.injective (heq1.trans hi₂_eq.symm)) (ne_of_lt hlt_i)
                    · rw [hsymm_eq i₁, Equiv.swap_apply_of_ne_of_ne heq1 hne] at h1_lt
                      simp only [Fin.val_castSucc] at h1_lt
                      have heq1' : (s.perm.symm i₁ : ℕ) ≠ m.1 :=
                        fun h => heq1 (Fin.ext (by simpa using h))
                      omega
                  have hcongr_k : ∀ k' : Fin (n + 2), k' ≠ j → (s.vertex k').1 i₁ = (s.vertex k').1 i₁' := by
                    intro k' hkj
                    have hv_eq : (s.vertex k').1 i₁ = (s.vertex k').1 i₂ := by
                      dsimp only [KuhnSimplex.vertex]
                      rw [hi₁_eq, hi₂_eq, hbase_eq]
                      have hiff : (m.succ : ℕ) < k'.1 ↔ (m.castSucc : ℕ) < k'.1 := by
                        have hne : k'.1 ≠ m.1 + 1 := fun heq => hkj (Fin.ext (by simp [m] at heq ⊢; omega))
                        simp only [Fin.val_succ, Fin.val_castSucc]
                        omega
                      simp only [Fin.val_succ, Fin.val_castSucc] at hiff ⊢
                      by_cases hm1 : m.1 + 1 < k'.1
                      · simp [hm1, hiff.mp hm1]
                      · simp [hm1, mt hiff.mpr hm1]
                    exact le_antisymm ((s.vertex k').mono hi₁_le) (hv_eq ▸ (s.vertex k').mono hi₁'_le)
                  obtain ⟨k', hkj, hk'⟩ := hdoor ⟨i₁.1 + 1, hlt1⟩
                  exact hci (s.vertex k') i₁ hlt1 (hcongr_k k' hkj) (by simpa using hk')
                · have h_eq : (fun i => s.base i + if (perm'.symm i : ℕ) ≤ k then 1 else 0) =
                      fun i => s.base i + if (s.perm.symm i : ℕ) ≤ k then 1 else 0 := by
                    ext i
                    rw [hsymm_eq i]
                    have hiff : (Equiv.swap m.castSucc m.succ (s.perm.symm i) : ℕ) ≤ k ↔ (s.perm.symm i : ℕ) ≤ k := by
                      have hne : k ≠ m.castSucc := hk
                      by_cases h1 : s.perm.symm i = m.castSucc
                      · rw [h1, Equiv.swap_apply_left]
                        simp only [Fin.val_succ, Fin.val_castSucc]
                        have : k.1 ≠ m.1 := fun heq => hne (Fin.ext heq)
                        omega
                      · by_cases h2 : s.perm.symm i = m.succ
                        · rw [h2, Equiv.swap_apply_right]
                          simp only [Fin.val_succ, Fin.val_castSucc]
                          have : k.1 ≠ m.1 := fun heq => hne (Fin.ext heq)
                          omega
                        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                    simp [hiff]
                  rw [h_eq]; exact s.step_mono k h
              top_le := s.top_le }
          have hv_eq : ∀ k : Fin (n + 2), k ≠ j → s'.vertex k = s.vertex k := by
            intro k hkj
            ext i
            dsimp only [KuhnSimplex.vertex, s']
            rw [hsymm_eq i]
            have hiff : (Equiv.swap m.castSucc m.succ (s.perm.symm i) : ℕ) < k ↔ (s.perm.symm i : ℕ) < k := by
              have hne : k.1 ≠ m.1 + 1 := fun heq => hkj (Fin.ext (by simp [m] at heq ⊢; omega))
              by_cases h1 : s.perm.symm i = m.castSucc
              · rw [h1, Equiv.swap_apply_left]
                simp only [Fin.val_succ, Fin.val_castSucc]; omega
              · by_cases h2 : s.perm.symm i = m.succ
                · rw [h2, Equiv.swap_apply_right]
                  simp only [Fin.val_succ, Fin.val_castSucc]; omega
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            simp [hiff]
          ⟨⟨s', j⟩, fun i => by
            obtain ⟨k, hkj, hk⟩ := hdoor i
            refine ⟨k, hkj, ?_⟩
            rw [hv_eq k hkj]; exact hk,
           fun ⟨hj, _⟩ => hj0 hj⟩
      have hflip_ne : ∀ x : IntDoor, flip x ≠ x := by
        rintro ⟨⟨s, j⟩, hdoor, hnot⟩ h
        dsimp only [flip] at h
        by_cases hj0 : j = 0
        · rw [dite_eq_left hj0] at h
          have hv := congrArg (fun x => x.1.2.1) h
          simp [hj0] at hv
        · rw [dite_eq_right hj0] at h
          by_cases hjlast : j = Fin.last (n + 1)
          · rw [dite_eq_left hjlast] at h
            have hv := congrArg (fun x => x.1.2.1) h
            simp [hjlast] at hv
          · rw [dite_eq_right hjlast] at h
            have hp := congrArg (fun x => x.1.1.perm) h
            have hm := congrArg (fun x => x ⟨j.1 - 1, by omega⟩) hp
            simp only [Equiv.trans_apply] at hm
            have hval := congrArg Fin.val (s.perm.injective hm)
            simp at hval
      have hneg1 : ∀ m : ℕ, (Equiv.addRight (-1 : Fin (m + 1)) 0 : Fin (m + 1)) = Fin.last m := fun m => by
        ext; change ((0 + (-1 : Fin (m + 1)) : Fin (m + 1)) : ℕ) = m
        rw [zero_add, Fin.val_neg]
        rcases m with _ | m' <;> simp [Nat.mod_eq_of_lt]
      have hflip_invol : ∀ x : IntDoor, flip (flip x) = x := by
        rintro ⟨⟨s, j⟩, hdoor, hnot⟩
        by_cases hj0 : j = 0
        · conv_lhs => arg 1; dsimp only [flip]; rw [dite_eq_left hj0]
          dsimp only [flip]
          have hne0 : Fin.last (n + 1) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
          rw [dite_eq_right hne0, dite_eq_left rfl]
          refine Subtype.ext (Prod.ext (KuhnSimplex.ext ?_ ?_) hj0.symm)
          · ext i
            by_cases hi : i = s.perm 0
            · subst hi
              have hlast1 : (Equiv.addRight (1 : Fin (n + 1))) (Fin.last n) = 0 := by
                ext; simp [Equiv.addRight]
              simp [Equiv.trans_apply, hlast1]
            · have hne : i ≠ s.perm (Equiv.addRight 1 (Fin.last n)) := by
                intro heq; apply hi; rw [heq]; congr 1
                ext; simp [Equiv.addRight]
              simp [hi]
          · ext k
            congr 1
            dsimp only [Equiv.trans_apply]
            change s.perm (k + (-1 : Fin (n + 1)) + 1) = s.perm k
            simp
        · by_cases hjlast : j = Fin.last (n + 1)
          · conv_lhs => arg 1; dsimp only [flip]; rw [dite_eq_right hj0, dite_eq_left hjlast]
            dsimp only [flip]
            rw [dite_eq_left rfl]
            refine Subtype.ext (Prod.ext (KuhnSimplex.ext ?_ ?_) hjlast.symm)
            · ext i
              by_cases hi : i = s.perm (Fin.last n)
              · subst hi
                have hpos := hbot_pos s (hjlast ▸ hdoor)
                simp [hneg1 n]; omega
              · simp [hi, hneg1 n]
            · ext k
              congr 1
              dsimp only [Equiv.trans_apply]
              change s.perm (k + (1 : Fin (n + 1)) + (-1 : Fin (n + 1))) = s.perm k
              simp
          · conv_lhs => arg 1; dsimp only [flip]; rw [dite_eq_right hj0, dite_eq_right hjlast]
            dsimp only [flip]
            rw [dite_eq_right hj0, dite_eq_right hjlast]
            refine Subtype.ext (Prod.ext (KuhnSimplex.ext rfl ?_) rfl)
            ext k
            simp [Equiv.trans_apply, Equiv.swap_apply_self]
      have hint_even : Even (Fintype.card IntDoor) :=
        even_card_of_fixedPointFree_invol flip hflip_invol hflip_ne
      -- 3. Combine parities: card DoorPair = card IntDoor + card TopDoor
      have hdoor_split : Fintype.card DoorPair = Fintype.card IntDoor + Fintype.card TopDoor := by
        classical
        have h1 : Fintype.card { p : DoorPair // ¬ OnTop p.1.1 p.1.2 } = Fintype.card IntDoor :=
          Fintype.card_congr
            { toFun := fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩
              invFun := fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }
        have h2 : Fintype.card { p : DoorPair // OnTop p.1.1 p.1.2 } = Fintype.card TopDoor :=
          Fintype.card_congr
            { toFun := fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩
              invFun := fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }
        have hsum := Fintype.card_congr (Equiv.sumCompl (fun p : DoorPair => OnTop p.1.1 p.1.2))
        rw [Fintype.card_sum, h2, h1, add_comm] at hsum
        exact hsum.symm
      have hdoor_odd : Odd (Fintype.card DoorPair) := by
        rw [hdoor_split]
        exact hint_even.add_odd htop_odd
      have hdoor_sum : Fintype.card DoorPair =
          ∑ s : KuhnSimplex (n + 1) N, Fintype.card { j : Fin (n + 2) // s.IsDoor c j } := by
        let e : DoorPair ≃ Σ s : KuhnSimplex (n + 1) N, { j : Fin (n + 2) // s.IsDoor c j } :=
          { toFun := fun ⟨⟨s, j⟩, hj⟩ => ⟨s, ⟨j, hj⟩⟩
            invFun := fun ⟨s, ⟨j, hj⟩⟩ => ⟨⟨s, j⟩, hj⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        rw [Fintype.card_congr e, Fintype.card_sigma]
      have hmod : (Fintype.card DoorPair) % 2 =
          (Fintype.card { s : KuhnSimplex (n + 1) N // s.IsRainbow c }) % 2 := by
        rw [hdoor_sum, Finset.sum_nat_mod]
        have hsum_eq : ∑ s : KuhnSimplex (n + 1) N, Fintype.card { j : Fin (n + 2) // s.IsDoor c j } % 2 =
            ∑ s : KuhnSimplex (n + 1) N, if s.IsRainbow c then 1 else 0 :=
          Finset.sum_congr rfl fun s _ => door_card_parity c s
        rw [hsum_eq, Finset.sum_boole]
        have hcard_rain : (Finset.univ.filter (fun s : KuhnSimplex (n + 1) N => s.IsRainbow c)).card =
            Fintype.card { s : KuhnSimplex (n + 1) N // s.IsRainbow c } := by
          rw [Fintype.card_subtype]
        rw [hcard_rain]
        simp only [Nat.cast_id]
      rw [Nat.odd_iff] at hdoor_odd ⊢
      omega

private theorem sperner_kuhn {n N : ℕ} (hN : 1 ≤ N)
    (c : GridPoint n N → Fin (n + 1))
    (hc0 : ∀ (hn : 0 < n) (z : GridPoint n N), z.val ⟨0, hn⟩ = 0 → c z ≠ 0)
    (hci : ∀ z : GridPoint n N, ∀ i : Fin n,
      (h : (i : ℕ) + 1 < n) → z.val i = z.val ⟨i + 1, h⟩ → c z ≠ ⟨i + 1, by omega⟩)
    (hcn : ∀ (hn : 0 < n) (z : GridPoint n N),
      z.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = N → c z ≠ ⟨n, Nat.lt_succ_self n⟩) :
    ∃ s : KuhnSimplex n N, s.IsRainbow c := by
  have hodd := sperner_kuhn_odd hN c hc0 hci hcn
  have hpos : 0 < Fintype.card { s : KuhnSimplex n N // s.IsRainbow c } :=
    Nat.pos_of_ne_zero (fun h => by rw [h] at hodd; exact Nat.not_odd_zero hodd)
  obtain ⟨⟨s, hs⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨s, hs⟩

private noncomputable def simplexSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }

private lemma isCompact_simplexSet (n : ℕ) : IsCompact (simplexSet n) := by
  have hsub : simplexSet n ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hw0, hw1⟩ i _
    refine ⟨hw0 i, ?_⟩
    rw [← hw1]
    exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
  have hclosed1 : IsClosed { w : Fin (n + 1) → ℝ | ∀ i, 0 ≤ w i } := by
    have : { w : Fin (n + 1) → ℝ | ∀ i, 0 ≤ w i } = ⋂ i : Fin (n + 1), { w | 0 ≤ w i } := by
      ext w; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hclosed2 : IsClosed { w : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), w i = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  have hclosed : IsClosed (simplexSet n) := hclosed1.inter hclosed2
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hclosed hsub

private def zExt {n N : ℕ} (z : GridPoint n N) (k : ℕ) : ℕ :=
  if hk0 : k = 0 then 0 else if h : k ≤ n then z.val ⟨k - 1, by omega⟩ else N

private lemma zExt_mono {n N : ℕ} (z : GridPoint n N) {a b : ℕ} (hab : a ≤ b) : zExt z a ≤ zExt z b := by
  by_cases ha0 : a = 0
  · simp [zExt, ha0]
  · have hb0 : b ≠ 0 := by omega
    by_cases ha_le : a ≤ n
    · by_cases hb_le : b ≤ n
      · simp [zExt, ha0, hb0, ha_le, hb_le]
        exact z.mono (Fin.mk_le_mk.mpr (by omega))
      · simp [zExt, ha0, hb0, ha_le, hb_le]
        exact z.le_N _
    · have hb_le : ¬ (b ≤ n) := by omega
      simp [zExt, ha0, hb0, ha_le, hb_le]

private noncomputable def gridToSimplex {n N : ℕ} (z : GridPoint n N) : Fin (n + 1) → ℝ :=
  fun i => ((zExt z (i.1 + 1) : ℝ) - (zExt z i.1 : ℝ)) / (N : ℝ)

private lemma gridToSimplex_mem {n N : ℕ} (hN : 1 ≤ N) (z : GridPoint n N) :
    gridToSimplex z ∈ simplexSet n := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun i => ?_, ?_⟩
  · apply div_nonneg _ hNpos.le
    have hle : zExt z i.1 ≤ zExt z (i.1 + 1) := zExt_mono z (Nat.le_succ _)
    have hle' : (zExt z i.1 : ℝ) ≤ (zExt z (i.1 + 1) : ℝ) := Nat.cast_le.mpr hle
    linarith
  · simp only [gridToSimplex, ← Finset.sum_div]
    have hsum : ∑ i : Fin (n + 1), ((zExt z (i.1 + 1) : ℝ) - (zExt z i.1 : ℝ)) =
        (zExt z (n + 1) : ℝ) - (zExt z 0 : ℝ) := by
      have h1 : ∀ m : ℕ, ∑ i : Fin m, ((zExt z (i.1 + 1) : ℝ) - (zExt z i.1 : ℝ)) =
          (zExt z m : ℝ) - (zExt z 0 : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihm]
            ring
      exact h1 (n + 1)
    rw [hsum]
    have h0 : zExt z 0 = 0 := by simp [zExt]
    have hn1 : zExt z (n + 1) = N := by simp [zExt]
    rw [h0, hn1]
    simp [hNpos.ne']

private lemma gridToSimplex_simplex_dist {n N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex n N)
    (k₁ k₂ : Fin (n + 1)) :
    ‖gridToSimplex (s.vertex k₁) - gridToSimplex (s.vertex k₂)‖ ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hzExt_diff : ∀ m : ℕ, |(zExt (s.vertex k₁) m : ℝ) - (zExt (s.vertex k₂) m : ℝ)| ≤ 1 := by
    intro m
    dsimp only [zExt]
    split_ifs with h0 hm
    · simp
    · have h1 : s.base ⟨m - 1, by omega⟩ ≤ (s.vertex k₁).val ⟨m - 1, by omega⟩ := by
        dsimp only [KuhnSimplex.vertex]; split_ifs <;> omega
      have h2 : (s.vertex k₁).val ⟨m - 1, by omega⟩ ≤ s.base ⟨m - 1, by omega⟩ + 1 := by
        dsimp only [KuhnSimplex.vertex]; split_ifs <;> omega
      have h3 : s.base ⟨m - 1, by omega⟩ ≤ (s.vertex k₂).val ⟨m - 1, by omega⟩ := by
        dsimp only [KuhnSimplex.vertex]; split_ifs <;> omega
      have h4 : (s.vertex k₂).val ⟨m - 1, by omega⟩ ≤ s.base ⟨m - 1, by omega⟩ + 1 := by
        dsimp only [KuhnSimplex.vertex]; split_ifs <;> omega
      rw [abs_le]
      constructor <;> {
        have h1' : (s.base ⟨m - 1, by omega⟩ : ℝ) ≤ ((s.vertex k₁).val ⟨m - 1, by omega⟩ : ℝ) := Nat.cast_le.mpr h1
        have h2' : ((s.vertex k₁).val ⟨m - 1, by omega⟩ : ℝ) ≤ (s.base ⟨m - 1, by omega⟩ : ℝ) + 1 := by exact_mod_cast h2
        have h3' : (s.base ⟨m - 1, by omega⟩ : ℝ) ≤ ((s.vertex k₂).val ⟨m - 1, by omega⟩ : ℝ) := Nat.cast_le.mpr h3
        have h4' : ((s.vertex k₂).val ⟨m - 1, by omega⟩ : ℝ) ≤ (s.base ⟨m - 1, by omega⟩ : ℝ) + 1 := by exact_mod_cast h4
        linarith
      }
    · simp
  have h1 := hzExt_diff (i.1 + 1)
  have h2 := hzExt_diff i.1
  dsimp only [gridToSimplex]
  have heq : ((zExt (s.vertex k₁) (i.1 + 1) : ℝ) - (zExt (s.vertex k₁) i.1 : ℝ)) / (N : ℝ) -
      ((zExt (s.vertex k₂) (i.1 + 1) : ℝ) - (zExt (s.vertex k₂) i.1 : ℝ)) / (N : ℝ) =
      (((zExt (s.vertex k₁) (i.1 + 1) : ℝ) - (zExt (s.vertex k₂) (i.1 + 1) : ℝ)) -
       ((zExt (s.vertex k₁) i.1 : ℝ) - (zExt (s.vertex k₂) i.1 : ℝ))) / (N : ℝ) := by ring
  rw [heq, abs_div, abs_of_pos hNpos]
  apply div_le_div_of_nonneg_right _ hNpos.le
  calc |((zExt (s.vertex k₁) (i.1 + 1) : ℝ) - (zExt (s.vertex k₂) (i.1 + 1) : ℝ)) -
        ((zExt (s.vertex k₁) i.1 : ℝ) - (zExt (s.vertex k₂) i.1 : ℝ))|
      ≤ |(zExt (s.vertex k₁) (i.1 + 1) : ℝ) - (zExt (s.vertex k₂) (i.1 + 1) : ℝ)| +
        |(zExt (s.vertex k₁) i.1 : ℝ) - (zExt (s.vertex k₂) i.1 : ℝ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private theorem brouwer_fixed_point_simplex (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (hf_cont : ContinuousOn f (simplexSet n))
    (hf_map : ∀ w ∈ simplexSet n, f w ∈ simplexSet n) :
    ∃ w ∈ simplexSet n, f w = w := by
  by_contra hno
  push Not at hno
  have h_exists_lt : ∀ w ∈ simplexSet n, ∃ i : Fin (n + 1), f w i < w i := by
    intro w hw
    by_contra hge
    push Not at hge
    apply hno w hw
    ext i
    by_contra hne
    have hgt : w i < f w i := lt_of_le_of_ne (hge i) (Ne.symm hne)
    have hsum_lt : ∑ j : Fin (n + 1), w j < ∑ j : Fin (n + 1), f w j :=
      Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
    rw [hw.2, (hf_map w hw).2] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  have hrain_seq : ∀ N : ℕ, 1 ≤ N →
      ∃ v : Fin (n + 1) → Fin (n + 1) → ℝ,
        (∀ i, v i ∈ simplexSet n) ∧
        (∀ i, f (v i) i < v i i) ∧
        (∀ i j, ‖v i - v j‖ ≤ 2 / (N : ℝ)) := by
    intro N hN
    classical
    let c : GridPoint n N → Fin (n + 1) := fun z =>
      (h_exists_lt (gridToSimplex z) (gridToSimplex_mem hN z)).choose
    have h_pos_coord : ∀ z : GridPoint n N, f (gridToSimplex z) (c z) < gridToSimplex z (c z) :=
      fun z => (h_exists_lt (gridToSimplex z) (gridToSimplex_mem hN z)).choose_spec
    have hc_pos : ∀ z : GridPoint n N, 0 < gridToSimplex z (c z) := by
      intro z
      have hlt := h_pos_coord z
      have hge0 : 0 ≤ f (gridToSimplex z) (c z) := (hf_map _ (gridToSimplex_mem hN z)).1 (c z)
      linarith
    have hc0 : ∀ (hn : 0 < n) (z : GridPoint n N), z.val ⟨0, hn⟩ = 0 → c z ≠ 0 := by
      intro hn z hz hcz
      have hpos := hc_pos z
      rw [hcz] at hpos
      simp only [gridToSimplex, Fin.val_zero, zero_add, zExt] at hpos
      have h1 : (1 : ℕ) ≤ n := hn
      simp only [Nat.one_ne_zero, h1, ↓reduceDIte, hz, Nat.cast_zero, sub_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hci : ∀ z : GridPoint n N, ∀ i : Fin n,
        (h : (i : ℕ) + 1 < n) → z.val i = z.val ⟨i + 1, h⟩ → c z ≠ ⟨i + 1, by omega⟩ := by
      intro z i h hzeq hcz
      have hpos := hc_pos z
      rw [hcz] at hpos
      simp only [gridToSimplex, zExt] at hpos
      have h1 : (i : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
      have h2 : (i : ℕ) + 1 ≤ n := by omega
      have h3 : (i : ℕ) + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have h4 : (i : ℕ) + 1 + 1 ≤ n := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel] at hpos
      have hzeq' : (z.val ⟨i.1 + 1, h⟩ : ℝ) = (z.val i : ℝ) := by exact_mod_cast hzeq.symm
      simp only [Fin.eta] at hpos
      rw [hzeq', sub_self, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hcn : ∀ (hn : 0 < n) (z : GridPoint n N),
        z.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = N → c z ≠ ⟨n, Nat.lt_succ_self n⟩ := by
      intro hn z hz hcz
      have hpos := hc_pos z
      rw [hcz] at hpos
      simp only [gridToSimplex, zExt] at hpos
      have h1 : ¬ (n + 1 ≤ n) := by omega
      have h2 : n ≠ 0 := hn.ne'
      have h3 : n ≤ n := le_rfl
      simp only [Nat.succ_ne_zero, h1, ↓reduceDIte, h2, h3, hz, sub_self, zero_div] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨s, hs⟩ := sperner_kuhn hN c hc0 hci hcn
    choose k hk using hs
    refine ⟨fun i => gridToSimplex (s.vertex (k i)), fun i => gridToSimplex_mem hN _, fun i => ?_,
      fun i j => gridToSimplex_simplex_dist hN s (k i) (k j)⟩
    have hlt := h_pos_coord (s.vertex (k i))
    have hki : c (s.vertex (k i)) = i := hk i
    rwa [hki] at hlt
  choose v hv_mem hv_lt hv_dist using fun N => hrain_seq (N + 1) (Nat.succ_pos N)
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_simplexSet n).tendsto_subseq (fun N => hv_mem N 0)
  have h_tend_i : ∀ i : Fin (n + 1),
      Filter.Tendsto (fun k => v (φ k) i) Filter.atTop (nhds w) := by
    intro i
    have hdiff : Filter.Tendsto (fun k => v (φ k) i - v (φ k) 0) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => hv_dist (φ k) i 0) ?_
      have h1 : Filter.Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => by
          obtain ⟨K, hK⟩ := exists_nat_gt b
          refine ⟨K, fun k hk => ?_⟩
          have hle : K ≤ φ k := hk.trans (hφ_mono.id_le k)
          have : (b : ℝ) < (K : ℝ) := hK
          have : (K : ℝ) ≤ (φ k + 1 : ℕ) := by exact_mod_cast le_trans hle (Nat.le_succ _)
          linarith
      exact tendsto_const_nhds.div_atTop h1
    simpa using hdiff.add hφ_tend
  have h_le_all : ∀ i : Fin (n + 1), f w i ≤ w i := by
    intro i
    have hf_tend : Filter.Tendsto (fun k => f (v (φ k) i) i) Filter.atTop (nhds (f w i)) := by
      have hcont_i : ContinuousWithinAt (fun x => f x i) (simplexSet n) w :=
        (continuous_apply i).continuousAt.comp_continuousWithinAt (hf_cont w hw_mem)
      exact hcont_i.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h_tend_i i)
        (Filter.Eventually.of_forall fun k => hv_mem (φ k) i))
    have hw_tend : Filter.Tendsto (fun k => v (φ k) i i) Filter.atTop (nhds (w i)) :=
      (continuous_apply i).continuousAt.tendsto.comp (h_tend_i i)
    exact le_of_tendsto_of_tendsto' hf_tend hw_tend fun k => (hv_lt (φ k) i).le
  apply hno w hw_mem
  ext i
  by_contra hne
  have hlt : f w i < w i := lt_of_le_of_ne (h_le_all i) hne
  have hsum_lt : ∑ j : Fin (n + 1), f w j < ∑ j : Fin (n + 1), w j :=
    Finset.sum_lt_sum (fun j _ => h_le_all j) ⟨i, Finset.mem_univ i, hlt⟩
  rw [hw_mem.2, (hf_map w hw_mem).2] at hsum_lt
  exact lt_irrefl 1 hsum_lt

private lemma brouwer_fixed_point_closedBall (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf_cont : ContinuousOn f (Metric.closedBall 0 R))
    (hf_map : ∀ x ∈ Metric.closedBall 0 R, f x ∈ Metric.closedBall 0 R) :
    ∃ x ∈ Metric.closedBall 0 R, f x = x := by
  cases n with
  | zero =>
      refine ⟨0, Metric.mem_closedBall_self hR.le, Subsingleton.elim _ _⟩
  | succ m =>
      let M : ℝ := (m + 2 : ℝ) * (2 * R) + 1
      have hMpos : 0 < M := by positivity
      let Φ : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 2) → ℝ := fun x i =>
        let wlast : ℝ := (1 - (∑ j : Fin (m + 1), x j) / M) / (m + 2 : ℝ)
        if h : i.1 < m + 1 then wlast + x ⟨i.1, h⟩ / M else wlast
      let Ψ : (Fin (m + 2) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun w =>
        (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (fun j => M * (w j.castSucc - w (Fin.last (m + 1))))
      have hΨΦ : ∀ x, Ψ (Φ x) = x := by
        intro x
        ext j
        simp only [Ψ, Φ, WithLp.equiv_symm_apply, Fin.val_castSucc, j.isLt, ↓reduceDIte,
          Fin.val_last, lt_self_iff_false, Fin.eta]
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hMpos.ne']
      have hΦ_mem : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R, Φ x ∈ simplexSet (m + 1) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hcoord : ∀ j : Fin (m + 1), |x j| ≤ R := fun j =>
          (PiLp.norm_apply_le x j).trans hx
        have hsum_abs : |∑ j : Fin (m + 1), x j| ≤ (m + 1 : ℝ) * R := by
          calc |∑ j : Fin (m + 1), x j|
              ≤ ∑ j : Fin (m + 1), |x j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin (m + 1), R := Finset.sum_le_sum fun j _ => hcoord j
            _ = (m + 1 : ℝ) * R := by simp
        have hM_bound1 : (m + 1 : ℝ) * R / M ≤ 1 / 2 := by
          rw [div_le_iff₀ hMpos]
          dsimp only [M]
          nlinarith
        have hM_bound2 : R / M ≤ 1 / (2 * (m + 2 : ℝ)) := by
          rw [div_le_div_iff₀ hMpos (by positivity)]
          dsimp only [M]
          nlinarith
        have hwlast : 1 / (2 * (m + 2 : ℝ)) ≤ (1 - (∑ j : Fin (m + 1), x j) / M) / (m + 2 : ℝ) := by
          have h1 : (∑ j : Fin (m + 1), x j) / M ≤ 1 / 2 := by
            have := (abs_le.mp hsum_abs).2
            calc (∑ j : Fin (m + 1), x j) / M ≤ ((m + 1 : ℝ) * R) / M := div_le_div_of_nonneg_right this hMpos.le
              _ ≤ 1 / 2 := hM_bound1
          have h2 : 1 / 2 ≤ 1 - (∑ j : Fin (m + 1), x j) / M := by linarith
          calc 1 / (2 * (m + 2 : ℝ)) = (1 / 2) / (m + 2 : ℝ) := by field_simp
            _ ≤ (1 - (∑ j : Fin (m + 1), x j) / M) / (m + 2 : ℝ) :=
              div_le_div_of_nonneg_right h2 (by positivity)
        refine ⟨fun i => ?_, ?_⟩
        · dsimp only [Φ]
          split_ifs with hi
          · have h3 : -(R / M) ≤ x ⟨i.1, hi⟩ / M := by
              have := (abs_le.mp (hcoord ⟨i.1, hi⟩)).1
              rw [← neg_div]
              exact div_le_div_of_nonneg_right this hMpos.le
            linarith
          · linarith [show (0 : ℝ) < 1 / (2 * (m + 2 : ℝ)) by positivity]
        · rw [Fin.sum_univ_castSucc]
          simp only [Φ, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, Fin.eta]
          have hsum_eq : ∑ j : Fin (m + 1), ((1 - (∑ k : Fin (m + 1), x k) / M) / (m + 2 : ℝ) + x j / M) =
              ((m : ℝ) + 1) * ((1 - (∑ k : Fin (m + 1), x k) / M) / (m + 2 : ℝ)) + (∑ j : Fin (m + 1), x j) / M := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_div]
            push_cast; ring
          rw [hsum_eq]
          have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
          field_simp [hm2, hMpos.ne']
          ring
      let ret : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun y =>
        (min 1 (R / max R ‖y‖)) • y
      have hret_mem : ∀ y, ret y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R := by
        intro y
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg]
        · by_cases hy : ‖y‖ ≤ R
          · have hmax : max R ‖y‖ = R := max_eq_left hy
            rw [hmax, div_self hR.ne', min_self, one_mul]
            exact hy
          · push Not at hy
            have hmax : max R ‖y‖ = ‖y‖ := max_eq_right hy.le
            rw [hmax, min_eq_right ((div_le_one (hR.trans hy)).mpr hy.le), div_mul_cancel₀ _ (hR.trans hy).ne']
        · exact le_min zero_le_one (div_nonneg hR.le (le_max_of_le_left hR.le))
      have hret_eq : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ret y = y := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        simp [ret, max_eq_left hy, div_self hR.ne']
      have hret_cont : Continuous ret :=
        Continuous.smul
          (continuous_const.min (continuous_const.div (continuous_const.max continuous_norm)
            fun y => ne_of_gt (lt_of_lt_of_le hR (le_max_left _ _))))
          continuous_id
      have hΦ_cont : Continuous Φ := by
        rw [continuous_pi_iff]
        intro i
        have hwlast : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
            (1 - (∑ j : Fin (m + 1), x j) / M) / (m + 2 : ℝ)) := by
          have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ∑ j : Fin (m + 1), x j) := by
            fun_prop
          exact (continuous_const.sub (hsum_cont.div_const M)).div_const _
        dsimp only [Φ]
        by_cases hi : i.1 < m + 1
        · simp only [dite_eq_left hi]
          exact hwlast.add ((PiLp.continuous_apply 2 (fun _ => ℝ) (⟨i.1, hi⟩ : Fin (m + 1))).div_const M)
        · simp only [dite_eq_right hi]
          exact hwlast
      have hΨ_cont : Continuous Ψ :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp <|
          continuous_pi fun j =>
            continuous_const.mul ((continuous_apply j.castSucc).sub (continuous_apply (Fin.last (m + 1))))
      let g : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) := fun w => Φ (f (ret (Ψ w)))
      have hg_cont : ContinuousOn g (simplexSet (m + 1)) :=
        hΦ_cont.continuousOn.comp
          (hf_cont.comp (hret_cont.continuousOn.comp hΨ_cont.continuousOn fun _ _ => Set.mem_univ _)
            fun w _ => hret_mem (Ψ w))
          fun _ _ => Set.mem_univ _
      have hg_map : ∀ w ∈ simplexSet (m + 1), g w ∈ simplexSet (m + 1) :=
        fun w _ => hΦ_mem _ (hf_map _ (hret_mem _))
      obtain ⟨w, _, hgw⟩ := brouwer_fixed_point_simplex (m + 1) g hg_cont hg_map
      have hfx_eq : f (ret (Ψ w)) = Ψ w := by
        have h1 : Ψ (g w) = Ψ w := congrArg Ψ hgw
        simpa [g, hΨΦ] using h1
      have hΨ_mem : Ψ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R := by
        rw [← hfx_eq]
        exact hf_map _ (hret_mem _)
      refine ⟨Ψ w, hΨ_mem, ?_⟩
      conv_lhs => rw [← hret_eq (Ψ w) hΨ_mem]
      exact hfx_eq

private lemma acute_angle_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {R : ℝ} (hR : 0 < R) (g : V → V)
    (hg_cont : ContinuousOn g (Metric.closedBall 0 R))
    (hg_acute : ∀ x : V, ‖x‖ = R → 0 ≤ inner ℝ (g x) x) :
    ∃ x ∈ Metric.closedBall (0 : V) R, g x = 0 := by
  let e := stdOrthonormalBasis ℝ V
  let n := Module.finrank ℝ V
  let g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => e.repr (g (e.repr.symm x))
  have hg'_cont : ContinuousOn g' (Metric.closedBall 0 R) := by
    refine e.repr.continuous.continuousOn.comp (hg_cont.comp e.repr.symm.continuous.continuousOn ?_)
      fun _ _ => Set.mem_univ _
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right, e.repr.symm.norm_map] using hx
  by_contra hno
  push Not at hno
  have hg'_ne : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, g' x ≠ 0 := by
    intro x hx h0
    apply hno (e.repr.symm x)
    · simpa [Metric.mem_closedBall, dist_zero_right, e.repr.symm.norm_map] using hx
    · exact e.repr.injective (by simpa [g'] using h0)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => (-(R / ‖g' x‖)) • g' x
  have hf_cont : ContinuousOn f (Metric.closedBall 0 R) := by
    have hcoeff : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => -(R / ‖g' x‖)) (Metric.closedBall 0 R) := by
      refine ContinuousOn.neg (continuousOn_const.div hg'_cont.norm ?_)
      intro x hx
      exact norm_ne_zero_iff.mpr (hg'_ne x hx)
    exact hcoeff.smul hg'_cont
  have hf_map : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      f x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg
      (div_nonneg hR.le (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hg'_ne x hx))]
  obtain ⟨x, hx_mem, hfx⟩ := brouwer_fixed_point_closedBall n R hR f hf_cont hf_map
  have hx_norm : ‖x‖ = R := by
    rw [← hfx, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hg'_ne x hx_mem))]
  have hacute : 0 ≤ inner ℝ (g' x) x := by
    have heq : inner ℝ (g' x) x = inner ℝ (g (e.repr.symm x)) (e.repr.symm x) := by
      dsimp only [g']
      rw [← e.repr.apply_symm_apply x]
      simpa using (e.repr.symm.inner_map_map (e.repr (g (e.repr.symm x))) x).symm
    rw [heq]
    exact hg_acute (e.repr.symm x) (by simpa [e.repr.symm.norm_map] using hx_norm)
  have hneg : inner ℝ (g' x) x < 0 := by
    calc inner ℝ (g' x) x = inner ℝ (g' x) (f x) := by rw [hfx]
      _ = inner ℝ (g' x) ((-(R / ‖g' x‖)) • g' x) := rfl
      _ = -(R / ‖g' x‖) * inner ℝ (g' x) (g' x) := inner_smul_right _ _ _
      _ = -(R / ‖g' x‖) * ‖g' x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = -(R * ‖g' x‖) := by
          have hn : ‖g' x‖ ≠ 0 := norm_ne_zero_iff.mpr (hg'_ne x hx_mem)
          field_simp [hn]
      _ < 0 := neg_lt_zero.mpr (mul_pos hR (norm_pos_iff.mpr (hg'_ne x hx_mem)))
  linarith

end Brouwer

section FiniteDimContinuity

private lemma monotone_fin_dim_locally_bounded {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (g : V → V) (hg_mono : ∀ x y : V, 0 ≤ inner ℝ (g x - g y) (x - y))
    (x₀ : V) :
    ∃ r > 0, ∃ M : ℝ, ∀ x ∈ Metric.closedBall x₀ r, ‖g x‖ ≤ M := by
  let e := stdOrthonormalBasis ℝ V
  let n := Module.finrank ℝ V
  let r : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hrpos : 0 < r := by positivity
  by_cases hn : n = 0
  · refine ⟨1, zero_lt_one, ‖g x₀‖, fun x _ => ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hn
    rw [Subsingleton.elim x x₀]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let j0 : Fin n := ⟨0, hn_pos⟩
    let M₁ : ℝ := max ‖g x₀‖
      (Finset.univ.sup' ⟨j0, Finset.mem_univ j0⟩ fun j : Fin n =>
        max ‖g (x₀ + e j)‖ ‖g (x₀ - e j)‖)
    have hM₁_nonneg : 0 ≤ M₁ := le_trans (norm_nonneg _) (le_max_left _ _)
    have hM₁_pos : ∀ j : Fin n, ‖g (x₀ + e j)‖ ≤ M₁ := fun j =>
      le_trans (le_max_left _ _)
        (le_trans (Finset.le_sup' (fun j => max ‖g (x₀ + e j)‖ ‖g (x₀ - e j)‖) (Finset.mem_univ j))
          (le_max_right _ _))
    have hM₁_neg : ∀ j : Fin n, ‖g (x₀ - e j)‖ ≤ M₁ := fun j =>
      le_trans (le_max_right _ _)
        (le_trans (Finset.le_sup' (fun j => max ‖g (x₀ + e j)‖ ‖g (x₀ - e j)‖) (Finset.mem_univ j))
          (le_max_right _ _))
    refine ⟨r, hrpos, 2 * M₁ / r, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hr_le_one : r ≤ 1 := by
      dsimp only [r]
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ n by positivity]
    have h_inner_bound : ∀ u : V, ‖u‖ ≤ r → inner ℝ (g x) u ≤ 2 * M₁ := by
      intro u hu
      let z : V := (x - x₀) + u
      have hz_norm : ‖z‖ ≤ 1 / ((n : ℝ) + 1) := by
        calc ‖(x - x₀) + u‖ ≤ ‖x - x₀‖ + ‖u‖ := norm_add_le _ _
          _ ≤ r + r := add_le_add hx hu
          _ = 1 / ((n : ℝ) + 1) := by dsimp only [r]; field_simp; ring
      let d : Fin n → ℝ := fun j => inner ℝ (e j) z
      have hd_abs : ∀ j : Fin n, |d j| ≤ 1 / ((n : ℝ) + 1) := fun j => by
        calc |inner ℝ (e j) z| ≤ ‖e j‖ * ‖z‖ := abs_real_inner_le_norm _ _
          _ = 1 * ‖z‖ := by rw [e.orthonormal.1 j]
          _ = ‖z‖ := one_mul _
          _ ≤ 1 / ((n : ℝ) + 1) := hz_norm
      have hd_sum : ∑ j : Fin n, |d j| ≤ 1 := by
        calc ∑ j : Fin n, |d j| ≤ ∑ _j : Fin n, (1 / ((n : ℝ) + 1)) :=
              Finset.sum_le_sum fun j _ => hd_abs j
          _ = (n : ℝ) / ((n : ℝ) + 1) := by simp [div_eq_mul_inv]
          _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hz_repr : z = ∑ j : Fin n, d j • e j := by
        simpa [d] using (e.sum_repr' z).symm
      let p : Fin n → V := fun j => x₀ + (if 0 ≤ d j then (1 : ℝ) else -1) • e j
      have hp_norm : ∀ j : Fin n, ‖g (p j)‖ ≤ M₁ := fun j => by
        dsimp only [p]
        split_ifs
        · simpa using hM₁_pos j
        · simpa [sub_eq_add_neg] using hM₁_neg j
      have hp_dist : ∀ j : Fin n, ‖p j - x‖ ≤ 2 := fun j => by
        have h1 : p j - x = (if 0 ≤ d j then (1 : ℝ) else -1) • e j - (x - x₀) := by
          dsimp only [p]; abel
        rw [h1]
        calc ‖(if 0 ≤ d j then (1 : ℝ) else -1) • e j - (x - x₀)‖
            ≤ ‖(if 0 ≤ d j then (1 : ℝ) else -1) • e j‖ + ‖x - x₀‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (by
              rw [norm_smul, e.orthonormal.1 j, mul_one]
              split_ifs <;> norm_num) (hx.trans hr_le_one)
          _ = 2 := by norm_num
      have h_mono_bound : ∀ y : V, ‖g y‖ ≤ M₁ → ‖y - x‖ ≤ 2 → inner ℝ (g x) (y - x) ≤ 2 * M₁ := by
        intro y hgy hyx
        have hm := hg_mono y x
        rw [inner_sub_left, sub_nonneg] at hm
        calc inner ℝ (g x) (y - x) ≤ inner ℝ (g y) (y - x) := hm
          _ ≤ |inner ℝ (g y) (y - x)| := le_abs_self _
          _ ≤ ‖g y‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
          _ ≤ M₁ * 2 := mul_le_mul hgy hyx (norm_nonneg _) hM₁_nonneg
          _ = 2 * M₁ := mul_comm _ _
      have hu_decomp : u = (1 - ∑ j : Fin n, |d j|) • (x₀ - x) + ∑ j : Fin n, |d j| • (p j - x) := by
        have h1 : ∑ j : Fin n, |d j| • (p j - x) =
            (∑ j : Fin n, |d j|) • (x₀ - x) + ∑ j : Fin n, d j • e j := by
          have hterm : ∀ j : Fin n, |d j| • (p j - x) = |d j| • (x₀ - x) + d j • e j := by
            intro j
            dsimp only [p]
            rw [show x₀ + (if 0 ≤ d j then (1 : ℝ) else -1) • e j - x =
              (x₀ - x) + (if 0 ≤ d j then (1 : ℝ) else -1) • e j by abel]
            rw [smul_add, smul_smul]
            congr 1
            split_ifs with hdj
            · rw [abs_of_nonneg hdj, mul_one]
            · rw [abs_of_neg (lt_of_not_ge hdj), mul_neg_one, neg_neg]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_smul]
        rw [h1, ← hz_repr]
        symm
        calc (1 - ∑ j : Fin n, |d j|) • (x₀ - x) + ((∑ j : Fin n, |d j|) • (x₀ - x) + z)
            = ((1 - ∑ j : Fin n, |d j|) + ∑ j : Fin n, |d j|) • (x₀ - x) + z := by
                rw [← add_assoc, ← add_smul]
          _ = (x₀ - x) + ((x - x₀) + u) := by simp [z]
          _ = u := by abel
      conv_lhs => rw [hu_decomp]
      rw [inner_add_right, inner_smul_right, inner_sum]
      simp_rw [inner_smul_right]
      have hw0 : 0 ≤ 1 - ∑ j : Fin n, |d j| := sub_nonneg.mpr hd_sum
      have hx0_bound : inner ℝ (g x) (x₀ - x) ≤ 2 * M₁ :=
        h_mono_bound x₀ (le_max_left _ _) (by rw [norm_sub_rev]; exact hx.trans (by linarith [hr_le_one]))
      calc (1 - ∑ j : Fin n, |d j|) * inner ℝ (g x) (x₀ - x) + ∑ j : Fin n, |d j| * inner ℝ (g x) (p j - x)
          ≤ (1 - ∑ j : Fin n, |d j|) * (2 * M₁) + ∑ j : Fin n, |d j| * (2 * M₁) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hx0_bound hw0) ?_
              exact Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (h_mono_bound (p j) (hp_norm j) (hp_dist j)) (abs_nonneg _)
        _ = 2 * M₁ := by
              rw [← Finset.sum_mul, ← add_mul]
              ring
    by_cases hgx : g x = 0
    · rw [hgx, norm_zero]
      exact div_nonneg (by positivity) hrpos.le
    · have hgx_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
      have hu_norm : ‖(r / ‖g x‖) • g x‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrpos.le hgx_pos.le),
          div_mul_cancel₀ _ hgx_pos.ne']
      have hbound := h_inner_bound ((r / ‖g x‖) • g x) hu_norm
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at hbound
      have h1 : (r / ‖g x‖) * ‖g x‖ ^ 2 = r * ‖g x‖ := by field_simp [hgx_pos.ne']
      rw [h1] at hbound
      exact (le_div_iff₀ hrpos).mpr (by linarith)

private lemma monotone_hemi_fin_dim_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (g : V → V) (hg_mono : ∀ x y : V, 0 ≤ inner ℝ (g x - g y) (x - y))
    (hg_hemi : ∀ x y : V, Continuous (fun t : ℝ => inner ℝ (g (x + t • y)) y)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hseq⟩ := hnot
  choose x hx_dist hx_far using fun k : ℕ => hseq (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨r, hrpos, M, hM⟩ := monotone_fin_dim_locally_bounded g hg_mono x₀
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine ⟨K, fun k hk => ?_⟩
    calc dist (x k) x₀ < 1 / ((k : ℝ) + 1) := hx_dist k
      _ ≤ 1 / ((K : ℝ) + 1) := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          exact_mod_cast Nat.succ_le_succ hk
      _ < δ := hK
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hx_tend) r hrpos
  have hgx_mem : ∀ k : ℕ, g (x (k + K)) ∈ Metric.closedBall (0 : V) M := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM _ (Metric.mem_closedBall.mpr (hK (k + K) (Nat.le_add_left K k)).le)
  obtain ⟨y₀, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : V) M).tendsto_subseq hgx_mem
  have hxφ_tend : Filter.Tendsto (fun k => x (φ k + K)) Filter.atTop (nhds x₀) :=
    hx_tend.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk =>
      le_trans hk (le_trans (hφ_mono.id_le k) (Nat.le_add_right _ _))⟩)
  have h_minty : ∀ z : V, 0 ≤ inner ℝ (g z - y₀) (z - x₀) := by
    intro z
    have htend : Filter.Tendsto (fun k => inner ℝ (g z - g (x (φ k + K))) (z - x (φ k + K)))
        Filter.atTop (nhds (inner ℝ (g z - y₀) (z - x₀))) :=
      (tendsto_const_nhds.sub hφ_tend).inner (tendsto_const_nhds.sub hxφ_tend)
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k => hg_mono z (x (φ k + K)))
  have hy0_eq : g x₀ = y₀ := (minty_trick g hg_mono hg_hemi x₀ y₀).mp h_minty
  have hdist_tend : Filter.Tendsto (fun k => dist (g (x (φ k + K))) (g x₀)) Filter.atTop (nhds 0) := by
    rw [hy0_eq]
    simpa [dist_self] using (hφ_tend.dist (tendsto_const_nhds (x := y₀)))
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hdist_tend) ε hε
  exact absurd (hx_far (φ k + K)) (not_le.mpr (by simpa [dist_eq_norm] using hk k le_rfl))

end FiniteDimContinuity

section BrowderMintyTheorem

private lemma isCompact_closedBall_weakSpace_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (r : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) := by
  let toD := InnerProductSpace.toDual ℝ H
  let J_inv : WeakDual ℝ H → WeakSpace ℝ H := fun y =>
    toWeakSpace ℝ H (toD.symm (WeakDual.toStrongDual y))
  have hJ_inv_cont : Continuous J_inv := by
    refine WeakBilin.continuous_of_continuous_eval _ fun φ => ?_
    change Continuous fun y : WeakDual ℝ H => φ (toD.symm (WeakDual.toStrongDual y))
    have heq : (fun y : WeakDual ℝ H => φ (toD.symm (WeakDual.toStrongDual y))) =
        fun y : WeakDual ℝ H => WeakDual.toStrongDual y (toD.symm φ) := by
      ext y
      have h1 : φ (toD.symm (WeakDual.toStrongDual y)) =
          inner ℝ (toD.symm φ) (toD.symm (WeakDual.toStrongDual y)) := by
        have h2 := congrArg (fun f : StrongDual ℝ H => f (toD.symm (WeakDual.toStrongDual y)))
          (toD.apply_symm_apply φ).symm
        simp [toD]
      rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [heq]
    exact WeakDual.continuous_eval continuous_id (toD.symm φ)
  have h_img : J_inv '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) r) =
      toWeakSpace ℝ H '' Metric.closedBall (0 : H) r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨toD.symm (WeakDual.toStrongDual y), ?_, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, toD.symm.norm_map] using hy
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(WeakDual.toStrongDual).symm (toD v), ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, toD.norm_map] using hv
      · simp [J_inv]
  rw [← h_img]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) r).image hJ_inv_cont

/-- **Browder-Minty theorem**: Let `H` be a real Hilbert space and `T : H → H` be a
monotone, hemicontinuous, and coercive operator. Then `T` is surjective. -/
theorem browder_minty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H → H)
    (hT_mono : ∀ x y : H, 0 ≤ inner ℝ (T x - T y) (x - y))
    (hT_hemi : ∀ x y : H, Continuous (fun t : ℝ => inner ℝ (T (x + t • y)) y))
    (hT_coerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x : H, R < ‖x‖ → M * ‖x‖ ≤ inner ℝ (T x) x) :
    Function.Surjective T := by
  intro f
  obtain ⟨R₀, hR₀⟩ := hT_coerc (‖f‖ + 1)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hcoerc_R : ∀ x : H, ‖x‖ = R → 0 ≤ inner ℝ (T x - f) x := by
    intro x hx
    have hgt : R₀ < ‖x‖ := by rw [hx]; dsimp only [R]; linarith [le_max_left R₀ 0]
    have hc := hR₀ x hgt
    have hfx : inner ℝ f x ≤ ‖f‖ * ‖x‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm f x)
    rw [inner_sub_left]
    linarith
  have hfin_sol : ∀ S : Finset H, ∃ u ∈ Metric.closedBall (0 : H) R,
      ∀ y ∈ S, 0 ≤ inner ℝ (T y - f) (y - u) := by
    intro S
    let V : Submodule ℝ H := Submodule.span ℝ (S : Set H)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
    let g : V → V := fun v => V.orthogonalProjectionOnto (T v.1 - f)
    have hg_mono : ∀ u v : V, 0 ≤ inner ℝ (g u - g v) (u - v) := by
      intro u v
      have h1 : inner ℝ (g u - g v) (u - v) = inner ℝ (T u.1 - T v.1) (u.1 - v.1) := by
        have hproj : ∀ z : H, ∀ w : V, inner ℝ (V.orthogonalProjectionOnto z : V) w = inner ℝ z w.1 := by
          intro z w
          have hmem : z - (V.orthogonalProjectionOnto z : H) ∈ Vᗮ :=
            Submodule.sub_starProjection_mem_orthogonal z
          have h0 : inner ℝ w.1 (z - (V.orthogonalProjectionOnto z : H)) = 0 := hmem w.1 w.2
          rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
          exact h0.symm
        change inner ℝ (V.orthogonalProjectionOnto (T u.1 - f) - V.orthogonalProjectionOnto (T v.1 - f)) (u - v) = _
        rw [inner_sub_left, hproj, hproj, ← inner_sub_left]
        congr 1
        abel
      rw [h1]
      exact hT_mono u.1 v.1
    have hg_hemi : ∀ u v : V, Continuous (fun t : ℝ => inner ℝ (g (u + t • v)) v) := by
      intro u v
      have heq : (fun t : ℝ => inner ℝ (g (u + t • v)) v) =
          fun t : ℝ => inner ℝ (T (u.1 + t • v.1)) v.1 - inner ℝ f v.1 := by
        ext t
        have hmem : T (u.1 + t • v.1) - f - (V.orthogonalProjectionOnto (T (u.1 + t • v.1) - f) : H) ∈ Vᗮ :=
          Submodule.sub_starProjection_mem_orthogonal _
        have h0 := hmem v.1 v.2
        rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
        change inner ℝ (V.orthogonalProjectionOnto (T (u.1 + t • v.1) - f) : H) v.1 = _
        rw [← h0, inner_sub_left]
      rw [heq]
      exact (hT_hemi u.1 v.1).sub continuous_const
    have hg_cont : Continuous g := monotone_hemi_fin_dim_continuous g hg_mono hg_hemi
    have hg_acute : ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (g v) v := by
      intro v hv
      have hmem : T v.1 - f - (V.orthogonalProjectionOnto (T v.1 - f) : H) ∈ Vᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      have h0 := hmem v.1 v.2
      rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
      change 0 ≤ inner ℝ (V.orthogonalProjectionOnto (T v.1 - f) : H) v.1
      rw [← h0]
      exact hcoerc_R v.1 (by simpa using hv)
    obtain ⟨u, hu_mem, hgu⟩ := acute_angle_zero hR_pos g hg_cont.continuousOn hg_acute
    refine ⟨u.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hu_mem, fun y hy => ?_⟩
    have hyV : y ∈ V := Submodule.subset_span hy
    have hperp : inner ℝ (T u.1 - f) (y - u.1) = 0 := by
      have hmem : T u.1 - f - (V.orthogonalProjectionOnto (T u.1 - f) : H) ∈ Vᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      have hgu0 : (V.orthogonalProjectionOnto (T u.1 - f) : H) = 0 := by
        simpa [g] using congrArg Subtype.val hgu
      rw [hgu0, sub_zero] at hmem
      rw [real_inner_comm]
      exact hmem (y - u.1) (V.sub_mem hyV u.2)
    have hm := hT_mono y u.1
    have heq : inner ℝ (T y - T u.1) (y - u.1) = inner ℝ (T y - f) (y - u.1) := by
      calc inner ℝ (T y - T u.1) (y - u.1)
          = inner ℝ ((T y - f) - (T u.1 - f)) (y - u.1) := by congr 1; abel
        _ = inner ℝ (T y - f) (y - u.1) - inner ℝ (T u.1 - f) (y - u.1) := inner_sub_left _ _ _
        _ = inner ℝ (T y - f) (y - u.1) := by rw [hperp, sub_zero]
    rwa [← heq]
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) R
  have hK_compact : IsCompact K := isCompact_closedBall_weakSpace_hilbert R
  let C : H → Set (WeakSpace ℝ H) := fun y =>
    { u | 0 ≤ inner ℝ (T y - f) (y - (toWeakSpace ℝ H).symm u) }
  have hC_closed : ∀ y : H, IsClosed (C y) := fun y => by
    have hcont : Continuous (fun u : WeakSpace ℝ H =>
        inner ℝ (T y - f) (y - (toWeakSpace ℝ H).symm u)) := by
      have heq : (fun u : WeakSpace ℝ H => inner ℝ (T y - f) (y - (toWeakSpace ℝ H).symm u)) =
          fun u : WeakSpace ℝ H => inner ℝ (T y - f) y -
            (InnerProductSpace.toDual ℝ H (T y - f)) ((toWeakSpace ℝ H).symm u) := by
        ext u
        rw [inner_sub_right, InnerProductSpace.toDual_apply_apply]
      rw [heq]
      exact continuous_const.sub
        (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing ((topDualPairing ℝ H).flip))
          (InnerProductSpace.toDual ℝ H (T y - f)))
    exact isClosed_le continuous_const hcont
  have h_fip : ∀ S : Finset H, (K ∩ ⋂ y ∈ S, C y).Nonempty := by
    intro S
    obtain ⟨u, hu_mem, hu_S⟩ := hfin_sol S
    refine ⟨toWeakSpace ℝ H u, ⟨u, hu_mem, rfl⟩, ?_⟩
    simp only [Set.mem_iInter, C, Set.mem_ofPred_eq]
    intro y hy
    exact hu_S y hy
  obtain ⟨u_weak, _, hu_all⟩ := hK_compact.inter_iInter_nonempty C hC_closed h_fip
  let u : H := (toWeakSpace ℝ H).symm u_weak
  refine ⟨u, (minty_trick T hT_mono hT_hemi u f).mp fun y => ?_⟩
  simpa [C] using Set.mem_iInter.mp hu_all y

end BrowderMintyTheorem

end BrowderMinty
