module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.UnitInterval

/-!
# Monodromy Theorem (`Q4455046`)

This file formalizes the complex-analytic Monodromy Theorem:
1. `MonodromyTheorem.IsAnalyticContinuation`: analytic continuation of a holomorphic germ
   `(f₀, r₀)` along a continuous path `γ : C(I, ℂ)` via a family of local holomorphic
   representatives `(F t, r t)` satisfying local overlap compatibility.
2. `MonodromyTheorem.uniqueness_along_path`: uniqueness of the terminal germ along a fixed path.
3. `MonodromyTheorem.homotopy_invariance`: invariance of the terminal germ under endpoint-fixing
   homotopy (via `exists_monotone_Icc_subset_open_cover_unitInterval` and a connectedness argument).
4. `MonodromyTheorem.monodromy_path_independent` and `MonodromyTheorem.monodromy_theorem`:
   on a simply connected open domain `U ⊆ ℂ`, analytic continuation along paths from `z₀ ∈ U`
   depends only on the endpoint and defines a global holomorphic function `g : ℂ → ℂ` on `U`.
-/

public section

namespace MonodromyTheorem

open Complex Filter Topology Metric Set unitInterval

/-- A family `(F, r)` is an **analytic continuation** of a germ `(f₀, r₀)` along a continuous
path `γ : C(I, ℂ)` if:
1. Each `F t` is analytic on `Metric.ball (γ t) (r t)` with `0 < r t`;
2. `F 0` agrees with `f₀` on a neighborhood of `γ 0`;
3. For every `t : I`, nearby `s : I` have `γ s ∈ Metric.ball (γ t) (r t)` and `F s =ᶠ[𝓝 (γ s)] F t`. -/
structure IsAnalyticContinuation (γ : C(I, ℂ)) (f₀ : ℂ → ℂ) (r₀ : ℝ)
    (F : I → ℂ → ℂ) (r : I → ℝ) : Prop where
  radius_pos : ∀ t : I, 0 < r t
  analytic : ∀ t : I, AnalyticOnNhd ℂ (F t) (Metric.ball (γ t) (r t))
  init_eq : F 0 =ᶠ[𝓝 (γ 0)] f₀
  compat : ∀ t : I, ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) (r t) ∧ F s =ᶠ[𝓝 (γ s)] F t

/-- Two analytic functions on open balls agree on the intersection of their balls if they
agree on a neighborhood of a point in that intersection. -/
private lemma eqOn_ball_inter_of_eventuallyEq {f g : ℂ → ℂ} {c₁ c₂ z : ℂ} {r₁ r₂ : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c₁ r₁)) (hg : AnalyticOnNhd ℂ g (Metric.ball c₂ r₂))
    (hz : z ∈ Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) (hfg : f =ᶠ[𝓝 z] g) :
    EqOn f g (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) := by
  have hconv : Convex ℝ (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) :=
    (convex_ball c₁ r₁).inter (convex_ball c₂ r₂)
  exact (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) hconv.isPreconnected hz hfg

/-- Core connectedness lemma: if two locally compatible analytic families `(F₁, r₁)` and
`(F₂, r₂)` along `γ : C(I, ℂ)` agree near `γ a`, then they agree near `γ t` for all
`t ∈ Icc a b`. -/
private lemma eq_along_Icc_of_compat {γ : C(I, ℂ)}
    {F₁ F₂ : I → ℂ → ℂ} {r₁ r₂ : I → ℝ}
    (hr₁ : ∀ t : I, 0 < r₁ t) (hr₂ : ∀ t : I, 0 < r₂ t)
    (hF₁ : ∀ t : I, AnalyticOnNhd ℂ (F₁ t) (Metric.ball (γ t) (r₁ t)))
    (hF₂ : ∀ t : I, AnalyticOnNhd ℂ (F₂ t) (Metric.ball (γ t) (r₂ t)))
    (hc₁ : ∀ t : I, ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) (r₁ t) ∧ F₁ s =ᶠ[𝓝 (γ s)] F₁ t)
    (hc₂ : ∀ t : I, ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) (r₂ t) ∧ F₂ s =ᶠ[𝓝 (γ s)] F₂ t)
    (h_init : F₁ 0 =ᶠ[𝓝 (γ 0)] F₂ 0) :
    ∀ t : I, F₁ t =ᶠ[𝓝 (γ t)] F₂ t := by
  let S : Set I := {t : I | F₁ t =ᶠ[𝓝 (γ t)] F₂ t}
  have h_nhds : ∀ t : I, ∀ᶠ s in 𝓝 t,
      γ s ∈ Metric.ball (γ t) (min (r₁ t) (r₂ t)) ∧
        F₁ s =ᶠ[𝓝 (γ s)] F₁ t ∧ F₂ s =ᶠ[𝓝 (γ s)] F₂ t := by
    intro t
    have hγ_ball : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) (min (r₁ t) (r₂ t)) :=
      γ.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self (lt_min (hr₁ t) (hr₂ t))))
    filter_upwards [hγ_ball, hc₁ t, hc₂ t] with s hs₁ hs₂ hs₃
    exact ⟨hs₁, hs₂.2, hs₃.2⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [h_nhds t] with s ⟨hs_ball, hs₁, hs₂⟩
    have h_eq : EqOn (F₁ t) (F₂ t) (Metric.ball (γ t) (min (r₁ t) (r₂ t))) :=
      ((hF₁ t).mono (ball_subset_ball (min_le_left _ _))).eqOn_of_preconnected_of_eventuallyEq
        ((hF₂ t).mono (ball_subset_ball (min_le_right _ _)))
        (convex_ball (γ t) (min (r₁ t) (r₂ t))).isPreconnected
        (mem_ball_self (lt_min (hr₁ t) (hr₂ t))) ht
    have h_s_eq : F₁ t =ᶠ[𝓝 (γ s)] F₂ t :=
      h_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs_ball)
    exact hs₁.trans (h_s_eq.trans hs₂.symm)
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [h_nhds t] with s ⟨hs_ball, hs₁, hs₂⟩ hs_mem
    have h_t_s : F₁ t =ᶠ[𝓝 (γ s)] F₂ t := hs₁.symm.trans (hs_mem.trans hs₂)
    have h_eq : EqOn (F₁ t) (F₂ t) (Metric.ball (γ t) (min (r₁ t) (r₂ t))) :=
      ((hF₁ t).mono (ball_subset_ball (min_le_left _ _))).eqOn_of_preconnected_of_eventuallyEq
        ((hF₂ t).mono (ball_subset_ball (min_le_right _ _)))
        (convex_ball (γ t) (min (r₁ t) (r₂ t))).isPreconnected hs_ball h_t_s
    exact ht (h_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (lt_min (hr₁ t) (hr₂ t)))))
  have h_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_univ : S = univ := h_clopen.eq_univ ⟨0, h_init⟩
  intro t; exact show t ∈ S from hS_univ ▸ mem_univ t

/-- **Uniqueness along a fixed path**: any two analytic continuations of the same germ `(f₀, r₀)`
along `γ : C(I, ℂ)` agree on a neighborhood of `γ 1` (and in particular at `γ 1`). -/
theorem uniqueness_along_path {γ : C(I, ℂ)} {f₀ : ℂ → ℂ} {r₀ : ℝ}
    {F₁ F₂ : I → ℂ → ℂ} {r₁ r₂ : I → ℝ}
    (h₁ : IsAnalyticContinuation γ f₀ r₀ F₁ r₁)
    (h₂ : IsAnalyticContinuation γ f₀ r₀ F₂ r₂) :
    F₁ 1 =ᶠ[𝓝 (γ 1)] F₂ 1 :=
  eq_along_Icc_of_compat h₁.radius_pos h₂.radius_pos h₁.analytic h₂.analytic
    h₁.compat h₂.compat (h₁.init_eq.trans h₂.init_eq.symm) 1

/-- Specialization of connectedness to a single holomorphic function `g` on an open
ball `Metric.ball c R` containing `γ '' Icc a b`. -/
private lemma eq_along_Icc_of_ball {γ : C(I, ℂ)} {F : I → ℂ → ℂ} {r : I → ℝ}
    (hr : ∀ t : I, 0 < r t)
    (hF : ∀ t : I, AnalyticOnNhd ℂ (F t) (Metric.ball (γ t) (r t)))
    (hcompat : ∀ t : I, ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) (r t) ∧ F s =ᶠ[𝓝 (γ s)] F t)
    {g : ℂ → ℂ} {c : ℂ} (R : ℝ) (hg : AnalyticOnNhd ℂ g (Metric.ball c R))
    {a b : I} (hab : a ≤ b) (hγ_ball : ∀ t ∈ Icc a b, γ t ∈ Metric.ball c R)
    (h_init : F a =ᶠ[𝓝 (γ a)] g) :
    ∀ t ∈ Icc a b, F t =ᶠ[𝓝 (γ t)] g := by
  let S : Set (Icc a b) := {t | F t.1 =ᶠ[𝓝 (γ t.1)] g}
  have h_ball_nhd : ∀ t : Icc a b, ∃ δ > 0,
      Metric.ball (γ t.1) δ ⊆ Metric.ball (γ t.1) (r t.1) ∩ Metric.ball c R := by
    intro t
    exact Metric.mem_nhds_iff.mp ((isOpen_ball.inter isOpen_ball).mem_nhds
      ⟨mem_ball_self (hr t.1), hγ_ball t.1 t.2⟩)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ hts
    obtain ⟨δ, hδ, hδ_sub⟩ := h_ball_nhd ⟨t, ht⟩
    have h_eq : EqOn (F t) g (Metric.ball (γ t) δ) :=
      ((hF t).mono (hδ_sub.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
        (hg.mono (hδ_sub.trans inter_subset_right))
        (convex_ball (γ t) δ).isPreconnected (mem_ball_self hδ) hts
    have h_nhds : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) δ ∧ F s =ᶠ[𝓝 (γ s)] F t := by
      have hγ_δ : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) δ :=
        γ.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
      filter_upwards [hγ_δ, hcompat t] with s hs₁ hs₂
      exact ⟨hs₁, hs₂.2⟩
    filter_upwards [continuousAt_subtypeVal.preimage_mem_nhds h_nhds] with s ⟨hs_δ, hs_eq⟩
    exact hs_eq.trans (h_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs_δ))
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ hts
    obtain ⟨δ, hδ, hδ_sub⟩ := h_ball_nhd ⟨t, ht⟩
    have h_nhds : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) δ ∧ F s =ᶠ[𝓝 (γ s)] F t := by
      have hγ_δ : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) δ :=
        γ.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
      filter_upwards [hγ_δ, hcompat t] with s hs₁ hs₂
      exact ⟨hs₁, hs₂.2⟩
    filter_upwards [continuousAt_subtypeVal.preimage_mem_nhds h_nhds] with s ⟨hs_δ, hs_eq⟩ hs_mem
    have h_ts : F t =ᶠ[𝓝 (γ s.1)] g := hs_eq.symm.trans hs_mem
    have h_eq : EqOn (F t) g (Metric.ball (γ t) δ) :=
      ((hF t).mono (hδ_sub.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
        (hg.mono (hδ_sub.trans inter_subset_right))
        (convex_ball (γ t) δ).isPreconnected hs_δ h_ts
    exact hts (h_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have h_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_univ : S = univ := h_clopen.eq_univ ⟨⟨a, left_mem_Icc.mpr hab⟩, h_init⟩
  intro t ht
  exact show (⟨t, ht⟩ : Icc a b) ∈ S from hS_univ ▸ mem_univ (⟨t, ht⟩ : Icc a b)

/-- Tube lemma for `{s₀} ×ˢ K ⊆ W` with `K` compact and `W` open in `I × I`. -/
private lemma exists_nhds_prod_subset {s₀ : I} {K : Set I} (hK : IsCompact K)
    {W : Set (I × I)} (hW_open : IsOpen W) (h_sub : ({s₀} : Set I) ×ˢ K ⊆ W) :
    ∃ U ∈ 𝓝 s₀, U ×ˢ K ⊆ W := by
  have h_cover : ∀ t ∈ K, ∃ u ∈ 𝓝 s₀, ∃ v ∈ 𝓝 t, IsOpen v ∧ u ×ˢ v ⊆ W := by
    intro t ht
    have hmem : W ∈ 𝓝 (s₀, t) := hW_open.mem_nhds (h_sub ⟨rfl, ht⟩)
    rw [nhds_prod_eq, mem_prod_iff] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := hmem
    obtain ⟨v', hv'_sub, hv'_open, htv'⟩ := _root_.mem_nhds_iff.mp hv
    exact ⟨u, hu, v', hv'_open.mem_nhds htv', hv'_open, (prod_mono_right hv'_sub).trans huv⟩
  choose u hu v hv hv_open huv using h_cover
  have hK_sub : K ⊆ ⋃ t : K, v t.1 t.2 := fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_of_mem_nhds (hv t ht)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun t : K => v t.1 t.2) (fun t => hv_open t.1 t.2) hK_sub
  refine ⟨⋂ t ∈ s, u t.1 t.2, (Filter.biInter_finset_mem s).mpr (fun t _ => hu t.1 t.2), ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨t, hts, hyt⟩ := mem_iUnion₂.mp (hs hy)
  exact huv t.1 t.2 ⟨mem_iInter₂.mp hx t hts, hyt⟩

/-- **Homotopy invariance of analytic continuation**: if `H : C(I × I, ℂ)` is a homotopy
fixing the endpoints (`H (s, 0) = z₀` and `H (s, 1) = z₁` for all `s : I`), and for each
`s : I`, `(F s, r s)` is an analytic continuation of `(f₀, r₀)` along `t ↦ H (s, t)`, then
`F 0 1 =ᶠ[𝓝 z₁] F 1 1`. -/
theorem homotopy_invariance {H : C(I × I, ℂ)} {z₀ z₁ : ℂ}
    (hH₀ : ∀ s : I, H (s, 0) = z₀) (hH₁ : ∀ s : I, H (s, 1) = z₁)
    {f₀ : ℂ → ℂ} {r₀ : ℝ} {F : I → I → ℂ → ℂ} {r : I → I → ℝ}
    (hF : ∀ s : I, IsAnalyticContinuation
      ⟨fun t => H (s, t), H.continuous.comp (Continuous.prodMk_right s)⟩ f₀ r₀ (F s) (r s)) :
    F 0 1 =ᶠ[𝓝 z₁] F 1 1 := by
  let A : Set I := {s : I | F s 1 =ᶠ[𝓝 z₁] F 0 1}
  have h_loc_const : ∀ s₀ : I, ∃ U ∈ 𝓝 s₀, ∀ s ∈ U, F s 1 =ᶠ[𝓝 z₁] F s₀ 1 := by
    intro s₀
    let γ₀ : C(I, ℂ) := ⟨fun t => H (s₀, t), H.continuous.comp (Continuous.prodMk_right s₀)⟩
    have hcompat₀ := (hF s₀).compat
    let c : I → Set I := fun τ =>
      interior {t : I | γ₀ t ∈ Metric.ball (γ₀ τ) (r s₀ τ) ∧ F s₀ t =ᶠ[𝓝 (γ₀ t)] F s₀ τ}
    have hc_open : ∀ τ : I, IsOpen (c τ) := fun _ => isOpen_interior
    have hc_cover : univ ⊆ ⋃ τ : I, c τ := fun τ _ =>
      mem_iUnion.mpr ⟨τ, mem_interior_iff_mem_nhds.mpr (hcompat₀ τ)⟩
    obtain ⟨t, ht0, ht_mono, ⟨N, hN⟩, h_cov⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval hc_open hc_cover
    have hN_pos : 1 ≤ N := by
      by_contra hN0
      have h0 : N = 0 := by omega
      have h01 : (0 : I) = 1 := by rw [← ht0, hN 0 (by omega)]
      exact zero_ne_one h01
    choose τ hτ using h_cov
    have h_tube : ∀ k : ℕ, ∃ U_k ∈ 𝓝 s₀,
        ∀ s ∈ U_k, ∀ x ∈ Icc (t k) (t (k + 1)),
          H (s, x) ∈ Metric.ball (γ₀ (τ k)) (r s₀ (τ k)) := by
      intro k
      have h_sub : ({s₀} : Set I) ×ˢ Icc (t k) (t (k + 1)) ⊆
          H ⁻¹' Metric.ball (γ₀ (τ k)) (r s₀ (τ k)) := by
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        rcases hs with rfl
        exact (interior_subset (hτ k hx)).1
      obtain ⟨U_k, hU_k, hU_sub⟩ := exists_nhds_prod_subset isCompact_Icc
        (isOpen_ball.preimage H.continuous) h_sub
      exact ⟨U_k, hU_k, fun s hs x hx => hU_sub ⟨hs, hx⟩⟩
    choose U_k hU_k hU_sub using h_tube
    refine ⟨⋂ k ∈ Finset.range N, U_k k, (Filter.biInter_finset_mem (Finset.range N)).mpr (fun k _ => hU_k k), ?_⟩
    intro s hs
    have hs_mem : ∀ k < N, s ∈ U_k k := fun k hk => mem_iInter₂.mp hs k (Finset.mem_range.mpr hk)
    have h_step : ∀ k < N, ∀ x ∈ Icc (t k) (t (k + 1)),
        F s x =ᶠ[𝓝 (H (s, x))] F s₀ (τ k) := by
      intro k hk
      induction k with
      | zero =>
        have h0_mem : (0 : I) ∈ Icc (t 0) (t 1) :=
          ⟨ht0 ▸ le_rfl, ht0 ▸ ht_mono (Nat.zero_le 1)⟩
        have h0_compat : F s₀ 0 =ᶠ[𝓝 (γ₀ 0)] F s₀ (τ 0) :=
          (interior_subset (hτ 0 h0_mem)).2
        have h_init : F s (t 0) =ᶠ[𝓝 (H (s, t 0))] F s₀ (τ 0) := by
          rw [ht0]
          have hs0 : F s 0 =ᶠ[𝓝 z₀] f₀ := by simpa [hH₀ s] using (hF s).init_eq
          have hs₀0 : F s₀ 0 =ᶠ[𝓝 z₀] f₀ := by simpa [hH₀ s₀] using (hF s₀).init_eq
          have hc0 : F s₀ 0 =ᶠ[𝓝 z₀] F s₀ (τ 0) := by simpa [γ₀, hH₀ s₀] using h0_compat
          simpa [hH₀ s] using hs0.trans (hs₀0.symm.trans hc0)
        exact eq_along_Icc_of_ball (hF s).radius_pos (hF s).analytic (hF s).compat
          (r s₀ (τ 0)) ((hF s₀).analytic (τ 0)) (ht_mono (Nat.le_succ 0))
          (fun x hx => hU_sub 0 s (hs_mem 0 hk) x hx) h_init
      | succ k ih =>
        have h_prev := ih (Nat.lt_of_succ_lt hk) (t (k + 1)) ⟨ht_mono (Nat.le_succ k), le_rfl⟩
        have h_tk1_mem1 : t (k + 1) ∈ Icc (t k) (t (k + 1)) := ⟨ht_mono (Nat.le_succ k), le_rfl⟩
        have h_tk1_mem2 : t (k + 1) ∈ Icc (t (k + 1)) (t (k + 2)) := ⟨le_rfl, ht_mono (Nat.le_succ (k + 1))⟩
        have h_c1 : F s₀ (t (k + 1)) =ᶠ[𝓝 (γ₀ (t (k + 1)))] F s₀ (τ k) :=
          (interior_subset (hτ k h_tk1_mem1)).2
        have h_c2 : F s₀ (t (k + 1)) =ᶠ[𝓝 (γ₀ (t (k + 1)))] F s₀ (τ (k + 1)) :=
          (interior_subset (hτ (k + 1) h_tk1_mem2)).2
        have h_inter_γ₀ : γ₀ (t (k + 1)) ∈
            Metric.ball (γ₀ (τ k)) (r s₀ (τ k)) ∩ Metric.ball (γ₀ (τ (k + 1))) (r s₀ (τ (k + 1))) :=
          ⟨(interior_subset (hτ k h_tk1_mem1)).1, (interior_subset (hτ (k + 1) h_tk1_mem2)).1⟩
        have h_inter_H : H (s, t (k + 1)) ∈
            Metric.ball (γ₀ (τ k)) (r s₀ (τ k)) ∩ Metric.ball (γ₀ (τ (k + 1))) (r s₀ (τ (k + 1))) :=
          ⟨hU_sub k s (hs_mem k (Nat.lt_of_succ_lt hk)) (t (k + 1)) h_tk1_mem1,
           hU_sub (k + 1) s (hs_mem (k + 1) hk) (t (k + 1)) h_tk1_mem2⟩
        have h_eq_inter := eqOn_ball_inter_of_eventuallyEq
          ((hF s₀).analytic (τ k)) ((hF s₀).analytic (τ (k + 1)))
          h_inter_γ₀ (h_c1.symm.trans h_c2)
        have h_eq_H : F s₀ (τ k) =ᶠ[𝓝 (H (s, t (k + 1)))] F s₀ (τ (k + 1)) :=
          h_eq_inter.eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds h_inter_H)
        have h_init : F s (t (k + 1)) =ᶠ[𝓝 (H (s, t (k + 1)))] F s₀ (τ (k + 1)) :=
          h_prev.trans h_eq_H
        exact eq_along_Icc_of_ball (hF s).radius_pos (hF s).analytic (hF s).compat
          (r s₀ (τ (k + 1))) ((hF s₀).analytic (τ (k + 1))) (ht_mono (Nat.le_succ (k + 1)))
          (fun x hx => hU_sub (k + 1) s (hs_mem (k + 1) hk) x hx) h_init
    have h_last_t : t N = 1 := hN N le_rfl
    have h1_mem : (1 : I) ∈ Icc (t (N - 1)) (t N) := by
      rw [h_last_t]
      exact ⟨le_one', le_rfl⟩
    have h_step_last := h_step (N - 1) (by omega) 1 (by
      rw [show N - 1 + 1 = N by omega]; exact h1_mem)
    have h_c_last : F s₀ 1 =ᶠ[𝓝 z₁] F s₀ (τ (N - 1)) := by
      have h := (interior_subset (hτ (N - 1) (by rw [show N - 1 + 1 = N by omega]; exact h1_mem))).2
      simpa [γ₀, hH₁ s₀] using h
    have h_step_last' : F s 1 =ᶠ[𝓝 z₁] F s₀ (τ (N - 1)) := by
      simpa [hH₁ s] using h_step_last
    exact h_step_last'.trans h_c_last.symm
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    obtain ⟨U, hU, hU_eq⟩ := h_loc_const s₀
    filter_upwards [hU] with s hs
    exact (hU_eq s hs).trans hs₀
  have hA_closed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s₀ hs₀
    obtain ⟨U, hU, hU_eq⟩ := h_loc_const s₀
    filter_upwards [hU] with s hs hs_mem
    exact hs₀ ((hU_eq s hs).symm.trans hs_mem)
  have h_clopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have hA_univ : A = univ := h_clopen.eq_univ ⟨0, EventuallyEq.rfl⟩
  exact (show (1 : I) ∈ A from hA_univ ▸ mem_univ (1 : I)).symm

/-- **Monodromy theorem (path-independence form)**: on a simply connected open domain
`U ⊆ ℂ`, if a germ `(f₀, r₀)` at `z₀ ∈ U` admits an analytic continuation along every path
in `U` starting at `z₀`, then any two analytic continuations along paths `γ₀, γ₁` from `z₀`
to `z₁ ∈ U` agree on a neighborhood of `z₁`. -/
theorem monodromy_path_independent {U : Set ℂ} [SimplyConnectedSpace U]
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U)
    {f₀ : ℂ → ℂ} {r₀ : ℝ}
    (h_cont : ∀ (w : U) (γ : Path (⟨z₀, hz₀⟩ : U) w),
      ∃ F r, IsAnalyticContinuation ⟨fun t => (γ t : ℂ), continuous_subtypeVal.comp γ.continuous⟩ f₀ r₀ F r)
    {γ₀ γ₁ : Path (⟨z₀, hz₀⟩ : U) ⟨z₁, hz₁⟩}
    {F₀ F₁ : I → ℂ → ℂ} {r₀' r₁' : I → ℝ}
    (h₀ : IsAnalyticContinuation ⟨fun t => (γ₀ t : ℂ), continuous_subtypeVal.comp γ₀.continuous⟩ f₀ r₀ F₀ r₀')
    (h₁ : IsAnalyticContinuation ⟨fun t => (γ₁ t : ℂ), continuous_subtypeVal.comp γ₁.continuous⟩ f₀ r₀ F₁ r₁') :
    F₀ 1 =ᶠ[𝓝 z₁] F₁ 1 := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ₀ γ₁
  let H_C : C(I × I, ℂ) := ⟨fun p => (H p : ℂ), continuous_subtypeVal.comp H.continuous⟩
  have h_paths : ∀ s : I, ∃ F r, IsAnalyticContinuation
      ⟨fun t => H_C (s, t), H_C.continuous.comp (Continuous.prodMk_right s)⟩ f₀ r₀ F r := by
    intro s
    exact h_cont ⟨z₁, hz₁⟩ (H.eval s)
  choose F r hF using h_paths
  have h_inv := homotopy_invariance (H := H_C)
    (fun s => congrArg Subtype.val ((H.prop' s 0 (Or.inl rfl)).trans γ₀.source))
    (fun s => congrArg Subtype.val ((H.prop' s 1 (Or.inr rfl)).trans γ₀.target)) hF
  have h_eq0 : F₀ 1 =ᶠ[𝓝 z₁] F 0 1 := by
    have hγ₀ : (⟨fun t => H_C (0, t), H_C.continuous.comp (Continuous.prodMk_right 0)⟩ : C(I, ℂ)) =
        ⟨fun t => (γ₀ t : ℂ), continuous_subtypeVal.comp γ₀.continuous⟩ := by
      ext t; exact congrArg Subtype.val (H.apply_zero t)
    have h₀' := hγ₀ ▸ h₀
    have h0' := uniqueness_along_path h₀' (hF 0)
    simpa [H_C, H.apply_zero, γ₀.target] using h0'
  have h_eq1 : F 1 1 =ᶠ[𝓝 z₁] F₁ 1 := by
    have hγ₁ : (⟨fun t => H_C (1, t), H_C.continuous.comp (Continuous.prodMk_right 1)⟩ : C(I, ℂ)) =
        ⟨fun t => (γ₁ t : ℂ), continuous_subtypeVal.comp γ₁.continuous⟩ := by
      ext t; exact congrArg Subtype.val (H.apply_one t)
    have h₁' := hγ₁ ▸ h₁
    have h1' := uniqueness_along_path (hF 1) h₁'
    simpa [H_C, H.apply_one, γ₁.target] using h1'
  exact h_eq0.trans (h_inv.trans h_eq1)

/-- Straight-line path inside an open ball `Metric.ball z δ ⊆ U`. -/
private noncomputable def ballPath {U : Set ℂ} {z w : ℂ} {δ : ℝ} (h_sub : Metric.ball z δ ⊆ U)
    (hz : z ∈ Metric.ball z δ) (hw : w ∈ Metric.ball z δ) :
    Path (⟨z, h_sub hz⟩ : U) (⟨w, h_sub hw⟩ : U) where
  toFun t := ⟨(1 - (t : ℝ)) • z + (t : ℝ) • w, h_sub ((convex_ball z δ) hz hw
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  source' := by ext; simp
  target' := by ext; simp

/-- Concatenating an analytic continuation along `γ` with a constant analytic representative
`F 1` along a path `σ` inside `Metric.ball (γ 1) (r 1)` yields an analytic continuation along
`γ.trans σ`. -/
private lemma isAnalyticContinuation_trans_ball {U : Set ℂ} {z₀ z w : U}
    {f₀ : ℂ → ℂ} {r₀ : ℝ} {γ : Path z₀ z} {F : I → ℂ → ℂ} {r : I → ℝ}
    (hF : IsAnalyticContinuation ⟨fun t => (γ t : ℂ), continuous_subtypeVal.comp γ.continuous⟩ f₀ r₀ F r)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ r 1) (h_sub : Metric.ball (z : ℂ) δ ⊆ U)
    (hw : (w : ℂ) ∈ Metric.ball (z : ℂ) δ) :
    ∃ F' r', IsAnalyticContinuation
      ⟨fun t => ((γ.trans (ballPath h_sub (mem_ball_self hδ) hw)) t : ℂ),
        continuous_subtypeVal.comp (γ.trans (ballPath h_sub (mem_ball_self hδ) hw)).continuous⟩ f₀ r₀ F' r' ∧
      F' 1 = F 1 := by
  classical
  let p : Path z w := ballPath h_sub (mem_ball_self hδ) hw
  let φ : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let ψ : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hφ_cont : Continuous φ :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtypeVal)
  have h_in_ball : ∀ t : I, (p (ψ t) : ℂ) ∈ Metric.ball (z : ℂ) δ := fun t => by
    have hconv := (convex_ball (z : ℂ) δ) (mem_ball_self hδ) hw
      (sub_nonneg.mpr (ψ t).2.2) (ψ t).2.1 (by ring)
    simpa [p, ballPath] using hconv
  let F' : I → ℂ → ℂ := fun t => if (t : ℝ) ≤ 2⁻¹ then F (φ t) else F 1
  let r' : I → ℝ := fun t =>
    if (t : ℝ) ≤ 2⁻¹ then r (φ t) else r 1 - dist (p (ψ t) : ℂ) (z : ℂ)
  have h_trans_le : ∀ t : I, (t : ℝ) ≤ 2⁻¹ →
      ((γ.trans (ballPath h_sub (mem_ball_self hδ) hw)) t : ℂ) = γ (φ t) := fun t ht => by
    simp only [Path.trans_apply]
    split_ifs with h
    · congr 2; ext
      simp [φ, projIcc_of_mem, show (0 : ℝ) ≤ 2 * (t : ℝ) ∧ 2 * (t : ℝ) ≤ 1 from ⟨by linarith [t.2.1], by linarith⟩]
    · exact absurd (by linarith : (t : ℝ) ≤ 1 / 2) h
  have h_trans_gt : ∀ t : I, ¬ ((t : ℝ) ≤ 2⁻¹) →
      ((γ.trans (ballPath h_sub (mem_ball_self hδ) hw)) t : ℂ) = p (ψ t) := fun t ht => by
    simp only [Path.trans_apply]
    split_ifs with h
    · exact absurd (by linarith : (t : ℝ) ≤ 2⁻¹) ht
    · congr 2; ext
      simp [ψ, projIcc_of_mem, show (0 : ℝ) ≤ 2 * (t : ℝ) - 1 ∧ 2 * (t : ℝ) - 1 ≤ 1 from ⟨by linarith, by linarith [t.2.2]⟩]
  refine ⟨F', r', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    dsimp only [r']
    split_ifs with ht
    · exact hF.radius_pos _
    · exact sub_pos.mpr (lt_of_lt_of_le (mem_ball.mp (h_in_ball t)) hδ_le)
  · intro t
    simp only [ContinuousMap.coe_mk]
    dsimp only [F', r']
    split_ifs with ht
    · rw [h_trans_le t ht]
      exact hF.analytic (φ t)
    · rw [h_trans_gt t ht]
      have h_sub_ball : Metric.ball (p (ψ t) : ℂ) (r 1 - dist (p (ψ t) : ℂ) (z : ℂ)) ⊆
          Metric.ball (z : ℂ) (r 1) :=
        ball_subset_ball' (by linarith)
      have hF1 : AnalyticOnNhd ℂ (F 1) (Metric.ball (z : ℂ) (r 1)) := by
        simpa [γ.target] using hF.analytic 1
      exact hF1.mono h_sub_ball
  · have h0 : ((0 : I) : ℝ) ≤ 2⁻¹ := by norm_num
    have hφ0 : φ 0 = 0 := by ext; simp [φ]
    simp only [ContinuousMap.coe_mk]
    rw [h_trans_le 0 h0]
    simpa [F', h0, hφ0] using hF.init_eq
  · intro t
    rcases lt_trichotomy (t : ℝ) 2⁻¹ with ht_lt | ht_eq | ht_gt
    · have h_ev_lt : ∀ᶠ (s : I) in 𝓝 t, (s : ℝ) < 2⁻¹ :=
        continuous_subtypeVal.continuousAt.eventually (Iio_mem_nhds ht_lt)
      have h_compat_φ : ∀ᶠ (s : I) in 𝓝 t,
          (γ (φ s) : ℂ) ∈ Metric.ball (γ (φ t) : ℂ) (r (φ t)) ∧
            F (φ s) =ᶠ[𝓝 (γ (φ s) : ℂ)] F (φ t) :=
        hφ_cont.continuousAt.eventually (hF.compat (φ t))
      filter_upwards [h_ev_lt, h_compat_φ] with s hs_lt hs_c
      have hs_le : (s : ℝ) ≤ 2⁻¹ := hs_lt.le
      have ht_le : (t : ℝ) ≤ 2⁻¹ := ht_lt.le
      simp only [ContinuousMap.coe_mk]
      dsimp only [F', r']
      split_ifs
      rw [h_trans_le s hs_le, h_trans_le t ht_le]
      exact hs_c
    · have ht_le : (t : ℝ) ≤ 2⁻¹ := ht_eq.le
      have hφt : φ t = 1 := by ext; simp [φ, ht_eq]
      have h_tendsto : Tendsto φ (𝓝 t) (𝓝 1) := hφt ▸ hφ_cont.continuousAt.tendsto
      have h_compat_1 : ∀ᶠ (s : I) in 𝓝 t,
          (γ (φ s) : ℂ) ∈ Metric.ball (γ 1 : ℂ) (r 1) ∧
            F (φ s) =ᶠ[𝓝 (γ (φ s) : ℂ)] F 1 :=
        h_tendsto.eventually (hF.compat 1)
      filter_upwards [h_compat_1] with s hs_c
      simp only [ContinuousMap.coe_mk]
      dsimp only [F', r']
      by_cases hs_le : (s : ℝ) ≤ 2⁻¹
      · simp only [hs_le, ht_le, ↓reduceIte]
        rw [h_trans_le t ht_le, hφt, h_trans_le s hs_le]
        exact hs_c
      · simp only [hs_le, ht_le, ↓reduceIte]
        rw [h_trans_le t ht_le, hφt, h_trans_gt s hs_le]
        have h_in : (p (ψ s) : ℂ) ∈ Metric.ball (z : ℂ) (r 1) :=
          ball_subset_ball hδ_le (h_in_ball s)
        exact ⟨by simpa [γ.target] using h_in, EventuallyEq.rfl⟩
    · have h_ev_gt : ∀ᶠ (s : I) in 𝓝 t, ¬ ((s : ℝ) ≤ 2⁻¹) := by
        filter_upwards [continuous_subtypeVal.continuousAt.eventually (Ioi_mem_nhds ht_gt)] with s hs
        exact not_le.mpr hs
      have h_ball_s : ∀ᶠ (s : I) in 𝓝 t,
          ((γ.trans p) s : ℂ) ∈ Metric.ball ((γ.trans p) t : ℂ) (r' t) :=
        (continuous_subtypeVal.comp (γ.trans p).continuous).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self (by
            dsimp only [r']
            split_ifs with h
            · exact absurd ht_gt (not_lt.mpr h)
            · exact sub_pos.mpr (lt_of_lt_of_le (mem_ball.mp (h_in_ball t)) hδ_le))))
      filter_upwards [h_ev_gt, h_ball_s] with s hs_gt hs_b
      simp only [ContinuousMap.coe_mk]
      refine ⟨hs_b, ?_⟩
      dsimp only [F']
      simp only [hs_gt, not_le.mpr ht_gt, ↓reduceIte]
      rfl
  · dsimp only [F']
    split_ifs with h
    · exfalso; norm_num at h
    · rfl

/-- **Monodromy theorem (global holomorphic extension)**: on a simply connected open domain
`U ⊆ ℂ`, if a germ `(f₀, r₀)` at `z₀ ∈ U` admits an analytic continuation along every path
in `U` starting at `z₀`, then there exists a global holomorphic function `g : ℂ → ℂ`
(`AnalyticOnNhd ℂ g U`) such that `g =ᶠ[𝓝 z₀] f₀`, and for every `z₁ ∈ U` and every path
`γ` in `U` from `z₀` to `z₁` with analytic continuation `(F, r)`, `g =ᶠ[𝓝 z₁] F 1`. -/
theorem monodromy_theorem {U : Set ℂ} (hU_open : IsOpen U) [SimplyConnectedSpace U]
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f₀ : ℂ → ℂ} {r₀ : ℝ}
    (h_cont : ∀ (w : U) (γ : Path (⟨z₀, hz₀⟩ : U) w),
      ∃ F r, IsAnalyticContinuation ⟨fun t => (γ t : ℂ), continuous_subtypeVal.comp γ.continuous⟩ f₀ r₀ F r) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g =ᶠ[𝓝 z₀] f₀ ∧
      ∀ (z₁ : ℂ) (hz₁ : z₁ ∈ U) (γ : Path (⟨z₀, hz₀⟩ : U) ⟨z₁, hz₁⟩)
        (F : I → ℂ → ℂ) (r : I → ℝ),
        IsAnalyticContinuation ⟨fun t => (γ t : ℂ), continuous_subtypeVal.comp γ.continuous⟩ f₀ r₀ F r →
        g =ᶠ[𝓝 z₁] F 1 := by
  classical
  have h_ex : ∀ w : U, ∃ (γ : Path (⟨z₀, hz₀⟩ : U) w) (F : I → ℂ → ℂ) (r : I → ℝ),
      IsAnalyticContinuation ⟨fun t => (γ t : ℂ), continuous_subtypeVal.comp γ.continuous⟩ f₀ r₀ F r := by
    intro w
    obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨z₀, hz₀⟩ : U) w
    obtain ⟨F, r, hF⟩ := h_cont w γ
    exact ⟨γ, F, r, hF⟩
  choose γ_w F_w r_w hF_w using h_ex
  let g : ℂ → ℂ := fun z => if hz : z ∈ U then F_w ⟨z, hz⟩ 1 z else 0
  have h_agree : ∀ (z₁ : ℂ) (hz₁ : z₁ ∈ U) (γ : Path (⟨z₀, hz₀⟩ : U) ⟨z₁, hz₁⟩)
      (F : I → ℂ → ℂ) (r : I → ℝ),
      IsAnalyticContinuation ⟨fun t => (γ t : ℂ), continuous_subtypeVal.comp γ.continuous⟩ f₀ r₀ F r →
      g =ᶠ[𝓝 z₁] F 1 := by
    intro z₁ hz₁ γ F r hF
    have h_ball_U : Metric.ball z₁ (r 1) ∩ U ∈ 𝓝 z₁ :=
      (isOpen_ball.inter hU_open).mem_nhds ⟨mem_ball_self (hF.radius_pos 1), hz₁⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp h_ball_U
    let δ' := min δ (r 1)
    have hδ' : 0 < δ' := lt_min hδ (hF.radius_pos 1)
    have hδ'_le : δ' ≤ r 1 := min_le_right _ _
    have hδ'_sub : Metric.ball z₁ δ' ⊆ U :=
      (ball_subset_ball (min_le_left _ _)).trans (hδ_sub.trans inter_subset_right)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ')] with w hw
    have hwU : w ∈ U := hδ'_sub hw
    obtain ⟨F', r', hF', hF'_eq⟩ := isAnalyticContinuation_trans_ball hF hδ' hδ'_le hδ'_sub
      (w := (⟨w, hwU⟩ : U)) hw
    have h_ind := monodromy_path_independent hz₀ hwU h_cont hF' (hF_w ⟨w, hwU⟩)
    have h_val : F' 1 w = F_w ⟨w, hwU⟩ 1 w := h_ind.eq_of_nhds
    simp only [g, hwU, ↓reduceDIte]
    rw [← h_val, hF'_eq]
  refine ⟨g, ?_, ?_, h_agree⟩
  · intro z hz
    obtain ⟨F, r, hF⟩ := h_cont ⟨z, hz⟩ (γ_w ⟨z, hz⟩)
    have h_mem : z ∈ Metric.ball ((γ_w ⟨z, hz⟩) 1 : ℂ) (r 1) := by
      simp [(γ_w ⟨z, hz⟩).target, hF.radius_pos 1]
    have h_an : AnalyticAt ℂ (F 1) z := hF.analytic 1 z h_mem
    exact h_an.congr (h_agree z hz (γ_w ⟨z, hz⟩) F r hF).symm
  · obtain ⟨F, r, hF⟩ := h_cont ⟨z₀, hz₀⟩ (Path.refl (⟨z₀, hz₀⟩ : U))
    have h_g : g =ᶠ[𝓝 z₀] F 1 := h_agree z₀ hz₀ (Path.refl (⟨z₀, hz₀⟩ : U)) F r hF
    have h_F : F 1 =ᶠ[𝓝 z₀] F 0 := by
      let F₂ : I → ℂ → ℂ := fun _ => F 0
      let r₂ : I → ℝ := fun _ => r 0
      have hF₂ : ∀ t : I, AnalyticOnNhd ℂ (F₂ t) (Metric.ball ((Path.refl (⟨z₀, hz₀⟩ : U)) t : ℂ) (r₂ t)) :=
        fun _ => by simpa using hF.analytic 0
      have hr₂ : ∀ t : I, 0 < r₂ t := fun _ => hF.radius_pos 0
      have hc₂ : ∀ t : I, ∀ᶠ s in 𝓝 t,
          ((Path.refl (⟨z₀, hz₀⟩ : U)) s : ℂ) ∈ Metric.ball ((Path.refl (⟨z₀, hz₀⟩ : U)) t : ℂ) (r₂ t) ∧
            F₂ s =ᶠ[𝓝 ((Path.refl (⟨z₀, hz₀⟩ : U)) s : ℂ)] F₂ t :=
        fun _ => Filter.Eventually.of_forall (fun _ => ⟨mem_ball_self (hF.radius_pos 0), EventuallyEq.rfl⟩)
      have h_u := eq_along_Icc_of_compat hF.radius_pos hr₂ hF.analytic hF₂ hF.compat hc₂ EventuallyEq.rfl 1
      simpa [F₂] using h_u
    exact h_g.trans (h_F.trans (by simpa using hF.init_eq))

end MonodromyTheorem
