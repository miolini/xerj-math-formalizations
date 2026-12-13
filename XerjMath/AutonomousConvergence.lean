module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

namespace AutonomousConvergence

open Set Filter

/-- Uniqueness at an equilibrium for a 1D locally Lipschitz autonomous ODE `x'(t) = f(x(t))`
on `[0, ∞)`: if `f (x t₀) = 0` at some `t₀ ≥ 0`, then `x t = x t₀` for all `t ≥ 0`. -/
theorem eq_const_of_deriv_eq_zero {f x : ℝ → ℝ}
    (hf_lip : LocallyLipschitz f)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (heq : f (x t₀) = 0) :
    ∀ t ≥ 0, x t = x t₀ := by
  intro t ht
  let S : Set (Ici (0 : ℝ)) := {s | x s.1 = x t₀}
  have hS_ne : S.Nonempty := ⟨⟨t₀, ht₀⟩, rfl⟩
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hx_cont)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro ⟨s, hs0⟩ hs
    have hxs : x s = x t₀ := hs
    have hf_eq0 : f (x s) = 0 := by rw [hxs, heq]
    obtain ⟨K, U, hU, hK_lip⟩ := hf_lip (x s)
    have hcont_s : ContinuousWithinAt x (Ici 0) s := hx_cont s hs0
    obtain ⟨V, hV, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hcont_s hU)
    obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hconst_deriv : ∀ τ : ℝ, HasDerivAt (fun _ : ℝ => x s) (f (x s)) τ := by
      intro τ
      rw [hf_eq0]
      exact hasDerivAt_const τ (x s)
    have hsub_ball : ∀ τ ∈ Icc (max 0 (s - δ / 2)) (s + δ / 2), x τ ∈ U := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := le_trans (le_max_left _ _) hτ.1
      have hdist : dist τ s < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : s - δ / 2 ≤ τ := le_trans (le_max_right _ _) hτ.1
        constructor <;> linarith [hτ.2]
      exact (hV_sub ⟨hball hdist, hτ0⟩)
    have hleft : EqOn x (fun _ => x s) (Icc (max 0 (s - δ / 2)) s) := by
      refine ODE_solution_unique_of_mem_Icc_left
        (v := fun _ y => f y) (s := fun _ => U) (K := K)
        (a := max 0 (s - δ / 2)) (b := s)
        (fun _ _ => hK_lip)
        (hx_cont.mono fun τ hτ => le_trans (le_max_left _ _) hτ.1)
        (fun τ hτ => (hx τ (le_trans (le_max_left _ _) hτ.1.le)).hasDerivWithinAt)
        (fun τ hτ => hsub_ball τ ⟨hτ.1.le, le_trans hτ.2 (by linarith)⟩)
        continuousOn_const
        (fun τ _ => (hconst_deriv τ).hasDerivWithinAt)
        (fun _ _ => mem_of_mem_nhds hU)
        rfl
    have hright : EqOn x (fun _ => x s) (Icc s (s + δ / 2)) := by
      refine ODE_solution_unique_of_mem_Icc_right
        (v := fun _ y => f y) (s := fun _ => U) (K := K)
        (a := s) (b := s + δ / 2)
        (fun _ _ => hK_lip)
        (hx_cont.mono fun τ hτ => le_trans hs0 hτ.1)
        (fun τ hτ => (hx τ (le_trans hs0 hτ.1)).hasDerivWithinAt)
        (fun τ hτ => hsub_ball τ ⟨max_le (le_trans hs0 hτ.1) (by linarith [hτ.1]), hτ.2.le⟩)
        continuousOn_const
        (fun τ _ => (hconst_deriv τ).hasDerivWithinAt)
        (fun _ _ => mem_of_mem_nhds hU)
        rfl
    rw [Metric.mem_nhds_iff]
    refine ⟨δ / 2, by linarith, ?_⟩
    rintro ⟨τ, hτ0⟩ hτ_dist
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hτ_dist
    dsimp at hτ_dist
    change x τ = x t₀
    rw [← hxs]
    rcases le_total τ s with hle | hle
    · exact hleft ⟨max_le hτ0 (by linarith), hle⟩
    · exact hright ⟨hle, by linarith⟩
  have : ConnectedSpace (Ici (0 : ℝ)) := Subtype.connectedSpace isConnected_Ici
  have hS_univ : S = Set.univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
  have hmem : (⟨t, ht⟩ : Ici (0 : ℝ)) ∈ S := hS_univ ▸ Set.mem_univ _
  exact hmem

/-- **1D Autonomous ODE Monotonicity Trichotomy**:
Every solution `x` to `x'(t) = f(x(t))` on `[0, ∞)` (with `f` locally Lipschitz) is
either constant, strictly increasing on `[0, ∞)`, or strictly decreasing on `[0, ∞)`. -/
theorem solution_monotone_trichotomy {f x : ℝ → ℝ}
    (hf_lip : LocallyLipschitz f)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t) :
    (∀ t ≥ 0, x t = x 0) ∨ StrictMonoOn x (Ici 0) ∨ StrictAntiOn x (Ici 0) := by
  have hf_cont : Continuous f := hf_lip.continuous
  rcases lt_trichotomy (f (x 0)) 0 with hneg | hzero | hpos
  · right; right
    have hderiv_neg : ∀ t ≥ 0, f (x t) < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have hcomp_cont : ContinuousOn (fun s => f (x s)) (Icc 0 t) :=
        hf_cont.comp_continuousOn (hx_cont.mono (fun _ h => h.1))
      obtain ⟨t₀, ht₀, heq0⟩ := intermediate_value_Icc ht hcomp_cont ⟨hneg.le, hge⟩
      have hconst := eq_const_of_deriv_eq_zero hf_lip hx_cont hx ht₀.1 heq0
      have h0 := hconst 0 (le_refl 0)
      dsimp only at heq0
      rw [h0, heq0] at hneg
      exact lt_irrefl 0 hneg
    exact strictAntiOn_of_deriv_neg (D := Ici 0) (convex_Ici 0) hx_cont
      (fun t ht => by
        rw [(hx t (interior_subset ht)).deriv]
        exact hderiv_neg t (interior_subset ht))
  · left
    exact eq_const_of_deriv_eq_zero hf_lip hx_cont hx (le_refl 0) hzero
  · right; left
    have hderiv_pos : ∀ t ≥ 0, 0 < f (x t) := by
      intro t ht
      by_contra hle
      push Not at hle
      have hcomp_cont : ContinuousOn (fun s => f (x s)) (Icc 0 t) :=
        hf_cont.comp_continuousOn (hx_cont.mono (fun _ h => h.1))
      obtain ⟨t₀, ht₀, heq0⟩ := intermediate_value_Icc' ht hcomp_cont ⟨hle, hpos.le⟩
      have hconst := eq_const_of_deriv_eq_zero hf_lip hx_cont hx ht₀.1 heq0
      have h0 := hconst 0 (le_refl 0)
      dsimp only at heq0
      rw [h0, heq0] at hpos
      exact lt_irrefl 0 hpos
    exact strictMonoOn_of_deriv_pos (D := Ici 0) (convex_Ici 0) hx_cont
      (fun t ht => by
        rw [(hx t (interior_subset ht)).deriv]
        exact hderiv_pos t (interior_subset ht))

/-- **1D Autonomous Convergence Theorem**:
Every bounded solution `x` to `x'(t) = f(x(t))` on `[0, ∞)` (with `f` locally Lipschitz)
converges as `t → ∞` to an equilibrium point `L` (`Tendsto x atTop (nhds L)` and `f L = 0`). -/
theorem bounded_solution_converges {f x : ℝ → ℝ}
    (hf_lip : LocallyLipschitz f)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hbd : ∃ M : ℝ, ∀ t ≥ 0, |x t| ≤ M) :
    ∃ L : ℝ, Tendsto x atTop (nhds L) ∧ f L = 0 := by
  obtain ⟨M, hM⟩ := hbd
  have hbdd_above : BddAbove (x '' Ici 0) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.mp (hM t ht)).2
  have hbdd_below : BddBelow (x '' Ici 0) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.mp (hM t ht)).1
  have hconv : ∃ L : ℝ, Tendsto x atTop (nhds L) := by
    rcases solution_monotone_trichotomy hf_lip hx_cont hx with hconst | hinc | hdec
    · refine ⟨x 0, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hconst t ht).symm
    · refine ⟨sSup (Set.range fun t : ℝ => x (max t 0)), ?_⟩
      have hmono : Monotone fun t : ℝ => x (max t 0) :=
        fun a b hab => hinc.monotoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max hab (le_refl 0))
      have hbdd : BddAbove (Set.range fun t : ℝ => x (max t 0)) := by
        refine ⟨M, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (abs_le.mp (hM (max t 0) (le_max_right t 0))).2
      refine (tendsto_atTop_ciSup hmono hbdd).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
    · refine ⟨sInf (Set.range fun t : ℝ => x (max t 0)), ?_⟩
      have hanti : Antitone fun t : ℝ => x (max t 0) :=
        fun a b hab => hdec.antitoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max hab (le_refl 0))
      have hbdd : BddBelow (Set.range fun t : ℝ => x (max t 0)) := by
        refine ⟨-M, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (abs_le.mp (hM (max t 0) (le_max_right t 0))).1
      refine (tendsto_atTop_ciInf hanti hbdd).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
  obtain ⟨L, hL⟩ := hconv
  refine ⟨L, hL, ?_⟩
  have hf_cont : Continuous f := hf_lip.continuous
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (n : ℝ) ((n : ℝ) + 1), x ((n : ℝ) + 1) - x n = f (x c) := by
    intro n
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hc_cont : ContinuousOn x (Icc (n : ℝ) ((n : ℝ) + 1)) :=
      hx_cont.mono fun t ht => le_trans (Nat.cast_nonneg n) ht.1
    have hc_deriv : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt x (f (x t)) t :=
      fun t ht => hx t (le_trans (Nat.cast_nonneg n) ht.1.le)
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope x (fun t => f (x t)) (by linarith) hc_cont hc_deriv
    refine ⟨c, hc, ?_⟩
    rw [hceq]
    ring
  choose c hc_mem hc_eq using hmvt
  have hc_tend : Tendsto c atTop atTop := by
    refine tendsto_atTop_mono (fun n => (hc_mem n).1.le) tendsto_natCast_atTop_atTop
  have hfc_tend : Tendsto (fun n : ℕ => f (x (c n))) atTop (nhds (f L)) :=
    (hf_cont.continuousAt.tendsto.comp hL).comp hc_tend
  have hdiff_tend : Tendsto (fun n : ℕ => x ((n : ℝ) + 1) - x n) atTop (nhds (L - L)) := by
    have h1 : Tendsto (fun n : ℕ => x ((n : ℝ) + 1)) atTop (nhds L) :=
      hL.comp ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => x (n : ℝ)) atTop (nhds L) :=
      hL.comp tendsto_natCast_atTop_atTop
    exact h1.sub h2
  have heq_fn : (fun n : ℕ => x ((n : ℝ) + 1) - x n) = fun n : ℕ => f (x (c n)) :=
    funext hc_eq
  rw [heq_fn, sub_self] at hdiff_tend
  exact tendsto_nhds_unique hfc_tend hdiff_tend

end AutonomousConvergence
