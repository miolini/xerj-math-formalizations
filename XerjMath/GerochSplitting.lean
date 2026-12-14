module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Geroch's Splitting Theorem

We formalize Geroch's topological splitting theorem for globally hyperbolic
spacetimes in its dynamical systems formulation: given a continuous flow
`Φ : ℝ × M → M` on a topological space `M` and a continuous Cauchy time
function `t : M → ℝ` that is strictly increasing and surjective onto `ℝ` along
every flow orbit, every orbit crosses the Cauchy surface `Σ = {x : M // t x = 0}`
at a unique parameter depending continuously on `x`, yielding a canonical
homeomorphism `M ≃ₜ ℝ × {x : M // t x = 0}`.
-/

@[expose] public section

namespace GerochSplitting

/-- Existence and uniqueness of the orbit crossing time into the zero level set
`{x : M // t x = 0}` for a flow `Φ : ℝ × M → M` along which `t` is strictly
increasing and surjective onto `ℝ`. -/
theorem existsUnique_crossing_time {M : Type*}
    (Φ : ℝ × M → M) (t : M → ℝ)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x))))
    (x : M) : ∃! s : ℝ, t (Φ (s, x)) = 0 := by
  obtain ⟨s, hs⟩ := ht_surj x 0
  refine ⟨s, hs, fun s' hs' => ?_⟩
  exact (ht_strict x).injective (hs'.trans hs.symm)

/-- The forward crossing time `crossingTime Φ t ht_strict ht_surj x` is the unique
`s : ℝ` such that `t (Φ (s, x)) = 0`. -/
noncomputable def crossingTime {M : Type*}
    (Φ : ℝ × M → M) (t : M → ℝ)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x))))
    (x : M) : ℝ :=
  Classical.choose (existsUnique_crossing_time Φ t ht_strict ht_surj x)

theorem crossingTime_spec {M : Type*}
    (Φ : ℝ × M → M) (t : M → ℝ)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x))))
    (x : M) : t (Φ (crossingTime Φ t ht_strict ht_surj x, x)) = 0 :=
  (Classical.choose_spec (existsUnique_crossing_time Φ t ht_strict ht_surj x)).1

theorem crossingTime_unique {M : Type*}
    (Φ : ℝ × M → M) (t : M → ℝ)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x))))
    {x : M} {s : ℝ} (hs : t (Φ (s, x)) = 0) :
    s = crossingTime Φ t ht_strict ht_surj x :=
  (Classical.choose_spec (existsUnique_crossing_time Φ t ht_strict ht_surj x)).2 s hs

/-- The crossing time `crossingTime Φ t ht_strict ht_surj : M → ℝ` is continuous
whenever `Φ` and `t` are continuous and `t` is strictly increasing and surjective
along every orbit. -/
theorem continuous_crossingTime {M : Type*} [TopologicalSpace M]
    (Φ : ℝ × M → M) (t : M → ℝ)
    (hΦ_cont : Continuous Φ) (ht_cont : Continuous t)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x)))) :
    Continuous (crossingTime Φ t ht_strict ht_surj) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let σ := crossingTime Φ t ht_strict ht_surj
  have hσx : t (Φ (σ x, x)) = 0 := crossingTime_spec Φ t ht_strict ht_surj x
  have hlow_x : t (Φ (σ x - ε, x)) < 0 := by
    rw [← hσx]
    exact ht_strict x (by linarith)
  have hhigh_x : 0 < t (Φ (σ x + ε, x)) := by
    rw [← hσx]
    exact ht_strict x (by linarith)
  have hcont_low : Continuous (fun y : M => t (Φ (σ x - ε, y))) :=
    ht_cont.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id))
  have hcont_high : Continuous (fun y : M => t (Φ (σ x + ε, y))) :=
    ht_cont.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id))
  have hU_low : {y : M | t (Φ (σ x - ε, y)) < 0} ∈ nhds x :=
    (isOpen_lt hcont_low continuous_const).mem_nhds hlow_x
  have hU_high : {y : M | 0 < t (Φ (σ x + ε, y))} ∈ nhds x :=
    (isOpen_lt continuous_const hcont_high).mem_nhds hhigh_x
  filter_upwards [Filter.inter_mem hU_low hU_high] with y ⟨hy_low, hy_high⟩
  have hσy : t (Φ (σ y, y)) = 0 := crossingTime_spec Φ t ht_strict ht_surj y
  have h1 : σ x - ε < σ y := (ht_strict y).lt_iff_lt.mp (by rw [hσy]; exact hy_low)
  have h2 : σ y < σ x + ε := (ht_strict y).lt_iff_lt.mp (by rw [hσy]; exact hy_high)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Geroch's splitting theorem**:
Given a continuous flow `Φ : ℝ × M → M` on a topological space `M` and a
continuous Cauchy time function `t : M → ℝ` that is strictly increasing and
surjective onto `ℝ` along every flow orbit, `M` is canonically homeomorphic to
`ℝ × {x : M // t x = 0}`, with inverse `(r, p) ↦ Φ (r, p.1)`. -/
noncomputable def gerochSplitting {M : Type*} [TopologicalSpace M]
    (Φ : ℝ × M → M) (t : M → ℝ)
    (hΦ_cont : Continuous Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x)
    (hΦ_add : ∀ s u x, Φ (s + u, x) = Φ (s, Φ (u, x)))
    (ht_cont : Continuous t)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x)))) :
    M ≃ₜ ℝ × {x : M // t x = 0} :=
  let σ := crossingTime Φ t ht_strict ht_surj
  { toFun := fun x =>
      (-σ x, ⟨Φ (σ x, x), crossingTime_spec Φ t ht_strict ht_surj x⟩)
    invFun := fun p => Φ (p.1, p.2.1)
    left_inv := fun x => by
      dsimp only
      rw [← hΦ_add, neg_add_cancel, hΦ_zero]
    right_inv := fun ⟨r, ⟨p, hp⟩⟩ => by
      dsimp only
      have hσ_eq : σ (Φ (r, p)) = -r := by
        symm
        apply crossingTime_unique
        rw [← hΦ_add, neg_add_cancel, hΦ_zero, hp]
      apply Prod.ext
      · simp [hσ_eq]
      · ext
        simp [hσ_eq, ← hΦ_add, hΦ_zero]
    continuous_toFun := by
      have hσ_cont : Continuous σ :=
        continuous_crossingTime Φ t hΦ_cont ht_cont ht_strict ht_surj
      refine Continuous.prodMk hσ_cont.neg ?_
      exact Continuous.subtype_mk (hΦ_cont.comp (hσ_cont.prodMk continuous_id)) _
    continuous_invFun :=
      hΦ_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)) }

/-- Existence version of **Geroch's splitting theorem**: `M` is homeomorphic to
`ℝ × {x : M // t x = 0}`, with the splitting map sending `(r, p)` to `Φ (r, p.1)`. -/
theorem nonempty_gerochSplitting {M : Type*} [TopologicalSpace M]
    (Φ : ℝ × M → M) (t : M → ℝ)
    (hΦ_cont : Continuous Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x)
    (hΦ_add : ∀ s u x, Φ (s + u, x) = Φ (s, Φ (u, x)))
    (ht_cont : Continuous t)
    (ht_strict : ∀ x, StrictMono (fun s : ℝ => t (Φ (s, x))))
    (ht_surj : ∀ x, Function.Surjective (fun s : ℝ => t (Φ (s, x)))) :
    ∃ e : M ≃ₜ ℝ × {x : M // t x = 0},
      ∀ r (p : {x : M // t x = 0}), e.symm (r, p) = Φ (r, p.1) :=
  ⟨gerochSplitting Φ t hΦ_cont hΦ_zero hΦ_add ht_cont ht_strict ht_surj, fun _ _ => rfl⟩

end GerochSplitting
