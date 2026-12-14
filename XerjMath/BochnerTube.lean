module

public import Mathlib
public import XerjMath.HartogsExtension

/-!
# Bochner's Tube Theorem (`Q107535899`)

This file formalizes **Bochner's tube theorem** in several complex variables:
a holomorphic function on a tube domain `ℝ^n + i Ω` over an open neighborhood `Ω` of an
L-shape (two intersecting segments) extends holomorphically to the tube domain over the
open convex hull `conv(Ω)`, proved via Hartogs's extension theorem (`HartogsExtension.hartogs_extension`),
along with the `n`-dimensional affine triangle extension and iterated convex-hull closure
for arbitrary connected open sets `Ω ⊆ ℝ^n`.

## Main Results

1. `BochnerTube.tubeDomain`, `BochnerTube.tubeDomain2`:
   Tube domains `ℝ^n + i Ω` in `Fin n → ℂ` and `ℝ² + i Ω` in `ℂ × ℂ`.
2. `BochnerTube.bochner_tube_L_shape`:
   Holomorphic extension on `ℂ × ℂ` from a tube over an L-shaped neighborhood
   `((-δ, 1) × (-δ, δ)) ∪ ((-δ, δ) × (-δ, 1))` to the tube over the open triangle
   `{(a, b) | 0 < a ∧ 0 < b ∧ a + b < 1}`.
3. `BochnerTube.bochner_tube_triangle_C2`:
   General affine triangle extension in `ℂ × ℂ`.
4. `BochnerTube.bochner_tube_triangle`:
   General `n`-dimensional affine triangle extension in `Fin n → ℂ`.
5. `BochnerTube.iteratedTriangleHull`, `BochnerTube.iUnion_iteratedTriangleHull`:
   Iterated open-triangle hull equals `convexHull ℝ Ω` for connected open `Ω ⊆ ℝ^n`.
-/

public section

namespace BochnerTube

open Complex Metric Set Filter Topology Real

/-! ### 1. Tube Domains -/

/-- The tube domain `ℝ^n + i Ω` in `Fin n → ℂ` over `Ω : Set (Fin n → ℝ)`. -/
def tubeDomain {n : ℕ} (Ω : Set (Fin n → ℝ)) : Set (Fin n → ℂ) :=
  {z | (fun k => (z k).im) ∈ Ω}

/-- The tube domain `ℝ² + i Ω` in `ℂ × ℂ` over `Ω : Set (ℝ × ℝ)`. -/
def tubeDomain2 (Ω : Set (ℝ × ℝ)) : Set (ℂ × ℂ) :=
  {p | (p.1.im, p.2.im) ∈ Ω}

lemma mem_tubeDomain_iff {n : ℕ} {Ω : Set (Fin n → ℝ)} {z : Fin n → ℂ} :
    z ∈ tubeDomain Ω ↔ (fun k => (z k).im) ∈ Ω :=
  Iff.rfl

lemma mem_tubeDomain2_iff {Ω : Set (ℝ × ℝ)} {p : ℂ × ℂ} :
    p ∈ tubeDomain2 Ω ↔ (p.1.im, p.2.im) ∈ Ω :=
  Iff.rfl

lemma isOpen_tubeDomain {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (tubeDomain Ω) :=
  hΩ.preimage (continuous_pi fun k => Complex.continuous_im.comp (continuous_apply k))

lemma isOpen_tubeDomain2 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (tubeDomain2 Ω) :=
  hΩ.preimage ((Complex.continuous_im.comp continuous_fst).prodMk
    (Complex.continuous_im.comp continuous_snd))

/-- Homeomorphism between `tubeDomain Ω` and `(Fin n → ℝ) × Ω`. -/
noncomputable def tubeDomainHomeomorph {n : ℕ} (Ω : Set (Fin n → ℝ)) :
    tubeDomain Ω ≃ₜ (Fin n → ℝ) × Ω where
  toFun z := (fun k => (z.1 k).re, ⟨fun k => (z.1 k).im, z.2⟩)
  invFun p := ⟨fun k => (p.1 k : ℂ) + (p.2.1 k : ℂ) * I, by
    change (fun k => ((p.1 k : ℂ) + (p.2.1 k : ℂ) * I).im) ∈ Ω
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] using p.2.2⟩
  left_inv z := by ext k; simp
  right_inv p := by
    ext k
    · simp
    · simp
  continuous_toFun :=
    (continuous_pi fun k => Complex.continuous_re.comp ((continuous_apply k).comp continuous_subtypeVal)).prodMk
      ((continuous_pi fun k => Complex.continuous_im.comp ((continuous_apply k).comp continuous_subtypeVal)).subtype_mk _)
  continuous_invFun :=
    (continuous_pi fun k => (Complex.continuous_ofReal.comp ((continuous_apply k).comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_subtypeVal.comp continuous_snd))).mul
        continuous_const)).subtype_mk _

lemma isPreconnected_tubeDomain {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPreconnected Ω) :
    IsPreconnected (tubeDomain Ω) := by
  have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hΩ
  have h_img : IsPreconnected (Set.range fun p : (Fin n → ℝ) × Ω => ((tubeDomainHomeomorph Ω).symm p : Fin n → ℂ)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (continuous_subtypeVal.comp (tubeDomainHomeomorph Ω).symm.continuous).continuousOn
  have h_range : Set.range (fun p : (Fin n → ℝ) × Ω => ((tubeDomainHomeomorph Ω).symm p : Fin n → ℂ)) = tubeDomain Ω := by
    ext z
    simp only [Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨x, y, rfl⟩
      exact ((tubeDomainHomeomorph Ω).symm (x, y)).2
    · intro hz
      refine ⟨fun k => (z k).re, ⟨fun k => (z k).im, hz⟩, ?_⟩
      ext k; simp [tubeDomainHomeomorph]
  rwa [h_range] at h_img

lemma isConnected_tubeDomain {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsConnected Ω) :
    IsConnected (tubeDomain Ω) := by
  refine ⟨?_, isPreconnected_tubeDomain hΩ.isPreconnected⟩
  obtain ⟨y, hy⟩ := hΩ.nonempty
  exact ⟨fun k => (y k : ℂ) * I, by simp [tubeDomain, hy]⟩

lemma isPreconnected_tubeDomain2 {Ω : Set (ℝ × ℝ)} (hΩ : IsPreconnected Ω) :
    IsPreconnected (tubeDomain2 Ω) := by
  let e : (ℂ × ℂ) ≃ₜ (Fin 2 → ℂ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun z => (z 0, z 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eR : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun y => (y 0, y 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h_eq : tubeDomain2 Ω = e ⁻¹' tubeDomain (eR '' Ω) := by
    ext ⟨z₁, z₂⟩
    simp only [mem_tubeDomain2_iff, mem_preimage, mem_tubeDomain_iff, mem_image]
    constructor
    · intro h
      refine ⟨(z₁.im, z₂.im), h, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨y, hy, hy_eq⟩
      have h0 := congr_fun hy_eq 0
      have h1 := congr_fun hy_eq 1
      change y.1 = z₁.im at h0
      change y.2 = z₂.im at h1
      rw [← h0, ← h1]
      exact hy
  have h_eq2 : (e.symm '' tubeDomain (eR '' Ω)) = tubeDomain2 Ω := by
    ext p
    simp only [mem_image, mem_tubeDomain2_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← e.apply_symm_apply z] at hz
      rw [← mem_preimage, ← h_eq] at hz
      exact hz
    · intro hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rwa [← mem_preimage, ← h_eq]
  rw [← h_eq2]
  exact (isPreconnected_tubeDomain (hΩ.image eR eR.continuous.continuousOn)).image
    e.symm e.symm.continuous.continuousOn

private lemma eqOn_ball_of_eqOn_subball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {c w : E} {R r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hg : DifferentiableOn ℂ g (ball c R))
    (hw : w ∈ ball c R) (hr : 0 < r) (_hr_sub : ball w r ⊆ ball c R)
    (h_eq : EqOn f g (ball w r)) : EqOn f g (ball c R) := by
  intro z hz
  let γ : ℂ → E := fun t => w + t • (z - w)
  let U_t : Set ℂ := γ ⁻¹' ball c R
  have hU_open : IsOpen U_t :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℂ) ∈ U_t := by simpa [U_t, γ] using hw
  have h1 : (1 : ℂ) ∈ U_t := by simpa [U_t, γ] using hz
  have h_diff_f : DifferentiableOn ℂ (f ∘ γ) U_t :=
    hf.comp (differentiable_const w |>.add (differentiable_id.smul_const (z - w))).differentiableOn
      fun t ht => ht
  have h_diff_g : DifferentiableOn ℂ (g ∘ γ) U_t :=
    hg.comp (differentiable_const w |>.add (differentiable_id.smul_const (z - w))).differentiableOn
      fun t ht => ht
  have h_ev : (f ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (g ∘ γ) := by
    by_cases hzw : z - w = 0
    · simp [Function.comp_def, γ, hzw, h_eq (mem_ball_self hr)]
    · have h_rad : 0 < r / ‖z - w‖ := div_pos hr (norm_pos_iff.mpr hzw)
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 (r / ‖z - w‖), ball_mem_nhds 0 h_rad, fun t ht => ?_⟩
      refine h_eq ?_
      rw [mem_ball, dist_eq_norm, show γ t - w = t • (z - w) by dsimp [γ]; simp, norm_smul]
      rw [mem_ball, dist_zero_right] at ht
      exact (lt_div_iff₀ (norm_pos_iff.mpr hzw)).mp ht
  have h_conn : IsPreconnected U_t := by
    have hU_conv : Convex ℝ U_t := by
      intro s hs t ht a b ha hb hab
      change w + (a • s + b • t) • (z - w) ∈ ball c R
      have h_eq_pt : w + (a • s + b • t) • (z - w) =
          a • (w + s • (z - w)) + b • (w + t • (z - w)) := by
        rw [smul_add, smul_add, ← smul_assoc, ← smul_assoc]
        have h1' : a • w + b • w = w := by rw [← add_smul, hab, one_smul]
        rw [add_smul]
        abel_nf
        rw [h1']
        abel
      rw [h_eq_pt]
      exact (convex_ball c R) hs ht ha hb hab
    exact hU_conv.isPreconnected
  have h_eq_line := (h_diff_f.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (h_diff_g.analyticOnNhd hU_open) h_conn h0 h_ev
  simpa [γ] using h_eq_line h1

lemma eqOn_tubeDomain_of_eqOn_nonempty_open {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {f g : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (tubeDomain Ω))
    (hg : DifferentiableOn ℂ g (tubeDomain Ω))
    {U : Set (Fin n → ℂ)} (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_sub : U ⊆ tubeDomain Ω)
    (h_eq : EqOn f g U) :
    EqOn f g (tubeDomain Ω) := by
  let S : Set (Fin n → ℂ) := {z ∈ tubeDomain Ω | f =ᶠ[𝓝 z] g}
  have hS_sub : S ⊆ tubeDomain Ω := fun _ hz => hz.1
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_td, hz_eq⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_tubeDomain hΩ_open) z hz_td
    obtain ⟨r', hr'_pos, hr'_eq⟩ := Metric.eventually_nhds_iff.mp hz_eq
    refine Filter.mem_of_superset (ball_mem_nhds z (lt_min hr_pos hr'_pos)) fun w hw => ?_
    refine ⟨hr_sub (ball_subset_ball (min_le_left _ _) hw), ?_⟩
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball z (min r r'), (isOpen_ball.mem_nhds hw), fun y hy =>
        hr'_eq (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _))⟩
  have hSc_open : IsOpen (tubeDomain Ω \ S) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_td, hz_nS⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_tubeDomain hΩ_open) z hz_td
    refine Filter.mem_of_superset (ball_mem_nhds z hr_pos) fun w hw => ⟨hr_sub hw, fun hw_eq => hz_nS ?_⟩
    obtain ⟨r', hr'_pos, hr'_eq⟩ := Metric.eventually_nhds_iff.mp hw_eq.2
    have h_sub_ball : ball w (min r' (r - dist w z)) ⊆ ball z r := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have := dist_triangle y w z
      linarith [min_le_right r' (r - dist w z)]
    have h_r'_pos : 0 < min r' (r - dist w z) :=
      lt_min hr'_pos (sub_pos.mpr (mem_ball.mp hw))
    have h_eq_ball := eqOn_ball_of_eqOn_subball
      (hf.mono hr_sub) (hg.mono hr_sub) hw h_r'_pos h_sub_ball
      (fun y hy => hr'_eq (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _)))
    exact ⟨hz_td, Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball z r, ball_mem_nhds z hr_pos, h_eq_ball⟩⟩
  have hS_ne : (tubeDomain Ω ∩ S).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hU_ne
    exact ⟨z₀, hU_sub hz₀, hU_sub hz₀, Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz₀, h_eq⟩⟩
  have h_sub_S : tubeDomain Ω ⊆ S := by
    intro z hz
    by_contra hz_nS
    have h_cover : tubeDomain Ω ⊆ S ∪ (tubeDomain Ω \ S) := fun y hy => by
      by_cases hyS : y ∈ S <;> [exact Or.inl hyS; exact Or.inr ⟨hy, hyS⟩]
    rcases (isPreconnected_tubeDomain hΩ_conn.isPreconnected).subset_or_subset hS_open hSc_open
        disjoint_sdiff_self_right h_cover with h1 | h2
    · exact hz_nS (h1 hz)
    · obtain ⟨w, hw_td, hw_S⟩ := hS_ne
      exact (h2 hw_td).2 hw_S
  intro z hz
  exact (h_sub_S hz).2.eq_of_nhds

/-! ### 2. Wedge Logarithm and Strip Maps -/

/-- Auxiliary holomorphic function on `ball 0 (1/r)` whose imaginary part on `S¹`
jumps by `-1` at `0` and `+1` at `θ₀`. -/
noncomputable def wedgeLog (r : ℝ) (θ₀ : ℝ) (ζ : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * (Complex.log (1 - (r : ℂ) * ζ) -
    Complex.log (1 - (r : ℂ) * Complex.exp (-I * (θ₀ : ℂ)) * ζ))

lemma re_one_sub_mul_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {u ζ : ℂ}
    (hu : ‖u‖ ≤ 1) (hζ : ‖ζ‖ ≤ 1) :
    0 < (1 - (r : ℂ) * u * ζ).re := by
  have h_norm : ‖(r : ℂ) * u * ζ‖ ≤ r := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖u‖ * ‖ζ‖ ≤ r * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hu hr0) hζ (norm_nonneg _) (by positivity)
      _ = r := by ring
  have h_re : ((r : ℂ) * u * ζ).re ≤ r :=
    (Complex.re_le_norm _).trans h_norm
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma wedgeLog_zero (r θ₀ : ℝ) : wedgeLog r θ₀ 0 = 0 := by
  simp [wedgeLog]

lemma differentiableOn_wedgeLog {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ₀ : ℝ) :
    DifferentiableOn ℂ (wedgeLog r θ₀) (closedBall 0 1) := by
  intro ζ hζ
  rw [mem_closedBall, dist_zero_right] at hζ
  have h1 : 0 < (1 - (r : ℂ) * ζ).re := by
    simpa using re_one_sub_mul_pos hr0 hr1 (u := 1) (by simp) hζ
  have h2 : 0 < (1 - (r : ℂ) * Complex.exp (-I * (θ₀ : ℂ)) * ζ).re := by
    refine re_one_sub_mul_pos hr0 hr1 ?_ hζ
    rw [show -I * (θ₀ : ℂ) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hd1 : DifferentiableAt ℂ (fun z => Complex.log (1 - (r : ℂ) * z)) ζ :=
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h1))).comp ζ
      ((differentiableAt_const 1).sub ((differentiableAt_const (r : ℂ)).mul differentiableAt_id))
  have hd2 : DifferentiableAt ℂ (fun z => Complex.log (1 - (r : ℂ) * Complex.exp (-I * (θ₀ : ℂ)) * z)) ζ :=
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h2))).comp ζ
      ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
  exact ((differentiableAt_const _).mul (hd1.sub hd2)).differentiableWithinAt

lemma continuousOn_wedgeLog {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ₀ : ℝ) :
    ContinuousOn (wedgeLog r θ₀) (closedBall 0 1) :=
  (differentiableOn_wedgeLog hr0 hr1 θ₀).continuousOn

lemma arg_one_sub_exp_I_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * π) :
    Complex.arg (1 - Complex.exp (I * (θ : ℂ))) = (θ - π) / 2 := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h_re_pos : 0 < (1 - Complex.exp (I * (θ : ℂ))).re := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith [sq_pos_of_pos hsin_pos]
  rw [Complex.arg_of_re_nonneg h_re_pos.le]
  have h_norm : ‖1 - Complex.exp (I * (θ : ℂ))‖ = 2 * Real.sin (θ / 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, show I * (θ : ℂ) = (θ : ℂ) * I by ring,
      Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hsq : (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    rw [hsq, Real.sqrt_sq (by linarith)]
  have h_im : (1 - Complex.exp (I * (θ : ℂ))).im / ‖1 - Complex.exp (I * (θ : ℂ))‖ =
      Real.sin ((θ - π) / 2) := by
    rw [h_norm, show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_im, zero_sub]
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ / 2)
    rw [hsin, show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
    field_simp [hsin_pos.ne']
  rw [h_im]
  exact Real.arcsin_sin (by linarith) (by linarith)

lemma arg_one_sub_r_exp_I_abs_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    |Complex.arg (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ)))| < π / 2 := by
  have h_re : 0 < (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))).re := by
    rw [show 1 - (r : ℂ) * Complex.exp (I * (θ : ℂ)) =
        1 - (r : ℂ) * 1 * Complex.exp ((θ : ℂ) * I) by ring_nf]
    refine re_one_sub_mul_pos hr0 hr1 (by simp) ?_
    rw [Complex.norm_exp_ofReal_mul_I]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h_re)

lemma arg_one_sub_r_exp_I_nonneg_of_neg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {θ : ℝ}
    (hθ1 : -π ≤ θ) (hθ2 : θ ≤ 0) :
    0 ≤ Complex.arg (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))) := by
  have h_re : 0 < (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))).re := by
    rw [show 1 - (r : ℂ) * Complex.exp (I * (θ : ℂ)) =
        1 - (r : ℂ) * 1 * Complex.exp ((θ : ℂ) * I) by ring_nf]
    refine re_one_sub_mul_pos hr0 hr1 (by simp) ?_
    rw [Complex.norm_exp_ofReal_mul_I]
  have h_im : 0 ≤ (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))).im := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.sub_im, Complex.one_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp only [zero_mul, add_zero, zero_sub, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos hr0 (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ2 hθ1)
  rw [Complex.arg_of_re_nonneg h_re.le]
  exact Real.arcsin_nonneg.mpr (div_nonneg h_im (norm_nonneg _))

lemma arg_one_sub_r_exp_I_nonpos_of_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {θ : ℝ}
    (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ π) :
    Complex.arg (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))) ≤ 0 := by
  have h_re : 0 < (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))).re := by
    rw [show 1 - (r : ℂ) * Complex.exp (I * (θ : ℂ)) =
        1 - (r : ℂ) * 1 * Complex.exp ((θ : ℂ) * I) by ring_nf]
    refine re_one_sub_mul_pos hr0 hr1 (by simp) ?_
    rw [Complex.norm_exp_ofReal_mul_I]
  have h_im : (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))).im ≤ 0 := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.sub_im, Complex.one_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp only [zero_mul, add_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2)
  rw [Complex.arg_of_re_nonneg h_re.le]
  exact Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg h_im (norm_nonneg _))

/-- Uniform convergence of `arg (1 - r * exp (I * θ))` to `(θ - π) / 2` on `[ε, 2π - ε]`. -/
lemma tendstoUniformly_arg_one_sub {ε : ℝ} (hε : 0 < ε) (_hε_lt : ε < π) :
    TendstoUniformlyOn (fun (r : ℝ) (θ : ℝ) => Complex.arg (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))))
      (fun (θ : ℝ) => (θ - Real.pi) / 2) (𝓝[<] (1 : ℝ)) (Icc ε (2 * Real.pi - ε)) := by
  let F : ℝ × ℝ → ℝ := fun p => Complex.arg (1 - (p.1 : ℂ) * Complex.exp (I * (p.2 : ℂ)))
  have h_cont : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc ε (2 * π - ε)) := by
    intro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, ⟨hθ1, hθ2⟩⟩
    have h_re : 0 < (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))).re := by
      rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      simp only [zero_mul, sub_zero]
      have hsin_pos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos_lt : Real.cos θ < 1 := by
        have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        linarith [sq_pos_of_pos hsin_pos]
      rcases eq_or_lt_of_le hr1 with rfl | hr_lt
      · linarith
      · have : r * Real.cos θ ≤ r := mul_le_of_le_one_right hr0 (Real.cos_le_one θ)
        linarith
    have h_slit : 1 - (r : ℂ) * Complex.exp (I * (θ : ℂ)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl h_re)
    have h_map : Continuous (fun p : ℝ × ℝ => 1 - (p.1 : ℂ) * Complex.exp (I * (p.2 : ℂ))) := by
      fun_prop
    exact (Complex.continuousAt_arg h_slit).comp_continuousWithinAt
      (f := fun p : ℝ × ℝ => 1 - (p.1 : ℂ) * Complex.exp (I * (p.2 : ℂ)))
      (g := Complex.arg) h_map.continuousWithinAt
  have h_unif : UniformContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc ε (2 * π - ε)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  rw [Metric.uniformContinuousOn_iff] at h_unif
  obtain ⟨δ, hδ, h_unif_δ⟩ := h_unif η hη
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ))] with r hr θ hθ
  have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h_dist : dist (1, θ) (r, θ) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.2)]
    linarith [le_max_right (0 : ℝ) (1 - δ), hr.1]
  have hF1 : F (1, θ) = (θ - π) / 2 := by
    simpa [F] using arg_one_sub_exp_I_mul (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [← hF1]
  exact h_unif_δ (1, θ) ⟨h1_mem, hθ⟩ (r, θ) ⟨hr_mem, hθ⟩ h_dist

/-! ### 3. Bochner's Tube Theorem for L-Shapes in `ℂ²` -/

/-- The open unit triangle `{(a, b) | 0 < a ∧ 0 < b ∧ a + b < 1}` in `ℝ × ℝ`. -/
def openUnitTriangle : Set (ℝ × ℝ) :=
  {y | 0 < y.1 ∧ 0 < y.2 ∧ y.1 + y.2 < 1}

lemma isOpen_openUnitTriangle : IsOpen openUnitTriangle := by
  have h1 : IsOpen {y : ℝ × ℝ | 0 < y.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {y : ℝ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {y : ℝ × ℝ | y.1 + y.2 < 1} := isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

lemma convex_openUnitTriangle : Convex ℝ openUnitTriangle := by
  rintro ⟨x₁, x₂⟩ ⟨hx1, hx2, hx12⟩ ⟨y₁, y₂⟩ ⟨hy1, hy2, hy12⟩ a b ha hb hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨by nlinarith, by nlinarith, ?_⟩
    have : a * (x₁ + x₂) + b * (y₁ + y₂) < a * 1 + b * 1 := by
      have h1 : a * (x₁ + x₂) < a * 1 := mul_lt_mul_of_pos_left hx12 ha_pos
      have h2 : b * (y₁ + y₂) ≤ b * 1 := mul_le_mul_of_nonneg_left hy12.le hb
      linarith
    linarith

lemma isConnected_openUnitTriangle : IsConnected openUnitTriangle :=
  ⟨⟨(1 / 4, 1 / 4), by norm_num [openUnitTriangle]⟩, convex_openUnitTriangle.isPreconnected⟩

private lemma wedgeLog_jump_bounds {r ε₀ ρ₁ p φ s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hε₀_le_ρ₁ : ε₀ ≤ ρ₁) (hφ : φ = 2 * π * p)
    (hr_unif : ∀ θ ∈ Icc ε₀ (2 * π - ε₀),
      dist ((θ - π) / 2) (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ)))) < ρ₁)
    (h_cases : s ∈ Icc (-ε₀) ε₀ ∧ s - φ + 2 * π ∈ Icc ε₀ (2 * π - ε₀) ∨
               s ∈ Icc ε₀ (2 * π - ε₀) ∧ s - φ ∈ Icc (-ε₀) ε₀) :
    -(2 * ρ₁ / π) < (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - (p - 1) ∧
      (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - p < 2 * ρ₁ / π := by
  have him : (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im =
      (1 / π) * (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
        Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ)))) := by
    dsimp [wedgeLog]
    rw [show (1 / (π : ℂ)) = ((1 / π : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
    simp only [Complex.sub_im, Complex.log_im]
    congr 2; congr 2; rw [mul_assoc, ← Complex.exp_add]; congr 1; push_cast; ring_nf
  rw [him]
  rcases h_cases with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
  · have h_arg1 := arg_one_sub_r_exp_I_abs_lt hr0 hr1 s
    have h_exp : Complex.exp (I * ((s - φ : ℝ) : ℂ)) =
        Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)) := by
      rw [show ((s - φ + 2 * π : ℝ) : ℂ) = ((s - φ : ℝ) : ℂ) + 2 * π by push_cast; ring]
      rw [mul_add, Complex.exp_add, show I * (2 * π) = 2 * π * I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [h_exp]
    have h_arg2 := hr_unif (s - φ + 2 * π) hs2
    rw [Real.dist_eq] at h_arg2
    have h_a1_lo : -(π / 2) < Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) :=
      (abs_lt.mp h_arg1).1
    have h_a1_hi : Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) < π / 2 :=
      (abs_lt.mp h_arg1).2
    have h_a2_lo : (s - φ + π) / 2 - ρ₁ <
        Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ))) := by
      have := (abs_lt.mp h_arg2).2; linarith
    have h_a2_hi : Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ))) <
        (s - φ + π) / 2 + ρ₁ := by
      have := (abs_lt.mp h_arg2).1; linarith
    have hs_lo : -ε₀ ≤ s := hs1.1
    have hs_hi : s ≤ ε₀ := hs1.2
    have hpi : (0 : ℝ) < π := pi_pos
    constructor
    · have : -(2 * ρ₁) < (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)))) - π * (p - 1) := by
        nlinarith [hφ, hε₀_le_ρ₁]
      have h_mul := mul_lt_mul_of_pos_left this (one_div_pos.mpr hpi)
      have h_lhs : (1 / π) * -(2 * ρ₁) = -(2 * ρ₁ / π) := by ring
      have h_rhs : (1 / π) * ((Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)))) - π * (p - 1)) =
          1 / π * (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)))) - (p - 1) := by
        field_simp [hpi.ne']
      linarith only [h_mul, h_lhs, h_rhs]
    · have : (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)))) - π * p < 2 * ρ₁ := by
        nlinarith [hφ, hε₀_le_ρ₁]
      have h_div := div_lt_div_of_pos_right this hpi
      rw [sub_div, mul_div_cancel_left₀ _ hpi.ne', ← one_div_mul_eq_div] at h_div
      exact h_div
  · have h_arg1 := hr_unif s hs1
    have h_arg2 := arg_one_sub_r_exp_I_abs_lt hr0 hr1 (s - φ)
    rw [Real.dist_eq] at h_arg1
    have h_a1_lo : (s - π) / 2 - ρ₁ < Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) := by
      have := (abs_lt.mp h_arg1).2; linarith
    have h_a1_hi : Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) < (s - π) / 2 + ρ₁ := by
      have := (abs_lt.mp h_arg1).1; linarith
    have h_a2_lo : -(π / 2) < Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ))) :=
      (abs_lt.mp h_arg2).1
    have h_a2_hi : Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ))) < π / 2 :=
      (abs_lt.mp h_arg2).2
    have hs_lo : -ε₀ ≤ s - φ := hs2.1
    have hs_hi : s - φ ≤ ε₀ := hs2.2
    have hpi : (0 : ℝ) < π := pi_pos
    constructor
    · have : -(2 * ρ₁) < (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ)))) - π * (p - 1) := by
        nlinarith [hφ, hε₀_le_ρ₁]
      have h_mul := mul_lt_mul_of_pos_left this (one_div_pos.mpr hpi)
      have h_lhs : (1 / π) * -(2 * ρ₁) = -(2 * ρ₁ / π) := by ring
      have h_rhs : (1 / π) * ((Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ)))) - π * (p - 1)) =
          1 / π * (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ)))) - (p - 1) := by
        field_simp [hpi.ne']
      linarith only [h_mul, h_lhs, h_rhs]
    · have : (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ)))) - π * p < 2 * ρ₁ := by
        nlinarith [hφ, hε₀_le_ρ₁]
      have h_div := div_lt_div_of_pos_right this hpi
      rw [sub_div, mul_div_cancel_left₀ _ hpi.ne', ← one_div_mul_eq_div] at h_div
      exact h_div

/-- Existence of a holomorphic disk `g : ℂ → ℂ × ℂ` centered at `0` whose boundary `S¹`
shifted by `(a, b) ∈ openUnitTriangle` stays inside the `δ`-neighborhood of the L-shape. -/
lemma exists_wedgeDisk {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) (hδ : 0 < δ) :
    ∃ g : ℂ → ℂ × ℂ,
      DifferentiableOn ℂ g (closedBall 0 1) ∧
      g 0 = (0, 0) ∧
      ∀ θ : ℝ,
        (a + (g (Complex.exp (I * (θ : ℂ)))).1.im,
         b + (g (Complex.exp (I * (θ : ℂ)))).2.im) ∈
          (Ioo (-δ) 1 ×ˢ Ioo (-δ) δ) ∪ (Ioo (-δ) δ ×ˢ Ioo (-δ) 1) := by
  let gap := 1 - (a + b)
  have hgap : 0 < gap := sub_pos.mpr hab
  let p₁ := a + gap / 3
  let p₂ := b + gap / 3
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith
  have hp₂_pos : 0 < p₂ := by dsimp [p₂]; linarith
  have hap₁ : a < p₁ := by dsimp [p₁]; linarith
  have hbp₂ : b < p₂ := by dsimp [p₂]; linarith
  have hp₁₂ : p₁ + p₂ < 1 := by dsimp [p₁, p₂, gap]; linarith
  let η := (1 - (p₁ + p₂)) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let θ₁ := 2 * π * p₁
  let α := 2 * π * (p₁ + η)
  let θ₂ := 2 * π * p₂
  have hθ₁_pos : 0 < θ₁ := mul_pos (by positivity) hp₁_pos
  have hθ₂_pos : 0 < θ₂ := mul_pos (by positivity) hp₂_pos
  have hθ₁_lt_α : θ₁ < α := by dsimp [θ₁, α]; nlinarith [pi_pos]
  have hα_θ₂_lt : α + θ₂ < 2 * π := by
    dsimp [α, θ₂, η]
    nlinarith [pi_pos]
  let δ₀ := min (min (δ / 2) ((1 - a / p₁) / 2)) ((1 - b / p₂) / 2)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (lt_min (by linarith) ?_) ?_
    · exact div_pos (sub_pos.mpr ((div_lt_one hp₁_pos).mpr hap₁)) zero_lt_two
    · exact div_pos (sub_pos.mpr ((div_lt_one hp₂_pos).mpr hbp₂)) zero_lt_two
  let ρ₁ := min (δ₀ * p₁ / a * π / 4) (δ₀ * p₂ / b * π / 4)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  let ε₀ := min (min (min (θ₁ / 4) (θ₂ / 4)) (min ((α - θ₁) / 4) ((2 * π - (α + θ₂)) / 4))) ρ₁
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    refine lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))) hρ₁_pos
  have hε₀_lt_pi : ε₀ < π := by
    have hp₁_lt : p₁ < 1 := by dsimp [p₁, gap]; linarith
    have : θ₁ / 4 < (2 * π) / 4 := by dsimp [θ₁]; nlinarith [pi_pos]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [pi_pos])))
  have hε₀_le_ρ₁ : ε₀ ≤ ρ₁ := min_le_right _ _
  -- Use `tendstoUniformly_arg_one_sub` on `[ε₀, 2π - ε₀]` to pick `r ∈ (0, 1)`.
  have h_unif := tendstoUniformly_arg_one_sub hε₀_pos hε₀_lt_pi
  rw [Metric.tendstoUniformlyOn_iff] at h_unif
  obtain ⟨r, hr_unif, hr_bd⟩ := ((h_unif ρ₁ hρ₁_pos).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr0 : 0 ≤ r := hr_bd.1.le
  have hr1 : r < 1 := hr_bd.2
  let g : ℂ → ℂ × ℂ := fun ζ =>
    (-(a / p₁ : ℂ) * wedgeLog r θ₁ ζ,
     -(b / p₂ : ℂ) * wedgeLog r θ₂ (Complex.exp (-I * (α : ℂ)) * ζ))
  refine ⟨g, ?_, ?_, ?_⟩
  · refine DifferentiableOn.prodMk ?_ ?_
    · exact (differentiableOn_const _).mul (differentiableOn_wedgeLog hr0 hr1 θ₁)
    · refine (differentiableOn_const _).mul ?_
      refine (differentiableOn_wedgeLog hr0 hr1 θ₂).comp
        ((differentiableOn_const _).mul differentiableOn_id) fun ζ hζ => ?_
      rw [mem_closedBall, dist_zero_right] at hζ ⊢
      rw [norm_mul, show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hζ
  · simp [g, wedgeLog_zero]
  · intro θ
    -- Helper: shift `θ` into `[-ε₀, 2π - ε₀)` via periodicity of `exp (I * θ)`.
    let k : ℤ := ⌊(θ + ε₀) / (2 * π)⌋
    let θ' : ℝ := θ - k * (2 * π)
    have hθ'_0 : -ε₀ ≤ θ' := by
      dsimp [θ', k]
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have h_le := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ + ε₀) / (2 * π)))
      linarith
    have hθ'_2pi : θ' < 2 * π - ε₀ := by
      dsimp [θ', k]
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have h_lt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ + ε₀) / (2 * π)))
      linarith
    have hexp_eq : Complex.exp (I * (θ : ℂ)) = Complex.exp (I * (θ' : ℂ)) := by
      rw [show (θ : ℂ) = (θ' : ℂ) + (k : ℂ) * (2 * π) by dsimp [θ']; push_cast; ring]
      rw [mul_add, Complex.exp_add]
      have hper : Complex.exp (I * ((k : ℂ) * (2 * π))) = 1 := by
        rw [show I * ((k : ℂ) * (2 * π)) = (k : ℂ) * (2 * π * I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [hper, mul_one]
    -- Helper to compute `Im (wedgeLog r φ (exp (I * t)))`.
    have him_wedge : ∀ φ t : ℝ,
        (wedgeLog r φ (Complex.exp (I * (t : ℂ)))).im =
          (1 / π) * (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (t : ℂ))) -
            Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((t - φ : ℝ) : ℂ)))) := by
      intro φ t
      dsimp [wedgeLog]
      rw [show (1 / (π : ℂ)) = ((1 / π : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
      simp only [Complex.sub_im, Complex.log_im]
      congr 2
      congr 2
      rw [mul_assoc, ← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
    -- Bound on `u₁` for any `t ∈ [0, 2π)`:
    -- We check all 4 regions of `θ' ∈ [0, 2π)`:
    -- 1. `[0, ε₀]` (near `0`): `u₁ ∈ (-δ₀, a/p₁ + δ₀)`, `u₂ ∈ (-δ₀, δ₀)`.
    -- 2. `[ε₀, θ₁ - ε₀]` (first arm): `u₁ ∈ (a/p₁ - δ₀, a/p₁ + δ₀)`, `u₂ ∈ (-δ₀, δ₀)`.
    -- 3. `[θ₁ - ε₀, θ₁ + ε₀]` (near `θ₁`): `u₁ ∈ (-δ₀, a/p₁ + δ₀)`, `u₂ ∈ (-δ₀, δ₀)`.
    -- 4. `[θ₁ + ε₀, α - ε₀]`: `u₁ ∈ (-δ₀, δ₀)`, `u₂ ∈ (-δ₀, δ₀)`.
    -- 5. `[α - ε₀, α + θ₂ + ε₀]`: `u₁ ∈ (-δ₀, δ₀)`, `u₂ ∈ (-δ₀, b/p₂ + δ₀)`.
    -- 6. `[α + θ₂ + ε₀, 2π)`: `u₁ ∈ (-δ₀, δ₀)`, `u₂ ∈ (-δ₀, δ₀)`.
    have h_u1_global : ∀ t : ℝ,
        a + (-(a / p₁ : ℂ) * wedgeLog r θ₁ (Complex.exp (I * (t : ℂ)))).im =
          a * (1 - (1 / p₁) * (wedgeLog r θ₁ (Complex.exp (I * (t : ℂ)))).im) := by
      intro t
      rw [show (-(a / p₁ : ℂ)) = ((-(a / p₁) : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
      ring
    have h_u2_global : ∀ t : ℝ,
        b + (-(b / p₂ : ℂ) * wedgeLog r θ₂ (Complex.exp (-I * (α : ℂ)) * Complex.exp (I * (t : ℂ)))).im =
          b * (1 - (1 / p₂) * (wedgeLog r θ₂ (Complex.exp (I * ((t - α : ℝ) : ℂ)))).im) := by
      intro t
      rw [show Complex.exp (-I * (α : ℂ)) * Complex.exp (I * (t : ℂ)) =
          Complex.exp (I * ((t - α : ℝ) : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      rw [show (-(b / p₂ : ℂ)) = ((-(b / p₂) : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
      ring
    -- Helper: if `s ∈ Icc ε₀ (2π - ε₀)` and `s - φ ∈ Icc ε₀ (2π - ε₀)`, then `Im(wedgeLog) ≈ φ/(2π) = p`.
    have h_diff_in : ∀ {φ s : ℝ}, s ∈ Icc ε₀ (2 * π - ε₀) → s - φ ∈ Icc ε₀ (2 * π - ε₀) →
        |(wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - φ / (2 * π)| < 2 * ρ₁ / π := by
      intro φ s hs1 hs2
      rw [him_wedge]
      have h1 := hr_unif s hs1
      have h2 := hr_unif (s - φ) hs2
      rw [Real.dist_eq, abs_sub_comm] at h1 h2
      have h_id : (1 / π) * (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ)))) - φ / (2 * π) =
          (1 / π) * ((Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) - (s - π) / 2) -
            (Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ))) - (s - φ - π) / 2)) := by
        ring
      rw [h_id, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
      have h_tri := (abs_sub _ _).trans_lt (add_lt_add h1 h2)
      calc (1 / π) * |Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) - (s - π) / 2 -
            (Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ : ℝ) : ℂ))) - (s - φ - π) / 2)|
          < (1 / π) * (ρ₁ + ρ₁) := mul_lt_mul_of_pos_left h_tri (by positivity)
        _ = 2 * ρ₁ / π := by ring
    -- Helper: if `s ∈ Icc ε₀ (2π - ε₀)` and `s - φ + 2π ∈ Icc ε₀ (2π - ε₀)`, then `Im(wedgeLog) ≈ φ/(2π) - 1`.
    have h_diff_wrap : ∀ {φ s : ℝ}, s ∈ Icc ε₀ (2 * π - ε₀) → s - φ + 2 * π ∈ Icc ε₀ (2 * π - ε₀) →
        |(wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - (φ / (2 * π) - 1)| < 2 * ρ₁ / π := by
      intro φ s hs1 hs2
      rw [him_wedge]
      have h_exp : Complex.exp (I * ((s - φ : ℝ) : ℂ)) = Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)) := by
        rw [show ((s - φ + 2 * π : ℝ) : ℂ) = ((s - φ : ℝ) : ℂ) + 2 * π by push_cast; ring]
        rw [mul_add, Complex.exp_add, show I * (2 * π) = 2 * π * I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [h_exp]
      have h1 := hr_unif s hs1
      have h2 := hr_unif (s - φ + 2 * π) hs2
      rw [Real.dist_eq, abs_sub_comm] at h1 h2
      have h_id : (1 / π) * (Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) -
          Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ)))) - (φ / (2 * π) - 1) =
          (1 / π) * ((Complex.arg (1 - (r : ℂ) * Complex.exp (I * (s : ℂ))) - (s - π) / 2) -
            (Complex.arg (1 - (r : ℂ) * Complex.exp (I * ((s - φ + 2 * π : ℝ) : ℂ))) -
              (s - φ + 2 * π - π) / 2)) := by
        field_simp [pi_pos.ne']; ring
      rw [h_id, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
      have h_tri := (abs_sub _ _).trans_lt (add_lt_add h1 h2)
      calc (1 / π) * _ < (1 / π) * (ρ₁ + ρ₁) := mul_lt_mul_of_pos_left h_tri (by positivity)
        _ = 2 * ρ₁ / π := by ring
    -- Helper: global bound on `u_j` when the *other* term is near `0`:
    -- If `s ∈ [-ε₀, ε₀]` and `s - φ + 2π ∈ [ε₀, 2π - ε₀]`, then `1 - (1/p) * Im(wedgeLog) ∈ (-δ₀, a/p + δ₀)`.
    have h_jump_bounds : ∀ {p φ s : ℝ}, φ = 2 * π * p →
        (s ∈ Icc (-ε₀) ε₀ ∧ s - φ + 2 * π ∈ Icc ε₀ (2 * π - ε₀) ∨
         s ∈ Icc ε₀ (2 * π - ε₀) ∧ s - φ ∈ Icc (-ε₀) ε₀) →
        -(2 * ρ₁ / π) < (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - (p - 1) ∧
          (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - p < 2 * ρ₁ / π :=
      fun hφ hc => wedgeLog_jump_bounds hr0 hr1 hε₀_le_ρ₁ hφ hr_unif hc
    -- Convert bounds on `Im(wedgeLog)` into bounds on `u₁` and `u₂`.
    have h_arm : ∀ {c p φ s : ℝ}, 0 < c → 0 < p → c < p →
        2 * ρ₁ / π ≤ δ₀ * p / c / 2 → δ₀ ≤ (1 - c / p) / 2 →
        -(2 * ρ₁ / π) < (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - (p - 1) →
        (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - p < 2 * ρ₁ / π →
        c * (1 - (1 / p) * (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im) ∈ Ioo (-δ) 1 := by
      intro c p φ s hc hp _ hρ_bd hδ₀_2 hlo hhi
      have h_cp : 0 < c / p := div_pos hc hp
      have h_err : (c / p) * (2 * ρ₁ / π) ≤ δ₀ / 2 := by
        calc (c / p) * (2 * ρ₁ / π) ≤ (c / p) * (δ₀ * p / c / 2) :=
              mul_le_mul_of_nonneg_left hρ_bd h_cp.le
          _ = δ₀ / 2 := by field_simp [hc.ne', hp.ne']
      have hδ₀_1 : δ₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h_eq : c * (1 - (1 / p) * (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im) =
          (c / p) * (p - (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im) := by
        field_simp [hp.ne']
      rw [h_eq]
      refine ⟨?_, ?_⟩
      · have h_lt1 : -(2 * ρ₁ / π) < p - (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im := by linarith
        have h_lt2 := mul_lt_mul_of_pos_left h_lt1 h_cp
        linarith
      · have h_lt1 : p - (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im < 1 + 2 * ρ₁ / π := by linarith
        have h_lt2 := mul_lt_mul_of_pos_left h_lt1 h_cp
        linarith
    have h_zero : ∀ {c p φ s : ℝ}, 0 < c → 0 < p →
        2 * ρ₁ / π ≤ δ₀ * p / c / 2 →
        |(wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im - p| < 2 * ρ₁ / π →
        c * (1 - (1 / p) * (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im) ∈ Ioo (-δ) δ := by
      intro c p φ s hc hp hρ_bd hs
      have h_cp : 0 < c / p := div_pos hc hp
      have h_err : (c / p) * (2 * ρ₁ / π) ≤ δ₀ / 2 := by
        calc (c / p) * (2 * ρ₁ / π) ≤ (c / p) * (δ₀ * p / c / 2) :=
              mul_le_mul_of_nonneg_left hρ_bd h_cp.le
          _ = δ₀ / 2 := by field_simp [hc.ne', hp.ne']
      have hδ₀_1 : δ₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h_eq : c * (1 - (1 / p) * (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im) =
          (c / p) * (p - (wedgeLog r φ (Complex.exp (I * (s : ℂ)))).im) := by
        field_simp [hp.ne']
      rw [h_eq]
      have h1 := (abs_lt.mp hs).1
      have h2 := (abs_lt.mp hs).2
      have h_lt1 := mul_lt_mul_of_pos_left (by linarith : -(2 * ρ₁ / π) < p - _) h_cp
      have h_lt2 := mul_lt_mul_of_pos_left (by linarith : p - _ < 2 * ρ₁ / π) h_cp
      exact ⟨by linarith, by linarith⟩
    have hρ_bd1 : 2 * ρ₁ / π ≤ δ₀ * p₁ / a / 2 := by
      calc 2 * ρ₁ / π ≤ 2 * (δ₀ * p₁ / a * π / 4) / π := by gcongr; exact min_le_left _ _
        _ = δ₀ * p₁ / a / 2 := by field_simp [pi_pos.ne']; ring
    have hρ_bd2 : 2 * ρ₁ / π ≤ δ₀ * p₂ / b / 2 := by
      calc 2 * ρ₁ / π ≤ 2 * (δ₀ * p₂ / b * π / 4) / π := by gcongr; exact min_le_right _ _
        _ = δ₀ * p₂ / b / 2 := by field_simp [pi_pos.ne']; ring
    have hδ₀_a : δ₀ ≤ (1 - a / p₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₀_b : δ₀ ≤ (1 - b / p₂) / 2 := min_le_right _ _
    have h_u1_arm : ∀ s : ℝ,
        -(2 * ρ₁ / π) < (wedgeLog r θ₁ (Complex.exp (I * (s : ℂ)))).im - (p₁ - 1) →
        (wedgeLog r θ₁ (Complex.exp (I * (s : ℂ)))).im - p₁ < 2 * ρ₁ / π →
        a * (1 - (1 / p₁) * (wedgeLog r θ₁ (Complex.exp (I * (s : ℂ)))).im) ∈ Ioo (-δ) 1 := fun s =>
      h_arm ha hp₁_pos hap₁ hρ_bd1 hδ₀_a
    have h_u1_zero : ∀ s : ℝ,
        |(wedgeLog r θ₁ (Complex.exp (I * (s : ℂ)))).im - p₁| < 2 * ρ₁ / π →
        a * (1 - (1 / p₁) * (wedgeLog r θ₁ (Complex.exp (I * (s : ℂ)))).im) ∈ Ioo (-δ) δ := fun s =>
      h_zero ha hp₁_pos hρ_bd1
    have h_u2_arm : ∀ s : ℝ,
        -(2 * ρ₁ / π) < (wedgeLog r θ₂ (Complex.exp (I * (s : ℂ)))).im - (p₂ - 1) →
        (wedgeLog r θ₂ (Complex.exp (I * (s : ℂ)))).im - p₂ < 2 * ρ₁ / π →
        b * (1 - (1 / p₂) * (wedgeLog r θ₂ (Complex.exp (I * (s : ℂ)))).im) ∈ Ioo (-δ) 1 := fun s =>
      h_arm hb hp₂_pos hbp₂ hρ_bd2 hδ₀_b
    have h_u2_zero : ∀ s : ℝ,
        |(wedgeLog r θ₂ (Complex.exp (I * (s : ℂ)))).im - p₂| < 2 * ρ₁ / π →
        b * (1 - (1 / p₂) * (wedgeLog r θ₂ (Complex.exp (I * (s : ℂ)))).im) ∈ Ioo (-δ) δ := fun s =>
      h_zero hb hp₂_pos hρ_bd2
    -- Replace `θ` with `θ' ∈ [0, 2π)` and split into the 4 intervals.
    rw [hexp_eq, h_u1_global, h_u2_global]
    have hε₀_1 : ε₀ ≤ θ₁ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hε₀_2 : ε₀ ≤ θ₂ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hε₀_3 : ε₀ ≤ (α - θ₁) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hε₀_4 : ε₀ ≤ (2 * π - (α + θ₂)) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hθ₁_div : θ₁ / (2 * π) = p₁ := by dsimp [θ₁]; field_simp [pi_pos.ne']
    have hθ₂_div : θ₂ / (2 * π) = p₂ := by dsimp [θ₂]; field_simp [pi_pos.ne']
    by_cases h_case1 : θ' ≤ θ₁ + ε₀
    · refine Or.inl ⟨?_, ?_⟩
      · by_cases hc1 : θ' ≤ ε₀
        · have hbnd := h_jump_bounds (p := p₁) (φ := θ₁) (s := θ') rfl
            (Or.inl ⟨⟨by linarith only [hθ'_0, hε₀_pos], hc1⟩,
              ⟨by linarith only [hθ'_0, hθ₁_lt_α, hα_θ₂_lt, hθ₂_pos, hε₀_pos, hε₀_2, hε₀_4],
               by linarith only [hc1, hθ₁_pos, hε₀_1, hε₀_pos]⟩⟩)
          exact h_u1_arm θ' hbnd.1 hbnd.2
        · by_cases hc2 : θ' ≤ θ₁ - ε₀
          · have hd := h_diff_wrap (φ := θ₁) (s := θ')
              ⟨by linarith only [hc1], by linarith only [hc2, hθ₁_lt_α, hα_θ₂_lt, hθ₂_pos, hε₀_pos, hε₀_2, hε₀_4]⟩
              ⟨by linarith only [hθ'_0, hθ₁_lt_α, hα_θ₂_lt, hθ₂_pos, hε₀_pos, hε₀_2, hε₀_4],
               by linarith only [hc2]⟩
            rw [hθ₁_div] at hd
            exact h_u1_arm θ' (abs_lt.mp hd).1 (by linarith only [(abs_lt.mp hd).2])
          · have hbnd := h_jump_bounds (p := p₁) (φ := θ₁) (s := θ') rfl
              (Or.inr ⟨⟨by linarith only [hc2, hε₀_1, hε₀_pos],
                by linarith only [h_case1, hθ₁_lt_α, hα_θ₂_lt, hθ₂_pos, hε₀_pos, hε₀_2, hε₀_4]⟩,
                ⟨by linarith only [hc2], by linarith only [h_case1]⟩⟩)
            exact h_u1_arm θ' hbnd.1 hbnd.2
      · have h_exp2 : Complex.exp (I * ((θ' - α : ℝ) : ℂ)) =
            Complex.exp (I * ((θ' - α + 2 * π : ℝ) : ℂ)) := by
          rw [show ((θ' - α + 2 * π : ℝ) : ℂ) = ((θ' - α : ℝ) : ℂ) + 2 * π by push_cast; ring]
          rw [mul_add, Complex.exp_add, show I * (2 * π) = 2 * π * I by ring,
            Complex.exp_two_pi_mul_I, mul_one]
        have him2 : (wedgeLog r θ₂ (Complex.exp (I * ((θ' - α : ℝ) : ℂ)))).im =
            (wedgeLog r θ₂ (Complex.exp (I * ((θ' - α + 2 * π : ℝ) : ℂ)))).im := by
          rw [h_exp2]
        rw [him2]
        have hd := h_diff_in (φ := θ₂) (s := θ' - α + 2 * π)
          ⟨by linarith only [hθ'_0, hε₀_pos, hε₀_4, hα_θ₂_lt, hθ₂_pos],
           by linarith only [h_case1, hε₀_3, hε₀_pos]⟩
          ⟨by linarith only [hθ'_0, hε₀_pos, hε₀_4, hα_θ₂_lt],
           by linarith only [h_case1, hε₀_3, hθ₂_pos, hε₀_pos]⟩
        rw [hθ₂_div] at hd
        exact h_u2_zero (θ' - α + 2 * π) hd
    · by_cases h_case2 : θ' ≤ α - ε₀
      · refine Or.inl ⟨?_, ?_⟩
        · have hd := h_diff_in (φ := θ₁) (s := θ')
            ⟨by linarith only [h_case1, hθ₁_pos, hε₀_pos],
             by linarith only [h_case2, hα_θ₂_lt, hθ₂_pos, hε₀_pos, hε₀_2, hε₀_4]⟩
            ⟨by linarith only [h_case1],
             by linarith only [h_case2, hα_θ₂_lt, hθ₂_pos, hθ₁_pos, hε₀_pos, hε₀_2, hε₀_4]⟩
          rw [hθ₁_div] at hd
          exact h_u1_arm θ' (by linarith only [(abs_lt.mp hd).1]) (abs_lt.mp hd).2
        · have h_exp2 : Complex.exp (I * ((θ' - α : ℝ) : ℂ)) =
              Complex.exp (I * ((θ' - α + 2 * π : ℝ) : ℂ)) := by
            rw [show ((θ' - α + 2 * π : ℝ) : ℂ) = ((θ' - α : ℝ) : ℂ) + 2 * π by push_cast; ring]
            rw [mul_add, Complex.exp_add, show I * (2 * π) = 2 * π * I by ring,
              Complex.exp_two_pi_mul_I, mul_one]
          have him2 : (wedgeLog r θ₂ (Complex.exp (I * ((θ' - α : ℝ) : ℂ)))).im =
              (wedgeLog r θ₂ (Complex.exp (I * ((θ' - α + 2 * π : ℝ) : ℂ)))).im := by
            rw [h_exp2]
          rw [him2]
          have hd := h_diff_in (φ := θ₂) (s := θ' - α + 2 * π)
            ⟨by linarith only [h_case1, hθ₁_pos, hε₀_pos, hε₀_4, hα_θ₂_lt, hθ₂_pos],
             by linarith only [h_case2]⟩
            ⟨by linarith only [h_case1, hθ₁_pos, hε₀_pos, hε₀_4, hα_θ₂_lt],
             by linarith only [h_case2, hθ₂_pos]⟩
          rw [hθ₂_div] at hd
          exact h_u2_zero (θ' - α + 2 * π) hd
      · by_cases h_case3 : θ' ≤ α + θ₂ + ε₀
        · refine Or.inr ⟨?_, ?_⟩
          · have hd := h_diff_in (φ := θ₁) (s := θ')
              ⟨by linarith only [h_case2, hθ₁_pos, hε₀_1, hε₀_3, hε₀_pos],
               by linarith only [h_case3, hε₀_4, hε₀_pos]⟩
              ⟨by linarith only [h_case2, hε₀_3, hε₀_pos],
               by linarith only [h_case3, hε₀_4, hθ₁_pos, hε₀_pos]⟩
            rw [hθ₁_div] at hd
            exact h_u1_zero θ' hd
          · by_cases hc1 : θ' - α ≤ ε₀
            · have h_s3 : ε₀ ≤ θ' - α - θ₂ + 2 * π := by
                have h4e4 : α + θ₂ + 4 * ε₀ ≤ 2 * π := by linarith only [hε₀_4]
                have h_a : 0 < α := lt_trans hθ₁_pos hθ₁_lt_α
                linarith only [h_case2, h4e4, h_a, hε₀_pos]
              have h_s4 : θ' - α - θ₂ + 2 * π ≤ 2 * π - ε₀ := by
                have h4e2 : 4 * ε₀ ≤ θ₂ := by linarith only [hε₀_2]
                linarith only [hc1, h4e2, hε₀_pos]
              have hbnd := h_jump_bounds (p := p₂) (φ := θ₂) (s := θ' - α) rfl
                (Or.inl ⟨⟨by linarith only [h_case2], hc1⟩, ⟨h_s3, h_s4⟩⟩)
              exact h_u2_arm (θ' - α) hbnd.1 hbnd.2
            · by_cases hc2 : θ' - α ≤ θ₂ - ε₀
              · have hd := h_diff_wrap (φ := θ₂) (s := θ' - α)
                  ⟨by linarith only [hc1], by linarith only [hc2, hε₀_4, hα_θ₂_lt, hθ₁_pos, hθ₁_lt_α, hε₀_pos]⟩
                  ⟨by linarith only [hc1, hε₀_4, hθ₁_pos, hθ₁_lt_α, hε₀_pos], by linarith only [hc2]⟩
                rw [hθ₂_div] at hd
                exact h_u2_arm (θ' - α) (abs_lt.mp hd).1 (by linarith only [(abs_lt.mp hd).2])
              · have h_gt : θ₂ - ε₀ < θ' - α := lt_of_not_ge hc2
                have h_s1 : ε₀ ≤ θ' - α := by linarith only [h_gt, hε₀_2, hε₀_pos]
                have h_s2 : θ' - α ≤ 2 * π - ε₀ := by
                  linarith only [h_case3, hθ₁_pos, hθ₁_lt_α, hε₀_4, hε₀_pos]
                have h_s3 : -ε₀ ≤ θ' - α - θ₂ := by linarith only [h_gt]
                have h_s4 : θ' - α - θ₂ ≤ ε₀ := by linarith only [h_case3]
                have hbnd := h_jump_bounds (p := p₂) (φ := θ₂) (s := θ' - α) rfl
                  (Or.inr ⟨⟨h_s1, h_s2⟩, ⟨h_s3, h_s4⟩⟩)
                exact h_u2_arm (θ' - α) hbnd.1 hbnd.2
        · refine Or.inl ⟨?_, ?_⟩
          · have hd := h_diff_in (φ := θ₁) (s := θ')
              ⟨by linarith only [h_case3, hθ₁_pos, hθ₂_pos, hθ₁_lt_α, hε₀_1, hε₀_pos],
               hθ'_2pi.le⟩
              ⟨by linarith only [h_case3, hθ₂_pos, hθ₁_lt_α, hε₀_3, hε₀_pos],
               by linarith only [hθ'_2pi, hθ₁_pos, hε₀_1, hε₀_pos]⟩
            rw [hθ₁_div] at hd
            exact h_u1_arm θ' (by linarith only [(abs_lt.mp hd).1]) (abs_lt.mp hd).2
          · have hd := h_diff_in (φ := θ₂) (s := θ' - α)
              ⟨by linarith only [h_case3, hθ₂_pos, hε₀_2, hε₀_pos],
               by linarith only [hθ'_2pi, hθ₁_pos, hθ₁_lt_α, hε₀_pos]⟩
              ⟨by linarith only [h_case3],
               by linarith only [hθ'_2pi, hθ₁_pos, hθ₁_lt_α, hθ₂_pos, hε₀_pos]⟩
            rw [hθ₂_div] at hd
            exact h_u2_zero (θ' - α) hd

/-- Explicit holomorphic strip map `ψ : ℂ → ℂ` on `closedBall 0 1` with `ψ 0 = 0`,
`1 ∈ ψ '' ball 0 1`, and `ψ '' ball 0 1 ⊆ {w | -ε < w.re < 1 + ε ∧ |w.im| < ε}`. -/
lemma exists_stripMap {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℂ → ℂ, ∃ w₁ ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ ψ (closedBall 0 1) ∧
      ψ 0 = 0 ∧
      ψ w₁ = 1 ∧
      ∀ w ∈ ball (0 : ℂ) 1, -ε < (ψ w).re ∧ (ψ w).re < 1 + ε ∧ |(ψ w).im| < ε := by
  let ε₁ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le_ε : ε₁ ≤ ε := min_le_left _ _
  let M := π / ε₁ + 1
  have hM_pos : 0 < M := by positivity
  have h_pi_div_M : π / M < ε₁ := by
    rw [div_lt_iff₀ hM_pos]
    have : π < π + ε₁ := by linarith
    calc π < π + ε₁ := this
      _ = ε₁ * (π / ε₁ + 1) := by field_simp [hε₁_pos.ne']
  let s := (Real.exp M - 1) / (Real.exp M + 1)
  have hexpM_gt1 : 1 < Real.exp M := Real.one_lt_exp_iff.mpr hM_pos
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt1 : s < 1 := by
    dsimp [s]
    rw [div_lt_one (by positivity)]
    linarith
  have hs_log : Real.log ((1 + s) / (1 - s)) = M := by
    have h1 : 1 + s = 2 * Real.exp M / (Real.exp M + 1) := by
      dsimp [s]; field_simp [(by positivity : Real.exp M + 1 ≠ 0)]; ring
    have h2 : 1 - s = 2 / (Real.exp M + 1) := by
      dsimp [s]; field_simp [(by positivity : Real.exp M + 1 ≠ 0)]; ring
    rw [h1, h2, div_div_div_cancel_right₀ (by positivity), mul_div_cancel_left₀ _ two_ne_zero,
      Real.log_exp]
  let c := (1 + ε₁ / 2) / (2 * M)
  have hc_pos : 0 < c := by positivity
  have hcM : c * M = 1 / 2 + ε₁ / 4 := by dsimp [c]; field_simp [hM_pos.ne']; ring
  have hcpi : c * π < ε₁ := by
    have h1 : 1 + ε₁ / 2 ≤ 2 := by linarith
    calc c * π = ((1 + ε₁ / 2) / 2) * (π / M) := by dsimp [c]; ring
      _ ≤ 1 * (π / M) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = π / M := one_mul _
      _ < ε₁ := h_pi_div_M
  let ψ₀ : ℂ → ℂ := fun w =>
    (1 / 2 : ℂ) + (c : ℂ) * (Complex.log (1 + (s : ℂ) * w) - Complex.log (1 - (s : ℂ) * w))
  have hψ₀_diff : DifferentiableOn ℂ ψ₀ (closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    have h1 : 0 < (1 + (s : ℂ) * w).re := by
      have := re_one_sub_mul_pos hs_pos.le hs_lt1 (u := -1) (by simp) hw
      simpa using this
    have h2 : 0 < (1 - (s : ℂ) * w).re := by
      simpa using re_one_sub_mul_pos hs_pos.le hs_lt1 (u := 1) (by simp) hw
    have hd1 : DifferentiableAt ℂ (fun z => Complex.log (1 + (s : ℂ) * z)) w :=
      (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h1))).comp w
        ((differentiableAt_const 1).add ((differentiableAt_const (s : ℂ)).mul differentiableAt_id))
    have hd2 : DifferentiableAt ℂ (fun z => Complex.log (1 - (s : ℂ) * z)) w :=
      (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h2))).comp w
        ((differentiableAt_const 1).sub ((differentiableAt_const (s : ℂ)).mul differentiableAt_id))
    exact ((differentiableAt_const _).add ((differentiableAt_const _).mul (hd1.sub hd2))).differentiableWithinAt
  have hψ₀_bounds : ∀ w ∈ closedBall (0 : ℂ) 1,
      -ε < (ψ₀ w).re ∧ (ψ₀ w).re < 1 + ε ∧ |(ψ₀ w).im| < ε := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    have h1_re : 0 < (1 + (s : ℂ) * w).re := by
      have := re_one_sub_mul_pos hs_pos.le hs_lt1 (u := -1) (by simp) hw
      simpa using this
    have h2_re : 0 < (1 - (s : ℂ) * w).re := by
      simpa using re_one_sub_mul_pos hs_pos.le hs_lt1 (u := 1) (by simp) hw
    have h1_ne : 1 + (s : ℂ) * w ≠ 0 := fun h => by rw [h] at h1_re; simp at h1_re
    have h2_ne : 1 - (s : ℂ) * w ≠ 0 := fun h => by rw [h] at h2_re; simp at h2_re
    have h1_norm_lo : 1 - s ≤ ‖1 + (s : ℂ) * w‖ := by
      have hsw : ‖(s : ℂ) * w‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_of_le_one_right hs_pos.le hw
      have h_sub := norm_sub_norm_le 1 (-((s : ℂ) * w))
      rw [norm_neg, sub_neg_eq_add] at h_sub
      calc 1 - s ≤ ‖(1 : ℂ)‖ - ‖(s : ℂ) * w‖ := by rw [norm_one]; linarith
        _ ≤ ‖(1 : ℂ) + (s : ℂ) * w‖ := h_sub
    have h1_norm_hi : ‖1 + (s : ℂ) * w‖ ≤ 1 + s := by
      have hsw : ‖(s : ℂ) * w‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_of_le_one_right hs_pos.le hw
      exact (norm_add_le 1 ((s : ℂ) * w)).trans (by rw [norm_one]; linarith)
    have h2_norm_lo : 1 - s ≤ ‖1 - (s : ℂ) * w‖ := by
      have hsw : ‖(s : ℂ) * w‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_of_le_one_right hs_pos.le hw
      calc 1 - s ≤ ‖(1 : ℂ)‖ - ‖(s : ℂ) * w‖ := by rw [norm_one]; linarith
        _ ≤ ‖1 - (s : ℂ) * w‖ := norm_sub_norm_le 1 ((s : ℂ) * w)
    have h2_norm_hi : ‖1 - (s : ℂ) * w‖ ≤ 1 + s := by
      have hsw : ‖(s : ℂ) * w‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_of_le_one_right hs_pos.le hw
      exact (norm_sub_le 1 ((s : ℂ) * w)).trans (by rw [norm_one]; linarith)
    have h_log_re : |Real.log ‖1 + (s : ℂ) * w‖ - Real.log ‖1 - (s : ℂ) * w‖| ≤ M := by
      rw [← Real.log_div (norm_pos_iff.mpr h1_ne).ne' (norm_pos_iff.mpr h2_ne).ne', abs_le]
      have h_div_hi : ‖1 + (s : ℂ) * w‖ / ‖1 - (s : ℂ) * w‖ ≤ (1 + s) / (1 - s) :=
        div_le_div₀ (by positivity) h1_norm_hi (by linarith) h2_norm_lo
      have h_div_lo : (1 - s) / (1 + s) ≤ ‖1 + (s : ℂ) * w‖ / ‖1 - (s : ℂ) * w‖ :=
        div_le_div₀ (by linarith) h1_norm_lo (by positivity) h2_norm_hi
      have h_log_lo : Real.log ((1 - s) / (1 + s)) = -M := by
        rw [← hs_log, ← Real.log_inv, inv_div]
      refine ⟨h_log_lo ▸ Real.log_le_log (by positivity) h_div_lo,
        hs_log ▸ Real.log_le_log (by positivity) h_div_hi⟩
    have h_re_eq : (ψ₀ w).re = 1 / 2 + c * (Real.log ‖1 + (s : ℂ) * w‖ - Real.log ‖1 - (s : ℂ) * w‖) := by
      dsimp [ψ₀]
      simp [Complex.log_re]
    have h_im_eq : (ψ₀ w).im = c * (Complex.arg (1 + (s : ℂ) * w) - Complex.arg (1 - (s : ℂ) * w)) := by
      dsimp [ψ₀]
      simp [Complex.log_im]
    have h_arg1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1_re)
    have h_arg2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2_re)
    have h_abs_re := (abs_le.mp h_log_re)
    refine ⟨?_, ?_, ?_⟩
    · rw [h_re_eq]
      have : -M ≤ Real.log ‖1 + (s : ℂ) * w‖ - Real.log ‖1 - (s : ℂ) * w‖ := h_abs_re.1
      nlinarith
    · rw [h_re_eq]
      have : Real.log ‖1 + (s : ℂ) * w‖ - Real.log ‖1 - (s : ℂ) * w‖ ≤ M := h_abs_re.2
      nlinarith
    · rw [h_im_eq, abs_mul, abs_of_pos hc_pos]
      have h_arg_sub : |Complex.arg (1 + (s : ℂ) * w) - Complex.arg (1 - (s : ℂ) * w)| < π := by
        calc |Complex.arg (1 + (s : ℂ) * w) - Complex.arg (1 - (s : ℂ) * w)|
            ≤ |Complex.arg (1 + (s : ℂ) * w)| + |Complex.arg (1 - (s : ℂ) * w)| := abs_sub _ _
          _ < π / 2 + π / 2 := add_lt_add h_arg1 h_arg2
          _ = π := add_halves π
      calc c * |Complex.arg (1 + (s : ℂ) * w) - Complex.arg (1 - (s : ℂ) * w)|
          < c * π := mul_lt_mul_of_pos_left h_arg_sub hc_pos
        _ < ε₁ := hcpi
        _ ≤ ε := hε₁_le_ε
  let A := M / (1 + ε₁ / 2)
  have hA_pos : 0 < A := by positivity
  have hA_lt_M : A < M := div_lt_self hM_pos (by linarith)
  let t₁ : ℝ := ((Real.exp A - 1) / (Real.exp A + 1)) / s
  have ht₁_pos : 0 < t₁ := by
    dsimp [t₁]
    have h_exp_gt : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA_pos
    exact div_pos (div_pos (sub_pos.mpr h_exp_gt) (by positivity)) hs_pos
  have ht₁_lt1 : t₁ < 1 := by
    dsimp [t₁]
    rw [div_lt_one hs_pos]
    dsimp [s]
    have h_lt_exp : Real.exp A < Real.exp M := Real.exp_lt_exp.mpr hA_lt_M
    have h1 : 0 < Real.exp A + 1 := by positivity
    have h2 : 0 < Real.exp M + 1 := by positivity
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  let t₀ : ℝ := -t₁
  have ht₀_abs : |t₀| < 1 := by dsimp [t₀]; rw [abs_neg, abs_of_pos ht₁_pos]; exact ht₁_lt1
  have hψ₀_t1 : ψ₀ (t₁ : ℂ) = 1 := by
    dsimp [ψ₀]
    have hst1 : s * t₁ = (Real.exp A - 1) / (Real.exp A + 1) := by
      dsimp [t₁]; field_simp [hs_pos.ne']
    have h1_pos : 0 < 1 + s * t₁ := by
      rw [hst1]
      have : 0 < Real.exp A - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hA_pos)
      positivity
    have h2_pos : 0 < 1 - s * t₁ := by
      rw [hst1]
      have : (Real.exp A - 1) / (Real.exp A + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have h_ratio : (1 + s * t₁) / (1 - s * t₁) = Real.exp A := by
      rw [hst1]
      have he : 0 < Real.exp A + 1 := by positivity
      field_simp [he.ne']
      ring
    rw [show 1 + (s : ℂ) * (t₁ : ℂ) = ((1 + s * t₁ : ℝ) : ℂ) by push_cast; ring]
    rw [show 1 - (s : ℂ) * (t₁ : ℂ) = ((1 - s * t₁ : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1_pos.le, ← Complex.ofReal_log h2_pos.le, ← Complex.ofReal_sub,
      ← Real.log_div h1_pos.ne' h2_pos.ne', h_ratio, Real.log_exp]
    have h_cA : c * A = 1 / 2 := by dsimp [c, A]; field_simp [hM_pos.ne', (by linarith : 1 + ε₁ / 2 ≠ 0)]
    rw [← Complex.ofReal_mul, h_cA]
    push_cast
    norm_num
  have hψ₀_t0 : ψ₀ (t₀ : ℂ) = 0 := by
    dsimp [ψ₀, t₀]
    have hst1 : s * t₁ = (Real.exp A - 1) / (Real.exp A + 1) := by
      dsimp [t₁]; field_simp [hs_pos.ne']
    have h_lt1 : (Real.exp A - 1) / (Real.exp A + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h1_pos : 0 < 1 + s * (-t₁) := by rw [mul_neg, hst1]; linarith
    have h2_pos : 0 < 1 - s * (-t₁) := by
      rw [mul_neg, sub_neg_eq_add, hst1]
      have h_ge : 0 ≤ (Real.exp A - 1) / (Real.exp A + 1) := by
        have : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA_pos
        have : 0 < Real.exp A - 1 := sub_pos.mpr this
        positivity
      linarith
    have h_ratio : (1 - s * t₁) / (1 + s * t₁) = Real.exp (-A) := by
      rw [Real.exp_neg, hst1]
      have he : 0 < Real.exp A + 1 := by positivity
      field_simp [he.ne']
      ring
    rw [show 1 + (s : ℂ) * ((-t₁ : ℝ) : ℂ) = ((1 - s * t₁ : ℝ) : ℂ) by push_cast; ring]
    rw [show 1 - (s : ℂ) * ((-t₁ : ℝ) : ℂ) = ((1 + s * t₁ : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log (by linarith : 0 ≤ 1 - s * t₁),
      ← Complex.ofReal_log (by linarith : 0 ≤ 1 + s * t₁), ← Complex.ofReal_sub,
      ← Real.log_div (by linarith : 1 - s * t₁ ≠ 0) (by linarith : 1 + s * t₁ ≠ 0),
      h_ratio, Real.log_exp]
    have h_cA : c * (-A) = -(1 / 2) := by
      dsimp [c, A]; field_simp [hM_pos.ne', (by linarith : 1 + ε₁ / 2 ≠ 0)]
    rw [← Complex.ofReal_mul, h_cA]
    push_cast
    norm_num
  -- Compose `ψ₀` with the Möbius automorphism `m ζ = (ζ + t₀) / (1 + t₀ * ζ)`.
  let m : ℂ → ℂ := fun ζ => (ζ + (t₀ : ℂ)) / (1 + (t₀ : ℂ) * ζ)
  have hm_den_ne : ∀ ζ ∈ closedBall (0 : ℂ) 1, 1 + (t₀ : ℂ) * ζ ≠ 0 := by
    intro ζ hζ
    rw [mem_closedBall, dist_zero_right] at hζ
    have h_lt : ‖(t₀ : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_real]
      calc |t₀| * ‖ζ‖ ≤ |t₀| * 1 := mul_le_mul_of_nonneg_left hζ (abs_nonneg _)
        _ = |t₀| := mul_one _
        _ < 1 := ht₀_abs
    intro h_eq
    have h_norm1 : ‖(t₀ : ℂ) * ζ‖ = 1 := by
      have : (t₀ : ℂ) * ζ = -1 := eq_neg_of_add_eq_zero_right h_eq
      rw [this, norm_neg, norm_one]
    linarith
  have hm_maps_cl : MapsTo m (closedBall 0 1) (closedBall 0 1) := by
    intro ζ hζ
    have h_den := hm_den_ne ζ hζ
    rw [mem_closedBall, dist_zero_right] at hζ ⊢
    rw [norm_div, div_le_one (norm_pos_iff.mpr h_den)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq]
    -- `normSq (ζ + t₀) ≤ normSq (1 + t₀ * ζ)` iff `(1 - t₀^2) * (1 - normSq ζ) ≥ 0`.
    have h_id : Complex.normSq (1 + (t₀ : ℂ) * ζ) - Complex.normSq (ζ + (t₀ : ℂ)) =
        (1 - t₀ ^ 2) * (1 - Complex.normSq ζ) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring
    have ht₀_sq : 0 ≤ 1 - t₀ ^ 2 := by nlinarith [abs_lt.mp ht₀_abs]
    have hζ_sq : 0 ≤ 1 - Complex.normSq ζ := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
    linarith [mul_nonneg ht₀_sq hζ_sq]
  have hm_maps_ball : MapsTo m (ball 0 1) (ball 0 1) := by
    intro ζ hζ
    have h_den := hm_den_ne ζ (ball_subset_closedBall hζ)
    rw [mem_ball, dist_zero_right] at hζ ⊢
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h_den)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq]
    have h_id : Complex.normSq (1 + (t₀ : ℂ) * ζ) - Complex.normSq (ζ + (t₀ : ℂ)) =
        (1 - t₀ ^ 2) * (1 - Complex.normSq ζ) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring
    have ht₀_sq : 0 < 1 - t₀ ^ 2 := by nlinarith [abs_lt.mp ht₀_abs]
    have hζ_sq : 0 < 1 - Complex.normSq ζ := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
    linarith [mul_pos ht₀_sq hζ_sq]
  have hm_diff : DifferentiableOn ℂ m (closedBall 0 1) := fun ζ hζ =>
    ((differentiableAt_id.add (differentiableAt_const _)).div
      ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id))
      (hm_den_ne ζ hζ)).differentiableWithinAt
  let w₁_real : ℝ := (t₁ - t₀) / (1 - t₀ * t₁)
  have hw₁_den : 1 - t₀ * t₁ ≠ 0 := by nlinarith [ht₁_pos, ht₁_lt1, show t₀ = -t₁ by rfl]
  have hw₁_mem : (w₁_real : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h_den_pos : 0 < 1 - t₀ * t₁ := by dsimp [t₀]; nlinarith [ht₁_pos, ht₁_lt1]
    rw [lt_div_iff₀ h_den_pos, div_lt_iff₀ h_den_pos]
    dsimp [t₀]
    constructor <;> nlinarith [ht₁_pos, ht₁_lt1]
  have hm_w₁ : m (w₁_real : ℂ) = (t₁ : ℂ) := by
    dsimp [m, w₁_real]
    have h_den_c : (1 : ℂ) + (t₀ : ℂ) * ((t₁ - t₀ : ℝ) / (1 - t₀ * t₁) : ℝ) ≠ 0 := by
      exact_mod_cast (by
        have : 1 + t₀ * ((t₁ - t₀) / (1 - t₀ * t₁)) = (1 - t₀ ^ 2) / (1 - t₀ * t₁) := by
          field_simp [hw₁_den]; ring
        rw [this]
        have : 0 < 1 - t₀ ^ 2 := by nlinarith [abs_lt.mp ht₀_abs]
        have : 0 < 1 - t₀ * t₁ := by dsimp [t₀]; nlinarith [ht₁_pos, ht₁_lt1]
        positivity)
    rw [div_eq_iff h_den_c]
    have hw₁_den_c : (1 : ℂ) - (t₁ : ℂ) * (t₀ : ℂ) ≠ 0 := by
      exact_mod_cast (by rw [mul_comm]; exact hw₁_den)
    push_cast
    field_simp [hw₁_den_c]
    ring
  refine ⟨ψ₀ ∘ m, (w₁_real : ℂ), hw₁_mem, hψ₀_diff.comp hm_diff hm_maps_cl, ?_, ?_, ?_⟩
  · simp [m, hψ₀_t0]
  · simp [hm_w₁, hψ₀_t1]
  · intro w hw
    exact hψ₀_bounds (m w) (ball_subset_closedBall (hm_maps_ball hw))

/-- The standard open L-shaped neighborhood `((-δ, 1) × (-δ, δ)) ∪ ((-δ, δ) × (-δ, 1))` in `ℝ²`. -/
def lShape2 (δ : ℝ) : Set (ℝ × ℝ) :=
  (Ioo (-δ) 1 ×ˢ Ioo (-δ) δ) ∪ (Ioo (-δ) δ ×ˢ Ioo (-δ) 1)

lemma isOpen_lShape2 (δ : ℝ) : IsOpen (lShape2 δ) :=
  (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)

lemma isConnected_lShape2_inter_openUnitTriangle {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (lShape2 δ ∩ openUnitTriangle) := by
  let t := min (δ / 2) (1 / 4)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht_lt_half : t ≤ 1 / 4 := min_le_right _ _
  have ht_mem : (t, t) ∈ lShape2 δ ∩ openUnitTriangle :=
    ⟨Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ht_lt_δ⟩⟩,
     ⟨ht_pos, ht_pos, by linarith⟩⟩
  refine ⟨⟨(t, t), ht_mem⟩, ?_⟩
  have h_seg_sub : ∀ p : ↥(lShape2 δ ∩ openUnitTriangle),
      (fun s : ℝ => ((1 - s) * t + s * p.1.1, (1 - s) * t + s * p.1.2)) '' Icc (0 : ℝ) 1 ⊆
        lShape2 δ ∩ openUnitTriangle := by
    rintro ⟨⟨x, y⟩, hx_L, hx_T⟩ _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have h_tri : ((1 - s) * t + s * x, (1 - s) * t + s * y) ∈ openUnitTriangle := by
      have := convex_openUnitTriangle ht_mem.2 hx_T (sub_nonneg.mpr hs1) hs0 (by ring)
      simpa [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] using this
    refine ⟨?_, h_tri⟩
    rcases hx_L with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    · rcases eq_or_lt_of_le hs0 with hs0' | hs0'
      · simp [← hs0']; exact Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ht_lt_δ⟩⟩
      · have hx1' : -δ < (1 - s) * t + s * x := by
          have h_pos : 0 < (1 - s) * (t + δ) + s * (x + δ) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) (by linarith)) (mul_pos hs0' (by linarith))
          linarith
        have hy1' : -δ < (1 - s) * t + s * y := by
          have h_pos : 0 < (1 - s) * (t + δ) + s * (y + δ) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) (by linarith)) (mul_pos hs0' (by linarith))
          linarith
        refine Or.inl ⟨⟨hx1', by nlinarith⟩, ⟨hy1', by nlinarith⟩⟩
    · rcases eq_or_lt_of_le hs0 with hs0' | hs0'
      · simp [← hs0']; exact Or.inr ⟨⟨by linarith, ht_lt_δ⟩, ⟨by linarith, by linarith⟩⟩
      · have hx1' : -δ < (1 - s) * t + s * x := by
          have h_pos : 0 < (1 - s) * (t + δ) + s * (x + δ) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) (by linarith)) (mul_pos hs0' (by linarith))
          linarith
        have hy1' : -δ < (1 - s) * t + s * y := by
          have h_pos : 0 < (1 - s) * (t + δ) + s * (y + δ) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) (by linarith)) (mul_pos hs0' (by linarith))
          linarith
        refine Or.inr ⟨⟨hx1', by nlinarith⟩, ⟨hy1', by nlinarith⟩⟩
  have h_un : lShape2 δ ∩ openUnitTriangle =
      ⋃ p : ↥(lShape2 δ ∩ openUnitTriangle),
        (fun s : ℝ => ((1 - s) * t + s * p.1.1, (1 - s) * t + s * p.1.2)) '' Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ (Set.iUnion_subset h_seg_sub)
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rw [h_un]
  refine isPreconnected_iUnion ⟨(t, t), Set.mem_iInter.mpr (fun p => ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)⟩
    (fun p => ?_)
  exact (convex_Icc (0 : ℝ) 1).isPreconnected.image _ (by fun_prop)

/-- Helper: given a wedge disk `g` at `q`, construct the local holomorphic extension on
`ball q ε_p` via `HartogsExtension.hartogs_extension` and relate it to the Cauchy integral
along `g` on `sphere 0 ρ`. -/
private lemma lShape2_smul_mem {δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ lShape2 δ) : t • p ∈ lShape2 δ := by
  simp only [lShape2, mem_union, mem_prod, mem_Ioo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · left; refine ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  · rcases hp with ⟨⟨hx1, hx2⟩, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
    · left; refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · right; refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Tube domain over `U ⊆ (ℝ × ℝ) × (Fin m → ℝ)` in `(ℂ × ℂ) × (Fin m → ℂ)`. -/
def tubeDomainProd {m : ℕ} (U : Set ((ℝ × ℝ) × (Fin m → ℝ))) :
    Set ((ℂ × ℂ) × (Fin m → ℂ)) :=
  {p | ((p.1.1.im, p.1.2.im), fun k => (p.2 k).im) ∈ U}

lemma mem_tubeDomainProd_iff {m : ℕ} {U : Set ((ℝ × ℝ) × (Fin m → ℝ))}
    {p : (ℂ × ℂ) × (Fin m → ℂ)} :
    p ∈ tubeDomainProd U ↔ ((p.1.1.im, p.1.2.im), fun k => (p.2 k).im) ∈ U := Iff.rfl

lemma isOpen_tubeDomainProd {m : ℕ} {U : Set ((ℝ × ℝ) × (Fin m → ℝ))} (hU : IsOpen U) :
    IsOpen (tubeDomainProd U) := by
  refine hU.preimage ?_
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (continuous_pi fun k => ?_)
  · exact Complex.continuous_im.comp (continuous_fst.comp continuous_fst)
  · exact Complex.continuous_im.comp (continuous_snd.comp continuous_fst)
  · exact Complex.continuous_im.comp ((continuous_apply k).comp continuous_snd)

/-- Local Hartogs wedge extension lemma with extra `Fin m → ℂ` parameter. -/
private lemma hartogs_wedge_local_prod {m : ℕ} {U : Set ((ℝ × ℝ) × (Fin m → ℝ))} {δ δ_E : ℝ}
    (hδ : 0 < δ) (hδ_E : 0 < δ_E)
    (hL_sub : lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E ⊆ U)
    {f : (ℂ × ℂ) × (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomainProd U))
    (q : ℂ × ℂ) (qE : Fin m → ℂ) (hqE : (fun k => (qE k).im) ∈ ball (0 : Fin m → ℝ) δ_E)
    (g : ℂ → ℂ × ℂ) (hg_diff : DifferentiableOn ℂ g (closedBall 0 1))
    (hg0 : g 0 = (0, 0))
    (hg_bd : ∀ θ : ℝ, (q.1.im + (g (Complex.exp (I * (θ : ℂ)))).1.im,
      q.2.im + (g (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ) :
    ∃ (ε_p ε_E r' ε_s₀ : ℝ), 0 < ε_p ∧ 0 < ε_E ∧ 0 < r' ∧ r' < 1 ∧ 0 < ε_s₀ ∧
      (∀ (q' : ℂ × ℂ), q' ∈ ball q ε_p →
        ∀ θ : ℝ, (q'.1.im + (g (Complex.exp (I * (θ : ℂ)))).1.im,
          q'.2.im + (g (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ) ∧
      (∀ (qE' : Fin m → ℂ), qE' ∈ ball qE ε_E →
        (fun k => (qE' k).im) ∈ ball (0 : Fin m → ℝ) δ_E) ∧
      (∀ (ψ : ℂ → ℂ) (w₁ : ℂ), w₁ ∈ ball (0 : ℂ) 1 →
        DifferentiableOn ℂ ψ (closedBall 0 1) → ψ 0 = 0 → ψ w₁ = 1 →
        (∀ w ∈ ball (0 : ℂ) 1, -ε_s₀ < (ψ w).re ∧ (ψ w).re < 1 + ε_s₀ ∧ |(ψ w).im| < ε_s₀) →
        ∃ G : ℂ × (ℂ × ((ℂ × ℂ) × (Fin m → ℂ))) → ℂ,
          DifferentiableOn ℂ G (ball 0 1 ×ˢ ball (0 : ℂ × ((ℂ × ℂ) × (Fin m → ℂ))) 1) ∧
          (∀ u : (ℂ × ℂ) × (Fin m → ℂ), ‖u‖ < 1 → ∀ ρ ∈ Ioo r' 1,
            G (0, (w₁, u)) = (2 * π * I)⁻¹ • ∮ ζ₁ in C(0, ρ), (ζ₁ - 0)⁻¹ •
              f ((q.1 + ε_p * u.1.1 + (g ζ₁).1, q.2 + ε_p * u.1.2 + (g ζ₁).2),
                 qE + (ε_E : ℂ) • u.2)) ∧
          (∀ u_rad : ℝ, 0 < u_rad →
            (∀ ζ₂ ∈ ball (0 : ℂ) u_rad,
              (((q.1.re : ℂ) + ψ ζ₂ * (I * (q.1.im : ℂ)),
                (q.2.re : ℂ) + ψ ζ₂ * (I * (q.2.im : ℂ))), qE) ∈ tubeDomainProd U) →
            ∀ ζ₂ ∈ ball (0 : ℂ) (min u_rad 1),
              G (0, (ζ₂, (0, 0))) =
                f (((q.1.re : ℂ) + ψ ζ₂ * (I * (q.1.im : ℂ)),
                    (q.2.re : ℂ) + ψ ζ₂ * (I * (q.2.im : ℂ))), qE))) := by
  have hg_cont : ContinuousOn g (closedBall 0 1) := hg_diff.continuousOn
  let h_im : ℂ → ℝ × ℝ := fun ζ => (q.1.im + (g ζ).1.im, q.2.im + (g ζ).2.im)
  have hh_cont : ContinuousOn h_im (closedBall 0 1) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuousOn_const.add (Complex.continuous_im.comp_continuousOn hg_cont.fst)
    · exact continuousOn_const.add (Complex.continuous_im.comp_continuousOn hg_cont.snd)
  have h_sph_sub : h_im '' sphere (0 : ℂ) 1 ⊆ lShape2 δ := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hζ
    have h_exp : ∃ θ : ℝ, ζ = Complex.exp (I * (θ : ℂ)) := by
      refine ⟨Complex.arg ζ, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul] at h
      rw [mul_comm, h]
    obtain ⟨θ, rfl⟩ := h_exp
    exact hg_bd θ
  let K : Set (ℝ × ℝ) := h_im '' sphere (0 : ℂ) 1
  have hK_cpt : IsCompact K :=
    (isCompact_sphere 0 1).image_of_continuousOn (hh_cont.mono sphere_subset_closedBall)
  let K' : Set (ℝ × ℝ) := (fun p : ℝ × (ℝ × ℝ) => p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ K)
  have hK'_cpt : IsCompact K' :=
    (isCompact_Icc.prod hK_cpt).image (continuous_fst.smul continuous_snd)
  have hK'_sub : K' ⊆ lShape2 δ := by
    rintro _ ⟨⟨t, p⟩, ⟨⟨ht0, ht1⟩, hp⟩, rfl⟩
    exact lShape2_smul_mem hδ ht0 ht1 (h_sph_sub hp)
  obtain ⟨γ₀, hγ₀_pos, hγ₀_sub⟩ :=
    hK'_cpt.exists_thickening_subset_open (isOpen_lShape2 δ) hK'_sub
  let γ := min (γ₀ / 4) (δ / 4)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  have hh_unif : UniformContinuousOn h_im (closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hh_cont
  rw [Metric.uniformContinuousOn_iff] at hh_unif
  obtain ⟨η₀, hη₀_pos, hη₀_unif⟩ := hh_unif (γ / 2) (by linarith)
  let r' := max (1 / 2 : ℝ) (1 - min η₀ (1 / 2) / 2)
  have hr'_pos : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr'_lt1 : r' < 1 :=
    max_lt (by norm_num) (by linarith [lt_min hη₀_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  have h_ann_bd : ∀ ζ₁ ∈ closedBall (0 : ℂ) 1, r' < ‖ζ₁‖ →
      h_im ζ₁ ∈ thickening (γ / 2) K := by
    intro ζ₁ hζ₁ hζ₁_gt
    have hζ₁_ne : ζ₁ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ₁_gt; linarith
    let ζ_sph : ℂ := ((‖ζ₁‖⁻¹ : ℝ) : ℂ) * ζ₁
    have hζ_sph_mem : ζ_sph ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ₁_ne)]
    have h_dist : dist ζ₁ ζ_sph < η₀ := by
      rw [dist_eq_norm]
      have h_eq : ζ₁ - ζ_sph = ((1 - ‖ζ₁‖⁻¹ : ℝ) : ℂ) * ζ₁ := by
        dsimp [ζ_sph]; push_cast; ring
      rw [h_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hζ₁_le1 : ‖ζ₁‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hζ₁
      have hζ₁_pos : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hζ₁_ne
      have h1 : 1 - ‖ζ₁‖⁻¹ ≤ 0 := by
        rw [sub_nonpos, one_le_inv₀ hζ₁_pos]; exact hζ₁_le1
      rw [abs_of_nonpos h1]
      have h_mul : -(1 - ‖ζ₁‖⁻¹) * ‖ζ₁‖ = 1 - ‖ζ₁‖ := by
        field_simp [hζ₁_pos.ne']; ring
      rw [h_mul]
      have hr'_ge : 1 - min η₀ (1 / 2) / 2 ≤ r' := le_max_right _ _
      linarith [min_le_left η₀ (1 / 2)]
    have hh_dist := hη₀_unif ζ₁ hζ₁ ζ_sph (sphere_subset_closedBall hζ_sph_mem) h_dist
    exact Metric.mem_thickening_iff.mpr ⟨h_im ζ_sph, mem_image_of_mem h_im hζ_sph_mem, hh_dist⟩
  obtain ⟨M_g_raw, hM_g_raw⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hg_cont.norm
  let M_g : ℝ := max 1 M_g_raw
  have hM_g_ge1 : 1 ≤ M_g := le_max_left _ _
  have hM_g_bd : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖g ζ‖ ≤ M_g := fun ζ hζ =>
    (hM_g_raw ⟨ζ, hζ, rfl⟩).trans (le_max_right _ _)
  let ε_p : ℝ := min (γ / 4) (min (δ / 4) (1 / 4))
  have hε_p_pos : 0 < ε_p := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  let D_s : ℝ := |q.1.im| + |q.2.im| + 2 * M_g + 1
  have hD_s_pos : 0 < D_s := by positivity
  let ε_s₀ : ℝ := (γ / 4) / D_s
  have hε_s₀_pos : 0 < ε_s₀ := div_pos (by linarith) hD_s_pos
  let ε_E : ℝ := (δ_E - ‖fun k => (qE k).im‖) / 2
  have hε_E_pos : 0 < ε_E := by
    have : ‖fun k => (qE k).im‖ < δ_E := by simpa [mem_ball, dist_zero_right] using hqE
    dsimp [ε_E]; linarith
  refine ⟨ε_p, ε_E, r', ε_s₀, hε_p_pos, hε_E_pos, hr'_pos, hr'_lt1, hε_s₀_pos, ?_, ?_, ?_⟩
  · intro q' hq' θ
    let ζ := Complex.exp (I * (θ : ℂ))
    have hζ_sph : ζ ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_I_mul_ofReal θ
    have h_mem_K' : h_im ζ ∈ K' := ⟨(1, h_im ζ), ⟨⟨zero_le_one, le_rfl⟩, ⟨ζ, hζ_sph, rfl⟩⟩, one_smul _ _⟩
    have hq'_dist : dist q' q < ε_p := hq'
    have h_dist_im : dist (q'.1.im + (g ζ).1.im, q'.2.im + (g ζ).2.im) (h_im ζ) < γ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |q'.1.im + (g ζ).1.im - (h_im ζ).1| ≤ dist q' q := by
        have : q'.1.im + (g ζ).1.im - (h_im ζ).1 = (q'.1 - q.1).im := by dsimp [h_im]; ring
        rw [this]
        exact (Complex.abs_im_le_norm _).trans ((norm_fst_le (q' - q)).trans (by rw [dist_eq_norm]))
      have hd2 : |q'.2.im + (g ζ).2.im - (h_im ζ).2| ≤ dist q' q := by
        have : q'.2.im + (g ζ).2.im - (h_im ζ).2 = (q'.2 - q.2).im := by dsimp [h_im]; ring
        rw [this]
        exact (Complex.abs_im_le_norm _).trans ((norm_snd_le (q' - q)).trans (by rw [dist_eq_norm]))
      have hε_lt : ε_p < γ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left (γ₀ / 4) (δ / 4)])
      exact max_lt (hd1.trans_lt (hq'_dist.trans hε_lt)) (hd2.trans_lt (hq'_dist.trans hε_lt))
    exact hγ₀_sub (Metric.mem_thickening_iff.mpr ⟨h_im ζ, h_mem_K', h_dist_im⟩)
  · intro qE' hqE'
    rw [mem_ball, dist_zero_right, Pi.norm_def]
    have h_sup : Finset.univ.sup (fun k : Fin m => ‖(qE' k).im‖₊) < ⟨δ_E, hδ_E.le⟩ := by
      rw [Finset.sup_lt_iff (show (0 : NNReal) < ⟨δ_E, hδ_E.le⟩ from hδ_E)]
      intro k _
      have hk_im : |(qE' k).im - (qE k).im| < ε_E := by
        have := (Complex.abs_im_le_norm (qE' k - qE k)).trans (norm_le_pi_norm (qE' - qE) k)
        exact this.trans_lt (by simpa [dist_eq_norm] using hqE')
      have hk0 : |(qE k).im| ≤ ‖fun k => (qE k).im‖ := norm_le_pi_norm (fun k => (qE k).im) k
      change ‖(qE' k).im‖ < δ_E
      rw [Real.norm_eq_abs]
      have h_bd : ‖fun k => (qE k).im‖ < δ_E := by simpa [mem_ball, dist_zero_right] using hqE
      dsimp [ε_E] at hk_im
      have h_tri : |(qE' k).im| ≤ |(qE' k).im - (qE k).im| + |(qE k).im| := by
        simpa using abs_add_le ((qE' k).im - (qE k).im) (qE k).im
      linarith [h_tri, abs_lt.mp hk_im]
    exact_mod_cast h_sup
  · intro ψ w₁ hw₁ hψ_diff hψ0 hψ1 hψ_strip
    have hψ_cont0 : ContinuousAt ψ 0 :=
      ((hψ_diff.mono ball_subset_closedBall).continuousOn).continuousAt (ball_mem_nhds 0 zero_lt_one)
    let η_ψ : ℝ := min δ 1 / (4 * (|q.1.im| + |q.2.im| + M_g + 1))
    have hη_ψ_pos : 0 < η_ψ := by positivity
    obtain ⟨r_ψ, hr_ψ_pos, hr_ψ⟩ := Metric.continuousAt_iff.mp hψ_cont0 η_ψ hη_ψ_pos
    let r : ℝ := min (1 / 2) r_ψ
    have hr_pos : 0 < r := lt_min (by norm_num) hr_ψ_pos
    have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let Φ : ℂ × (ℂ × ((ℂ × ℂ) × (Fin m → ℂ))) → (ℂ × ℂ) × (Fin m → ℂ) := fun p =>
      (((q.1.re : ℂ) + ψ p.2.1 * (I * (q.1.im : ℂ) + (g p.1).1) + (ε_p : ℂ) * p.2.2.1.1,
        (q.2.re : ℂ) + ψ p.2.1 * (I * (q.2.im : ℂ) + (g p.1).2) + (ε_p : ℂ) * p.2.2.1.2),
       qE + (ε_E : ℂ) • p.2.2.2)
    have hΦ_maps : MapsTo Φ (HartogsExtension.hartogsFigure 1 r r') (tubeDomainProd U) := by
      intro p hp
      simp only [HartogsExtension.hartogsFigure, mem_union, mem_prod, Set.mem_sdiff,
        mem_ball, dist_zero_right] at hp
      have h_im_E : (fun k => ((Φ p).2 k).im) ∈ ball (0 : Fin m → ℝ) δ_E := by
        rw [mem_ball, dist_zero_right, Pi.norm_def]
        have h_sup : Finset.univ.sup (fun k : Fin m => ‖((Φ p).2 k).im‖₊) < ⟨δ_E, hδ_E.le⟩ := by
          rw [Finset.sup_lt_iff (show (0 : NNReal) < ⟨δ_E, hδ_E.le⟩ from hδ_E)]
          intro k _
          have hp2_lt1 : ‖p.2‖ < 1 := by
            rcases hp with ⟨_, hp2⟩ | ⟨_, hp2⟩
            · exact hp2.trans_le hr_le1
            · exact hp2
          have hp22_lt1 : ‖p.2.2.2‖ < 1 :=
            ((norm_snd_le p.2.2).trans (norm_snd_le p.2)).trans_lt hp2_lt1
          have hk_bd : |(p.2.2.2 k).im| < 1 :=
            (Complex.abs_im_le_norm (p.2.2.2 k)).trans_lt ((norm_le_pi_norm p.2.2.2 k).trans_lt hp22_lt1)
          have hk0 : |(qE k).im| ≤ ‖fun k => (qE k).im‖ := norm_le_pi_norm (fun k => (qE k).im) k
          have h_eq : ((Φ p).2 k).im = (qE k).im + ε_E * (p.2.2.2 k).im := by
            simp [Φ, Complex.add_im, Complex.mul_im]
          change ‖((Φ p).2 k).im‖ < δ_E
          rw [Real.norm_eq_abs, h_eq]
          have h_prod : |ε_E * (p.2.2.2 k).im| < ε_E := by
            rw [abs_mul, abs_of_nonneg hε_E_pos.le]; exact mul_lt_of_lt_one_right hε_E_pos hk_bd
          have h_bd : ‖fun k => (qE k).im‖ < δ_E := by simpa [mem_ball, dist_zero_right] using hqE
          calc |(qE k).im + ε_E * (p.2.2.2 k).im| ≤ |(qE k).im| + |ε_E * (p.2.2.2 k).im| := abs_add_le _ _
            _ < ‖fun k => (qE k).im‖ + ε_E := by linarith
            _ < δ_E := by dsimp [ε_E]; linarith
        exact_mod_cast h_sup
      have h_im_mem : ((Φ p).1.1.im, (Φ p).1.2.im) ∈ lShape2 δ := by
        rcases hp with ⟨hp1, hp2⟩ | ⟨⟨hp1, hp1_gt⟩, hp2⟩
        · have hp1_cb : p.1 ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall, dist_zero_right]; exact hp1.le
          have hp21 : ‖p.2.1‖ < r := (norm_fst_le p.2).trans_lt hp2
          have hψ_bd : ‖ψ p.2.1‖ < η_ψ := by
            simpa [dist_zero_right, hψ0] using
              hr_ψ (by simpa [dist_zero_right] using hp21.trans_le (min_le_right _ _))
          have hu1 : ‖p.2.2.1.1‖ < 1 :=
            (((norm_fst_le p.2.2.1).trans (norm_fst_le p.2.2)).trans (norm_snd_le p.2)).trans_lt (hp2.trans_le hr_le1)
          have hu2 : ‖p.2.2.1.2‖ < 1 :=
            (((norm_snd_le p.2.2.1).trans (norm_fst_le p.2.2)).trans (norm_snd_le p.2)).trans_lt (hp2.trans_le hr_le1)
          have h_bd_im : ∀ (qi : ℝ) (gz u : ℂ), |qi| ≤ |q.1.im| + |q.2.im| → ‖gz‖ ≤ M_g → ‖u‖ < 1 →
              |((qi : ℂ) * 0 + (qi : ℝ) + ψ p.2.1 * (I * (qi : ℂ) + gz) + (ε_p : ℂ) * u).im| < min δ 1 := by
            intro qi gz u hqi hgz hu
            have h1 : ‖ψ p.2.1 * (I * (qi : ℂ) + gz)‖ ≤ η_ψ * (|qi| + M_g) := by
              rw [norm_mul]
              refine mul_le_mul hψ_bd.le ?_ (norm_nonneg _) hη_ψ_pos.le
              calc ‖I * (qi : ℂ) + gz‖ ≤ ‖I * (qi : ℂ)‖ + ‖gz‖ := norm_add_le _ _
                _ = |qi| + ‖gz‖ := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                _ ≤ |qi| + M_g := by linarith
            have h2 : η_ψ * (|qi| + M_g) ≤ min δ 1 / 4 := by
              dsimp [η_ψ]
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [lt_min hδ zero_lt_one, hqi]
            have h3 : |((ε_p : ℂ) * u).im| < min δ 1 / 4 := by
              have : ‖(ε_p : ℂ) * u‖ < min δ 1 / 4 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_p_pos.le]
                have hε_le : ε_p ≤ min δ 1 / 4 :=
                  (min_le_right _ _).trans (by rw [min_div_div_right (by norm_num)])
                exact (mul_lt_of_lt_one_right hε_p_pos hu).trans_le hε_le
              exact (Complex.abs_im_le_norm _).trans_lt this
            calc |((qi : ℂ) * 0 + (qi : ℝ) + ψ p.2.1 * (I * (qi : ℂ) + gz) + (ε_p : ℂ) * u).im|
                = |(ψ p.2.1 * (I * (qi : ℂ) + gz) + (ε_p : ℂ) * u).im| := by simp
              _ ≤ |(ψ p.2.1 * (I * (qi : ℂ) + gz)).im| + |((ε_p : ℂ) * u).im| := by
                  rw [Complex.add_im]; exact abs_add_le _ _
              _ ≤ ‖ψ p.2.1 * (I * (qi : ℂ) + gz)‖ + |((ε_p : ℂ) * u).im| := by
                  gcongr; exact Complex.abs_im_le_norm _
              _ < min δ 1 / 4 + min δ 1 / 4 := by linarith
              _ < min δ 1 := by linarith [lt_min hδ zero_lt_one]
          have h1_lt : |(Φ p).1.1.im| < min δ 1 := by
            have := h_bd_im q.1.im (g p.1).1 p.2.2.1.1 (le_add_of_nonneg_right (abs_nonneg _))
              ((norm_fst_le (g p.1)).trans (hM_g_bd p.1 hp1_cb)) hu1
            simpa [Φ] using this
          have h2_lt : |(Φ p).1.2.im| < min δ 1 := by
            have := h_bd_im q.2.im (g p.1).2 p.2.2.1.2 (le_add_of_nonneg_left (abs_nonneg _))
              ((norm_snd_le (g p.1)).trans (hM_g_bd p.1 hp1_cb)) hu2
            simpa [Φ] using this
          left
          exact ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left δ 1)) (abs_lt.mp h1_lt).1,
              (abs_lt.mp h1_lt).2.trans_le (min_le_right δ 1)⟩,
            ⟨lt_of_le_of_lt (neg_le_neg (min_le_left δ 1)) (abs_lt.mp h2_lt).1,
              (abs_lt.mp h2_lt).2.trans_le (min_le_left δ 1)⟩⟩
        · have hp1_cb : p.1 ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall, dist_zero_right]; exact hp1.le
          have hp1_gt' : r' < ‖p.1‖ := by
            rw [mem_closedBall, dist_zero_right, not_le] at hp1_gt; exact hp1_gt
          obtain ⟨p₀, hp₀_K, hp₀_dist⟩ := Metric.mem_thickening_iff.mp (h_ann_bd p.1 hp1_cb hp1_gt')
          have hp21 : p.2.1 ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball, dist_zero_right]; exact (norm_fst_le p.2).trans_lt hp2
          obtain ⟨ht_lo, ht_hi, hs_abs⟩ := hψ_strip p.2.1 hp21
          let t : ℝ := (ψ p.2.1).re
          let t₀ : ℝ := max 0 (min 1 t)
          have ht₀_lo : 0 ≤ t₀ := le_max_left _ _
          have ht₀_hi : t₀ ≤ 1 := max_le (by norm_num) (min_le_left _ _)
          have ht_diff : |t - t₀| < ε_s₀ := by
            dsimp [t₀]
            rcases le_total t 0 with ht0 | ht0
            · rw [min_eq_right (ht0.trans zero_le_one), max_eq_left ht0, sub_zero, abs_of_nonpos ht0]
              linarith
            · rcases le_total t 1 with ht1 | ht1
              · rw [min_eq_right ht1, max_eq_right ht0, sub_self, abs_zero]; exact hε_s₀_pos
              · rw [min_eq_left ht1, max_eq_right zero_le_one, abs_of_nonneg (by linarith)]
                linarith
          have hp₀_mem_K' : t₀ • p₀ ∈ K' := ⟨(t₀, p₀), ⟨⟨ht₀_lo, ht₀_hi⟩, hp₀_K⟩, rfl⟩
          have hu1 : ‖p.2.2.1.1‖ < 1 :=
            (((norm_fst_le p.2.2.1).trans (norm_fst_le p.2.2)).trans (norm_snd_le p.2)).trans_lt hp2
          have hu2 : ‖p.2.2.1.2‖ < 1 :=
            (((norm_snd_le p.2.2.1).trans (norm_fst_le p.2.2)).trans (norm_snd_le p.2)).trans_lt hp2
          have h_comp_dist : ∀ (qi : ℝ) (gz u : ℂ) (p₀c : ℝ),
              |qi| ≤ |q.1.im| + |q.2.im| → ‖gz‖ ≤ M_g → ‖u‖ < 1 → |qi + gz.im - p₀c| < γ / 2 →
              |((q.1.re : ℂ) * 0 + (ψ p.2.1 * (I * (qi : ℂ) + gz) + (ε_p : ℂ) * u)).im - t₀ * p₀c| < γ := by
            intro qi gz u p₀c hqi hgz hu h_im_d
            have him_eq : ((q.1.re : ℂ) * 0 + (ψ p.2.1 * (I * (qi : ℂ) + gz) + (ε_p : ℂ) * u)).im =
                t * (qi + gz.im) + (ψ p.2.1).im * gz.re + ε_p * u.im := by
              simp [t, Complex.add_im, Complex.mul_im]
            rw [him_eq]
            have h_split : t * (qi + gz.im) + (ψ p.2.1).im * gz.re + ε_p * u.im - t₀ * p₀c =
                (t - t₀) * (qi + gz.im) + t₀ * ((qi + gz.im) - p₀c) + (ψ p.2.1).im * gz.re + ε_p * u.im := by
              ring
            rw [h_split]
            have h1 : |(t - t₀) * (qi + gz.im)| ≤ |t - t₀| * (|qi| + M_g) := by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              linarith [abs_add_le qi gz.im, (Complex.abs_im_le_norm gz).trans hgz]
            have h2 : |t₀ * ((qi + gz.im) - p₀c)| < γ / 2 := by
              rw [abs_mul, abs_of_nonneg ht₀_lo]
              calc t₀ * |(qi + gz.im) - p₀c| ≤ 1 * |(qi + gz.im) - p₀c| :=
                    mul_le_mul_of_nonneg_right ht₀_hi (abs_nonneg _)
                _ = |(qi + gz.im) - p₀c| := one_mul _
                _ < γ / 2 := h_im_d
            have h3 : |(ψ p.2.1).im * gz.re| ≤ |(ψ p.2.1).im| * M_g := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hgz) (abs_nonneg _)
            have h4 : |ε_p * u.im| < γ / 4 := by
              rw [abs_mul, abs_of_nonneg hε_p_pos.le]
              have hu_im : |u.im| < 1 := (Complex.abs_im_le_norm _).trans_lt hu
              exact (mul_lt_of_lt_one_right hε_p_pos hu_im).trans_le (min_le_left _ _)
            have h13 : |t - t₀| * (|qi| + M_g) + |(ψ p.2.1).im| * M_g < γ / 4 := by
              have h_le : |t - t₀| * (|qi| + M_g) + |(ψ p.2.1).im| * M_g ≤
                  max |t - t₀| |(ψ p.2.1).im| * (|qi| + 2 * M_g) := by
                nlinarith [le_max_left |t - t₀| |(ψ p.2.1).im|, le_max_right |t - t₀| |(ψ p.2.1).im|,
                  abs_nonneg qi, hM_g_ge1]
              have h_max_lt : max |t - t₀| |(ψ p.2.1).im| < ε_s₀ := max_lt ht_diff hs_abs
              have h_qi_le : |qi| + 2 * M_g ≤ D_s := by
                dsimp [D_s]; linarith [hqi]
              have h_prod : max |t - t₀| |(ψ p.2.1).im| * (|qi| + 2 * M_g) < ε_s₀ * D_s := by
                calc max |t - t₀| |(ψ p.2.1).im| * (|qi| + 2 * M_g)
                    ≤ max |t - t₀| |(ψ p.2.1).im| * D_s :=
                      mul_le_mul_of_nonneg_left h_qi_le (le_max_iff.mpr (Or.inl (abs_nonneg _)))
                  _ < ε_s₀ * D_s := mul_lt_mul_of_pos_right h_max_lt hD_s_pos
              have h_eq : ε_s₀ * D_s = γ / 4 := div_mul_cancel₀ _ hD_s_pos.ne'
              linarith
            calc |(t - t₀) * (qi + gz.im) + t₀ * ((qi + gz.im) - p₀c) + (ψ p.2.1).im * gz.re + ε_p * u.im|
                ≤ |(t - t₀) * (qi + gz.im)| + |t₀ * ((qi + gz.im) - p₀c)| + |(ψ p.2.1).im * gz.re| + |ε_p * u.im| := by
                  linarith [abs_add_le ((t - t₀) * (qi + gz.im) + t₀ * ((qi + gz.im) - p₀c) + (ψ p.2.1).im * gz.re) (ε_p * u.im),
                    abs_add_le ((t - t₀) * (qi + gz.im) + t₀ * ((qi + gz.im) - p₀c)) ((ψ p.2.1).im * gz.re),
                    abs_add_le ((t - t₀) * (qi + gz.im)) (t₀ * ((qi + gz.im) - p₀c))]
              _ < γ / 4 + γ / 2 + γ / 4 := by linarith
              _ = γ := by ring
          have hd1 : |(Φ p).1.1.im - (t₀ • p₀).1| < γ := by
            have hd_im1 : |q.1.im + (g p.1).1.im - p₀.1| < γ / 2 := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp₀_dist
              exact (le_max_left _ _).trans_lt hp₀_dist
            have := h_comp_dist q.1.im (g p.1).1 p.2.2.1.1 p₀.1 (le_add_of_nonneg_right (abs_nonneg _))
              ((norm_fst_le (g p.1)).trans (hM_g_bd p.1 hp1_cb)) hu1 hd_im1
            simpa [Φ, Prod.smul_fst, smul_eq_mul] using this
          have hd2 : |(Φ p).1.2.im - (t₀ • p₀).2| < γ := by
            have hd_im2 : |q.2.im + (g p.1).2.im - p₀.2| < γ / 2 := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp₀_dist
              exact (le_max_right _ _).trans_lt hp₀_dist
            have := h_comp_dist q.2.im (g p.1).2 p.2.2.1.2 p₀.2 (le_add_of_nonneg_left (abs_nonneg _))
              ((norm_snd_le (g p.1)).trans (hM_g_bd p.1 hp1_cb)) hu2 hd_im2
            simpa [Φ, Prod.smul_snd, smul_eq_mul] using this
          have h_dist_K' : dist ((Φ p).1.1.im, (Φ p).1.2.im) (t₀ • p₀) < γ₀ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact (max_lt hd1 hd2).trans_le (by linarith [min_le_left (γ₀ / 4) (δ / 4)])
          exact hγ₀_sub (Metric.mem_thickening_iff.mpr ⟨t₀ • p₀, hp₀_mem_K', h_dist_K'⟩)
      exact hL_sub ⟨h_im_mem, h_im_E⟩
    have hΦ_diff : DifferentiableOn ℂ Φ (HartogsExtension.hartogsFigure 1 r r') := by
      let E_fig := ℂ × ((ℂ × ℂ) × (Fin m → ℂ))
      have h_sub_fig : HartogsExtension.hartogsFigure 1 r r' ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : E_fig) 1 := by
        intro p hp
        rcases hp with ⟨hp1, hp2⟩ | ⟨⟨hp1, _⟩, hp2⟩
        · exact ⟨hp1, ball_subset_ball hr_le1 hp2⟩
        · exact ⟨hp1, hp2⟩
      have h_diff_poly : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1 ×ˢ ball (0 : E_fig) 1) := by
        let D := ball (0 : ℂ) 1 ×ˢ ball (0 : E_fig) 1
        have hψ_comp : DifferentiableOn ℂ (fun p : ℂ × E_fig => ψ p.2.1) D :=
          (hψ_diff.mono ball_subset_closedBall).comp
            (differentiable_fst.comp differentiable_snd).differentiableOn
            (fun p hp => by
              rw [mem_ball, dist_zero_right]
              exact (norm_fst_le p.2).trans_lt (by simpa [mem_ball, dist_zero_right] using hp.2))
        have hg_comp : DifferentiableOn ℂ (fun p : ℂ × E_fig => g p.1) D :=
          (hg_diff.mono ball_subset_closedBall).comp differentiable_fst.differentiableOn
            (fun _ hp => hp.1)
        refine DifferentiableOn.prodMk (DifferentiableOn.prodMk ?_ ?_) ?_
        · exact ((differentiableOn_const _).add
            (hψ_comp.mul ((differentiableOn_const _).add hg_comp.fst))).add
            ((differentiableOn_const _).mul
              (differentiable_fst.comp (differentiable_fst.comp (differentiable_snd.comp differentiable_snd))).differentiableOn)
        · exact ((differentiableOn_const _).add
            (hψ_comp.mul ((differentiableOn_const _).add hg_comp.snd))).add
            ((differentiableOn_const _).mul
              (differentiable_snd.comp (differentiable_fst.comp (differentiable_snd.comp differentiable_snd))).differentiableOn)
        · exact ((differentiable_const qE).add
            ((differentiable_const (ε_E : ℂ)).smul
              (differentiable_snd.comp (differentiable_snd.comp differentiable_snd)))).differentiableOn
      exact h_diff_poly.mono h_sub_fig
    obtain ⟨G, ⟨_, hG_diff, hG_eq⟩, _⟩ :=
      HartogsExtension.hartogs_extension (E := ℂ × ((ℂ × ℂ) × (Fin m → ℂ)))
        hr_pos hr_le1 hr'_pos.le hr'_lt1 (hf.comp hΦ_diff hΦ_maps)
    refine ⟨G, hG_diff, ?_, ?_⟩
    · intro u hu ρ hρ
      have hwu_mem : (w₁, u) ∈ ball (0 : ℂ × ((ℂ × ℂ) × (Fin m → ℂ))) 1 := by
        rw [mem_ball, dist_zero_right, Prod.norm_def]
        exact max_lt (by simpa [mem_ball, dist_zero_right] using hw₁) hu
      have hG_slice : DifferentiableOn ℂ (fun ζ₁ => G (ζ₁, (w₁, u))) (closedBall 0 ρ) := by
        refine hG_diff.comp (differentiableOn_id.prodMk (differentiableOn_const (w₁, u))) ?_
        intro ζ₁ hζ₁
        exact ⟨closedBall_subset_ball hρ.2 hζ₁, hwu_mem⟩
      have h_cif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty (mem_ball_self (lt_trans hr'_pos hρ.1)) hG_slice.continuousOn
        (fun ζ₁ hζ₁ => hG_slice.differentiableAt (closedBall_mem_nhds_of_mem hζ₁.1))
      have h_eq_sph : EqOn (fun ζ₁ => (ζ₁ - 0)⁻¹ • G (ζ₁, (w₁, u)))
          (fun ζ₁ => (ζ₁ - 0)⁻¹ • f ((q.1 + ↑ε_p * u.1.1 + (g ζ₁).1, q.2 + ↑ε_p * u.1.2 + (g ζ₁).2), qE + (ε_E : ℂ) • u.2))
          (sphere (0 : ℂ) ρ) := by
        intro ζ₁ hζ₁
        rw [mem_sphere_zero_iff_norm] at hζ₁
        have h_fig : (ζ₁, (w₁, u)) ∈ HartogsExtension.hartogsFigure 1 r r' := by
          right
          refine ⟨⟨?_, ?_⟩, hwu_mem⟩
          · rw [mem_ball, dist_zero_right, hζ₁]; exact hρ.2
          · rw [mem_closedBall, dist_zero_right, hζ₁]; exact not_le_of_gt hρ.1
        have h_G_eq := hG_eq h_fig
        have h_Φ_eq : Φ (ζ₁, (w₁, u)) =
            ((q.1 + (ε_p : ℂ) * u.1.1 + (g ζ₁).1, q.2 + (ε_p : ℂ) * u.1.2 + (g ζ₁).2), qE + (ε_E : ℂ) • u.2) := by
          dsimp [Φ]
          rw [hψ1, one_mul, one_mul]
          refine Prod.ext (Prod.ext ?_ ?_) rfl
          · conv_rhs => rw [← Complex.re_add_im q.1]
            ring
          · conv_rhs => rw [← Complex.re_add_im q.2]
            ring
        dsimp only
        rw [h_G_eq, Function.comp_apply, h_Φ_eq]
      rw [← circleIntegral.integral_congr (by linarith [hr'_pos, hρ.1]) h_eq_sph, h_cif,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
    · intro u_rad hu_rad h_tube ζ₂ hζ₂
      let R_u := min u_rad 1
      have hR_u_pos : 0 < R_u := lt_min hu_rad zero_lt_one
      let F₁ : ℂ → ℂ := fun ζ₂ => G (0, (ζ₂, (0, 0)))
      let F₂ : ℂ → ℂ := fun ζ₂ =>
        f (((q.1.re : ℂ) + ψ ζ₂ * (I * (q.1.im : ℂ)), (q.2.re : ℂ) + ψ ζ₂ * (I * (q.2.im : ℂ))), qE)
      have hF₁_diff : DifferentiableOn ℂ F₁ (ball 0 R_u) := by
        refine hG_diff.comp ((differentiableOn_const 0).prodMk
          (differentiableOn_id.prodMk (differentiableOn_const (0, 0)))) ?_
        intro z hz
        refine ⟨mem_ball_self zero_lt_one, ?_⟩
        rw [mem_ball, dist_zero_right, Prod.norm_def]
        exact max_lt ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)) (by simp)
      have hF₂_diff : DifferentiableOn ℂ F₂ (ball 0 R_u) := by
        refine hf.comp ?_ ?_
        · refine DifferentiableOn.prodMk (DifferentiableOn.prodMk ?_ ?_) (differentiableOn_const _)
          · exact (differentiableOn_const _).add
              ((hψ_diff.mono (ball_subset_closedBall.trans' (ball_subset_ball (min_le_right _ _)))).mul
                (differentiableOn_const _))
          · exact (differentiableOn_const _).add
              ((hψ_diff.mono (ball_subset_closedBall.trans' (ball_subset_ball (min_le_right _ _)))).mul
                (differentiableOn_const _))
        · intro z hz
          exact h_tube z (ball_subset_ball (min_le_left _ _) hz)
      have h_eq_small : ∀ z ∈ ball (0 : ℂ) (min r R_u), F₁ z = F₂ z := by
        intro z hz
        have hz_fig : (0, (z, ((0 : ℂ × ℂ), (0 : Fin m → ℂ)))) ∈ HartogsExtension.hartogsFigure 1 r r' := by
          left
          refine ⟨mem_ball_self zero_lt_one, ?_⟩
          rw [mem_ball, dist_zero_right, Prod.norm_def]
          exact max_lt ((mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)) (by simpa using hr_pos)
        have h_Φ_eq : Φ (0, (z, (0, 0))) =
            (((q.1.re : ℂ) + ψ z * (I * (q.1.im : ℂ)), (q.2.re : ℂ) + ψ z * (I * (q.2.im : ℂ))), qE) := by
          dsimp [Φ]; rw [hg0]; simp
        exact (hG_eq hz_fig).trans (by simp [F₂, h_Φ_eq])
      have h_an1 := hF₁_diff.analyticOnNhd isOpen_ball
      have h_an2 := hF₂_diff.analyticOnNhd isOpen_ball
      have h_ev : F₁ =ᶠ[nhds 0] F₂ := by
        refine Filter.eventually_of_mem (ball_mem_nhds 0 (lt_min hr_pos hR_u_pos)) ?_
        exact h_eq_small
      exact h_an1.eqOn_of_preconnected_of_eventuallyEq h_an2 (convex_ball (0 : ℂ) R_u).isPreconnected
        (mem_ball_self hR_u_pos) h_ev hζ₂

/-- Two wedge disks `g₁, g₂` centered at `(q', qE)` produce the same
Cauchy integral along `ζ₁ ∈ sphere 0 ρ`. -/
private lemma hartogs_wedge_glue_prod {m : ℕ} {U : Set ((ℝ × ℝ) × (Fin m → ℝ))} {δ δ_E : ℝ}
    (hδ : 0 < δ) (hδ_E : 0 < δ_E)
    (hL_sub : lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E ⊆ U)
    {f : (ℂ × ℂ) × (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomainProd U))
    {q' : ℂ × ℂ} (_hq' : q' ∈ tubeDomain2 openUnitTriangle)
    {qE : Fin m → ℂ} (hqE : (fun k => (qE k).im) ∈ ball (0 : Fin m → ℝ) δ_E)
    {g₁ g₂ : ℂ → ℂ × ℂ}
    (hg₁_diff : DifferentiableOn ℂ g₁ (closedBall 0 1)) (hg₁0 : g₁ 0 = (0, 0))
    (hg₁_bd : ∀ θ : ℝ, (q'.1.im + (g₁ (Complex.exp (I * (θ : ℂ)))).1.im,
      q'.2.im + (g₁ (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ)
    (hg₂_diff : DifferentiableOn ℂ g₂ (closedBall 0 1)) (hg₂0 : g₂ 0 = (0, 0))
    (hg₂_bd : ∀ θ : ℝ, (q'.1.im + (g₂ (Complex.exp (I * (θ : ℂ)))).1.im,
      q'.2.im + (g₂ (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ) :
    ∃ r_g' < (1 : ℝ), 0 < r_g' ∧ ∀ ρ₁ ∈ Ioo r_g' 1, ∀ ρ₂ ∈ Ioo r_g' 1,
      (2 * π * I)⁻¹ • ∮ ζ₁ in C(0, ρ₁), (ζ₁ - 0)⁻¹ • f ((q'.1 + (g₁ ζ₁).1, q'.2 + (g₁ ζ₁).2), qE) =
      (2 * π * I)⁻¹ • ∮ ζ₁ in C(0, ρ₂), (ζ₁ - 0)⁻¹ • f ((q'.1 + (g₂ ζ₁).1, q'.2 + (g₂ ζ₁).2), qE) := by
  obtain ⟨ε₁, ε_E₁, r₁', ε_s₁, _, _, hr₁'_pos, hr₁'_lt1, hε_s₁_pos, _, _, hG₁_ex⟩ :=
    hartogs_wedge_local_prod hδ hδ_E hL_sub hf q' qE hqE g₁ hg₁_diff hg₁0 hg₁_bd
  obtain ⟨ε₂, ε_E₂, r₂', ε_s₂, _, _, hr₂'_pos, hr₂'_lt1, hε_s₂_pos, _, _, hG₂_ex⟩ :=
    hartogs_wedge_local_prod hδ hδ_E hL_sub hf q' qE hqE g₂ hg₂_diff hg₂0 hg₂_bd
  let ε_s := min ε_s₁ ε_s₂
  have hε_s_pos : 0 < ε_s := lt_min hε_s₁_pos hε_s₂_pos
  obtain ⟨ψ, w₁, hw₁, hψ_diff, hψ0, hψ1, hψ_strip⟩ := exists_stripMap hε_s_pos
  have hψ_strip₁ : ∀ w ∈ ball (0 : ℂ) 1, -ε_s₁ < (ψ w).re ∧ (ψ w).re < 1 + ε_s₁ ∧ |(ψ w).im| < ε_s₁ := by
    intro w hw; obtain ⟨h1, h2, h3⟩ := hψ_strip w hw
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h1,
      lt_of_lt_of_le h2 (add_le_add_right (min_le_left _ _) 1), h3.trans_le (min_le_left _ _)⟩
  have hψ_strip₂ : ∀ w ∈ ball (0 : ℂ) 1, -ε_s₂ < (ψ w).re ∧ (ψ w).re < 1 + ε_s₂ ∧ |(ψ w).im| < ε_s₂ := by
    intro w hw; obtain ⟨h1, h2, h3⟩ := hψ_strip w hw
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) h1,
      lt_of_lt_of_le h2 (add_le_add_right (min_le_right _ _) 1), h3.trans_le (min_le_right _ _)⟩
  obtain ⟨G₁, hG₁_diff, hG₁_cif, hG₁_line⟩ := hG₁_ex ψ w₁ hw₁ hψ_diff hψ0 hψ1 hψ_strip₁
  obtain ⟨G₂, hG₂_diff, hG₂_cif, hG₂_line⟩ := hG₂_ex ψ w₁ hw₁ hψ_diff hψ0 hψ1 hψ_strip₂
  let r_g' := max r₁' r₂'
  refine ⟨r_g', max_lt hr₁'_lt1 hr₂'_lt1, lt_of_lt_of_le hr₁'_pos (le_max_left _ _), ?_⟩
  intro ρ₁ hρ₁ ρ₂ hρ₂
  have hρ₁' : ρ₁ ∈ Ioo r₁' 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hρ₁.1, hρ₁.2⟩
  have hρ₂' : ρ₂ ∈ Ioo r₂' 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hρ₂.1, hρ₂.2⟩
  have hc1 := hG₁_cif ((0, 0), 0) (by simp) ρ₁ hρ₁'
  have hc2 := hG₂_cif ((0, 0), 0) (by simp) ρ₂ hρ₂'
  simp only [mul_zero, add_zero, smul_zero] at hc1 hc2
  rw [← hc1, ← hc2]
  have h0_tube : (((q'.1.re : ℂ) + ψ 0 * (I * (q'.1.im : ℂ)),
      (q'.2.re : ℂ) + ψ 0 * (I * (q'.2.im : ℂ))), qE) ∈
      tubeDomainProd (lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E) := by
    rw [hψ0, zero_mul, zero_mul, add_zero, add_zero]
    refine ⟨?_, hqE⟩
    simp only [Complex.ofReal_im, lShape2, mem_union, mem_prod, mem_Ioo]
    exact Or.inl ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, hδ⟩⟩
  have hψ_cont0 : ContinuousAt (fun ζ₂ : ℂ =>
      (((q'.1.re : ℂ) + ψ ζ₂ * (I * (q'.1.im : ℂ)),
        (q'.2.re : ℂ) + ψ ζ₂ * (I * (q'.2.im : ℂ))), qE)) 0 := by
    have hψ_c := ((hψ_diff.mono ball_subset_closedBall).continuousOn).continuousAt (ball_mem_nhds 0 zero_lt_one)
    exact ((continuousAt_const.add (hψ_c.mul continuousAt_const)).prodMk
      (continuousAt_const.add (hψ_c.mul continuousAt_const))).prodMk continuousAt_const
  have h_nhds : ∀ᶠ ζ₂ in nhds (0 : ℂ),
      (((q'.1.re : ℂ) + ψ ζ₂ * (I * (q'.1.im : ℂ)),
        (q'.2.re : ℂ) + ψ ζ₂ * (I * (q'.2.im : ℂ))), qE) ∈
        tubeDomainProd (lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E) :=
    hψ_cont0.preimage_mem_nhds
      ((isOpen_tubeDomainProd ((isOpen_lShape2 δ).prod isOpen_ball)).mem_nhds h0_tube)
  obtain ⟨u_rad, hu_rad_pos, hu_rad⟩ := Metric.eventually_nhds_iff_ball.mp h_nhds
  have h_tube : ∀ ζ₂ ∈ ball (0 : ℂ) u_rad,
      (((q'.1.re : ℂ) + ψ ζ₂ * (I * (q'.1.im : ℂ)),
        (q'.2.re : ℂ) + ψ ζ₂ * (I * (q'.2.im : ℂ))), qE) ∈ tubeDomainProd U := fun ζ₂ hζ₂ =>
    hL_sub (hu_rad ζ₂ hζ₂)
  have h_eq1 := hG₁_line u_rad hu_rad_pos h_tube
  have h_eq2 := hG₂_line u_rad hu_rad_pos h_tube
  have hG₁_line_diff : DifferentiableOn ℂ (fun ζ₂ => G₁ (0, (ζ₂, (0, 0)))) (ball (0 : ℂ) 1) := by
    refine hG₁_diff.comp ((differentiableOn_const 0).prodMk
      (differentiableOn_id.prodMk (differentiableOn_const (0, 0)))) ?_
    intro z hz
    refine ⟨mem_ball_self zero_lt_one, ?_⟩
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hz) (by simp)
  have hG₂_line_diff : DifferentiableOn ℂ (fun ζ₂ => G₂ (0, (ζ₂, (0, 0)))) (ball (0 : ℂ) 1) := by
    refine hG₂_diff.comp ((differentiableOn_const 0).prodMk
      (differentiableOn_id.prodMk (differentiableOn_const (0, 0)))) ?_
    intro z hz
    refine ⟨mem_ball_self zero_lt_one, ?_⟩
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hz) (by simp)
  have h_ev : (fun ζ₂ => G₁ (0, (ζ₂, (0, 0)))) =ᶠ[nhds 0] (fun ζ₂ => G₂ (0, (ζ₂, (0, 0)))) := by
    refine Filter.eventually_of_mem (ball_mem_nhds 0 (lt_min hu_rad_pos zero_lt_one)) ?_
    intro ζ₂ hζ₂
    dsimp only
    rw [h_eq1 ζ₂ hζ₂, h_eq2 ζ₂ hζ₂]
  exact (hG₁_line_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hG₂_line_diff.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) h_ev hw₁

private lemma exists_localExtData_prod {m : ℕ} {U : Set ((ℝ × ℝ) × (Fin m → ℝ))} {δ δ_E : ℝ}
    (hδ : 0 < δ) (hδ_E : 0 < δ_E)
    (hL_sub : lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E ⊆ U)
    {f : (ℂ × ℂ) × (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomainProd U))
    {q : ℂ × ℂ} (hq : q ∈ tubeDomain2 openUnitTriangle)
    {qE : Fin m → ℂ} (hqE : (fun k => (qE k).im) ∈ ball (0 : Fin m → ℝ) δ_E) :
    ∃ (ε_loc ε_E r' : ℝ) (g : ℂ → ℂ × ℂ) (F_loc : (ℂ × ℂ) × (Fin m → ℂ) → ℂ),
      0 < ε_loc ∧ 0 < ε_E ∧ 0 < r' ∧ r' < 1 ∧
      ball q ε_loc ⊆ tubeDomain2 openUnitTriangle ∧
      (∀ qE' ∈ ball qE ε_E, (fun k => (qE' k).im) ∈ ball (0 : Fin m → ℝ) δ_E) ∧
      DifferentiableOn ℂ g (closedBall 0 1) ∧ g 0 = (0, 0) ∧
      (∀ q' ∈ ball q ε_loc, ∀ θ : ℝ,
        (q'.1.im + (g (Complex.exp (I * (θ : ℂ)))).1.im,
         q'.2.im + (g (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ) ∧
      DifferentiableOn ℂ F_loc (ball q ε_loc ×ˢ ball qE ε_E) ∧
      (∀ q' ∈ ball q ε_loc, ∀ qE' ∈ ball qE ε_E, ∀ ρ ∈ Ioo r' 1,
        F_loc (q', qE') = (2 * π * I)⁻¹ • ∮ ζ₁ in C(0, ρ), (ζ₁ - 0)⁻¹ •
          f ((q'.1 + (g ζ₁).1, q'.2 + (g ζ₁).2), qE')) := by
  obtain ⟨g, hg_diff, hg0, hg_bd⟩ := exists_wedgeDisk hq.1 hq.2.1 hq.2.2 hδ
  obtain ⟨ε_p, ε_E, r', ε_s₀, hε_p_pos, hε_E_pos, hr'_pos, hr'_lt1, hε_s₀_pos, h_q'_bd, h_qE'_bd, hG_ex⟩ :=
    hartogs_wedge_local_prod hδ hδ_E hL_sub hf q qE hqE g hg_diff hg0 hg_bd
  obtain ⟨ψ, w₁, hw₁, hψ_diff, hψ0, hψ1, hψ_strip⟩ := exists_stripMap hε_s₀_pos
  obtain ⟨G, hG_diff, hG_cif, _⟩ := hG_ex ψ w₁ hw₁ hψ_diff hψ0 hψ1 hψ_strip
  obtain ⟨ε_tri, hε_tri_pos, hε_tri⟩ :=
    Metric.isOpen_iff.mp (isOpen_tubeDomain2 isOpen_openUnitTriangle) q hq
  let ε_loc := min ε_p ε_tri
  have hε_loc_pos : 0 < ε_loc := lt_min hε_p_pos hε_tri_pos
  let F_loc : (ℂ × ℂ) × (Fin m → ℂ) → ℂ := fun p =>
    G (0, (w₁, (((ε_p⁻¹ : ℂ) * (p.1.1 - q.1), (ε_p⁻¹ : ℂ) * (p.1.2 - q.2)),
                (ε_E⁻¹ : ℂ) • (p.2 - qE))))
  refine ⟨ε_loc, ε_E, r', g, F_loc, hε_loc_pos, hε_E_pos, hr'_pos, hr'_lt1,
    (ball_subset_ball (min_le_right _ _)).trans hε_tri, h_qE'_bd, hg_diff, hg0,
    fun q' hq' => h_q'_bd q' (ball_subset_ball (min_le_left _ _) hq'), ?_, ?_⟩
  · have h_maps : MapsTo (fun p : (ℂ × ℂ) × (Fin m → ℂ) =>
        ((0 : ℂ), (w₁, ((((ε_p⁻¹ : ℂ) * (p.1.1 - q.1), (ε_p⁻¹ : ℂ) * (p.1.2 - q.2)),
                         (ε_E⁻¹ : ℂ) • (p.2 - qE))))))
        (ball q ε_loc ×ˢ ball qE ε_E) (ball 0 1 ×ˢ ball (0 : ℂ × ((ℂ × ℂ) × (Fin m → ℂ))) 1) := by
      rintro ⟨q', qE'⟩ ⟨hq', hqE'⟩
      refine ⟨mem_ball_self zero_lt_one, ?_⟩
      have hq'_p : dist q' q < ε_p := hq'.trans_le (min_le_left _ _)
      rw [mem_ball, dist_zero_right, Prod.norm_def]
      refine max_lt (by simpa [mem_ball, dist_zero_right] using hw₁) ?_
      rw [Prod.norm_def, Prod.norm_def]
      have h1 : ‖(ε_p⁻¹ : ℂ) * (q'.1 - q.1)‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_p_pos.le]
        calc ε_p⁻¹ * ‖q'.1 - q.1‖ ≤ ε_p⁻¹ * dist q' q := by
              gcongr; rw [dist_eq_norm]; exact norm_fst_le (q' - q)
          _ < ε_p⁻¹ * ε_p := mul_lt_mul_of_pos_left hq'_p (inv_pos.mpr hε_p_pos)
          _ = 1 := inv_mul_cancel₀ hε_p_pos.ne'
      have h2 : ‖(ε_p⁻¹ : ℂ) * (q'.2 - q.2)‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_p_pos.le]
        calc ε_p⁻¹ * ‖q'.2 - q.2‖ ≤ ε_p⁻¹ * dist q' q := by
              gcongr; rw [dist_eq_norm]; exact norm_snd_le (q' - q)
          _ < ε_p⁻¹ * ε_p := mul_lt_mul_of_pos_left hq'_p (inv_pos.mpr hε_p_pos)
          _ = 1 := inv_mul_cancel₀ hε_p_pos.ne'
      have h3 : ‖(ε_E⁻¹ : ℂ) • (qE' - qE)‖ < 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_E_pos.le]
        calc ε_E⁻¹ * ‖qE' - qE‖ < ε_E⁻¹ * ε_E :=
              mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hqE') (inv_pos.mpr hε_E_pos)
          _ = 1 := inv_mul_cancel₀ hε_E_pos.ne'
      exact max_lt (max_lt h1 h2) h3
    refine hG_diff.comp ?_ h_maps
    exact (differentiable_const 0).prodMk ((differentiable_const w₁).prodMk
      ((((differentiable_const _).mul ((differentiable_fst.comp differentiable_fst).sub (differentiable_const q.1))).prodMk
        ((differentiable_const _).mul ((differentiable_snd.comp differentiable_fst).sub (differentiable_const q.2)))).prodMk
       ((differentiable_const (ε_E⁻¹ : ℂ)).smul (differentiable_snd.sub (differentiable_const qE))))) |>.differentiableOn
  · intro q' hq' qE' hqE' ρ hρ
    let u : (ℂ × ℂ) × (Fin m → ℂ) :=
      (((ε_p⁻¹ : ℂ) * (q'.1 - q.1), (ε_p⁻¹ : ℂ) * (q'.2 - q.2)), (ε_E⁻¹ : ℂ) • (qE' - qE))
    have hq'_p : dist q' q < ε_p := hq'.trans_le (min_le_left _ _)
    have hu : ‖u‖ < 1 := by
      rw [Prod.norm_def, Prod.norm_def]
      have h1 : ‖(ε_p⁻¹ : ℂ) * (q'.1 - q.1)‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_p_pos.le]
        calc ε_p⁻¹ * ‖q'.1 - q.1‖ ≤ ε_p⁻¹ * dist q' q := by
              gcongr; rw [dist_eq_norm]; exact norm_fst_le (q' - q)
          _ < ε_p⁻¹ * ε_p := mul_lt_mul_of_pos_left hq'_p (inv_pos.mpr hε_p_pos)
          _ = 1 := inv_mul_cancel₀ hε_p_pos.ne'
      have h2 : ‖(ε_p⁻¹ : ℂ) * (q'.2 - q.2)‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_p_pos.le]
        calc ε_p⁻¹ * ‖q'.2 - q.2‖ ≤ ε_p⁻¹ * dist q' q := by
              gcongr; rw [dist_eq_norm]; exact norm_snd_le (q' - q)
          _ < ε_p⁻¹ * ε_p := mul_lt_mul_of_pos_left hq'_p (inv_pos.mpr hε_p_pos)
          _ = 1 := inv_mul_cancel₀ hε_p_pos.ne'
      have h3 : ‖(ε_E⁻¹ : ℂ) • (qE' - qE)‖ < 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_E_pos.le]
        calc ε_E⁻¹ * ‖qE' - qE‖ < ε_E⁻¹ * ε_E :=
              mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hqE') (inv_pos.mpr hε_E_pos)
          _ = 1 := inv_mul_cancel₀ hε_E_pos.ne'
      exact max_lt (max_lt h1 h2) h3
    have h_cif := hG_cif u hu ρ hρ
    have h_q1 : q.1 + (ε_p : ℂ) * u.1.1 = q'.1 := by
      dsimp [u]; field_simp [Complex.ofReal_ne_zero.mpr hε_p_pos.ne']; ring
    have h_q2 : q.2 + (ε_p : ℂ) * u.1.2 = q'.2 := by
      dsimp [u]; field_simp [Complex.ofReal_ne_zero.mpr hε_p_pos.ne']; ring
    have h_qE : qE + (ε_E : ℂ) • u.2 = qE' := by
      dsimp [u]
      change qE + (ε_E : ℂ) • ((ε_E : ℂ)⁻¹ • (qE' - qE)) = qE'
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε_E_pos.ne'), one_smul]
      abel
    simpa only [F_loc, u, h_q1, h_q2, h_qE] using h_cif

private structure LocalExtDataProd {m : ℕ} (U : Set ((ℝ × ℝ) × (Fin m → ℝ))) (δ δ_E : ℝ)
    (f : (ℂ × ℂ) × (Fin m → ℂ) → ℂ) (q : ℂ × ℂ) (qE : Fin m → ℂ) where
  ε_loc : ℝ
  ε_E : ℝ
  r' : ℝ
  g : ℂ → ℂ × ℂ
  F_loc : (ℂ × ℂ) × (Fin m → ℂ) → ℂ
  hε_pos : 0 < ε_loc
  hε_E_pos : 0 < ε_E
  hr'_pos : 0 < r'
  hr'_lt1 : r' < 1
  h_sub_tri : ball q ε_loc ⊆ tubeDomain2 openUnitTriangle
  hqE'_bd : ∀ qE' ∈ ball qE ε_E, (fun k => (qE' k).im) ∈ ball (0 : Fin m → ℝ) δ_E
  hg_diff : DifferentiableOn ℂ g (closedBall 0 1)
  hg0 : g 0 = (0, 0)
  hq'_bd : ∀ q' ∈ ball q ε_loc, ∀ θ : ℝ,
    (q'.1.im + (g (Complex.exp (I * (θ : ℂ)))).1.im,
     q'.2.im + (g (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ
  hF_diff : DifferentiableOn ℂ F_loc (ball q ε_loc ×ˢ ball qE ε_E)
  hF_cif : ∀ q' ∈ ball q ε_loc, ∀ qE' ∈ ball qE ε_E, ∀ ρ ∈ Ioo r' 1,
    F_loc (q', qE') = (2 * π * I)⁻¹ • ∮ ζ₁ in C(0, ρ), (ζ₁ - 0)⁻¹ •
      f ((q'.1 + (g ζ₁).1, q'.2 + (g ζ₁).2), qE')

/-- **Bochner's tube theorem for the 2D L-shape with extra `Fin m → ℂ` parameter**. -/
lemma bochner_tube_L_shape_prod {m : ℕ} {U : Set ((ℝ × ℝ) × (Fin m → ℝ))} {δ δ_E : ℝ}
    (hδ : 0 < δ) (hδ_E : 0 < δ_E)
    (hL_sub : lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E ⊆ U)
    {f : (ℂ × ℂ) × (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomainProd U)) :
    ∃ F : (ℂ × ℂ) × (Fin m → ℂ) → ℂ,
      DifferentiableOn ℂ F (tubeDomainProd ((lShape2 δ ∪ openUnitTriangle) ×ˢ ball (0 : Fin m → ℝ) δ_E)) ∧
      EqOn F f (tubeDomainProd (lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E)) := by
  classical
  let data : ∀ (q : ℂ × ℂ) (qE : Fin m → ℂ),
      q ∈ tubeDomain2 openUnitTriangle → (fun k => (qE k).im) ∈ ball (0 : Fin m → ℝ) δ_E →
      LocalExtDataProd U δ δ_E f q qE := fun q qE hq hqE =>
    let h := exists_localExtData_prod hδ hδ_E hL_sub hf hq hqE
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
     h.choose_spec.choose_spec.choose_spec.choose,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1,
     h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2⟩
  let F_tri : (ℂ × ℂ) × (Fin m → ℂ) → ℂ := fun p =>
    if hp : p.1 ∈ tubeDomain2 openUnitTriangle ∧ (fun k => (p.2 k).im) ∈ ball (0 : Fin m → ℝ) δ_E
    then (data p.1 p.2 hp.1 hp.2).F_loc p else 0
  have h_glue_loc : ∀ (q : ℂ × ℂ) (qE : Fin m → ℂ)
      (hq : q ∈ tubeDomain2 openUnitTriangle) (hqE : (fun k => (qE k).im) ∈ ball (0 : Fin m → ℝ) δ_E)
      (p : (ℂ × ℂ) × (Fin m → ℂ)) (hp : p ∈ ball q (data q qE hq hqE).ε_loc ×ˢ ball qE (data q qE hq hqE).ε_E),
      F_tri p = (data q qE hq hqE).F_loc p := by
    rintro q qE hq hqE ⟨q', qE'⟩ ⟨hq', hqE'⟩
    have hq'_tri : q' ∈ tubeDomain2 openUnitTriangle := (data q qE hq hqE).h_sub_tri hq'
    have hqE'_bd : (fun k => (qE' k).im) ∈ ball (0 : Fin m → ℝ) δ_E := (data q qE hq hqE).hqE'_bd qE' hqE'
    have hp_mem : q' ∈ tubeDomain2 openUnitTriangle ∧ (fun k => (qE' k).im) ∈ ball (0 : Fin m → ℝ) δ_E :=
      ⟨hq'_tri, hqE'_bd⟩
    dsimp [F_tri]; rw [dite_eq_left_of_eq_true (eq_true hp_mem)]
    let d₁ := data q' qE' hq'_tri hqE'_bd
    let d₂ := data q qE hq hqE
    obtain ⟨r_g', hr_g'_lt1, _, h_glue⟩ := hartogs_wedge_glue_prod hδ hδ_E hL_sub hf hq'_tri hqE'_bd
      d₁.hg_diff d₁.hg0 (d₁.hq'_bd q' (mem_ball_self d₁.hε_pos))
      d₂.hg_diff d₂.hg0 (d₂.hq'_bd q' hq')
    let ρ := (max (max d₁.r' d₂.r') r_g' + 1) / 2
    have hm : max (max d₁.r' d₂.r') r_g' < 1 :=
      max_lt (max_lt d₁.hr'_lt1 d₂.hr'_lt1) hr_g'_lt1
    have hρ1 : ρ ∈ Ioo d₁.r' 1 :=
      ⟨by dsimp [ρ]; linarith [le_max_left d₁.r' d₂.r', le_max_left (max d₁.r' d₂.r') r_g', hm],
       by dsimp [ρ]; linarith [hm]⟩
    have hρ2 : ρ ∈ Ioo d₂.r' 1 :=
      ⟨by dsimp [ρ]; linarith [le_max_right d₁.r' d₂.r', le_max_left (max d₁.r' d₂.r') r_g', hm],
       by dsimp [ρ]; linarith [hm]⟩
    have hρg : ρ ∈ Ioo r_g' 1 :=
      ⟨by dsimp [ρ]; linarith [le_max_right (max d₁.r' d₂.r') r_g', hm],
       by dsimp [ρ]; linarith [hm]⟩
    rw [d₁.hF_cif q' (mem_ball_self d₁.hε_pos) qE' (mem_ball_self d₁.hε_E_pos) ρ hρ1,
      d₂.hF_cif q' hq' qE' hqE' ρ hρ2, h_glue ρ hρg ρ hρg]
  have hF_tri_diff : DifferentiableOn ℂ F_tri (tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E)) := by
    rintro ⟨q, qE⟩ ⟨hq, hqE⟩
    let d := data q qE hq hqE
    have h_nhds : ball q d.ε_loc ×ˢ ball qE d.ε_E ∈ nhds (q, qE) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self d.hε_pos, mem_ball_self d.hε_E_pos⟩
    have h_eq : F_tri =ᶠ[nhds (q, qE)] d.F_loc :=
      Filter.eventually_of_mem h_nhds (h_glue_loc q qE hq hqE)
    exact (d.hF_diff.differentiableAt h_nhds).congr_of_eventuallyEq h_eq |>.differentiableWithinAt
  have hF_tri_eq : EqOn F_tri f (tubeDomainProd ((lShape2 δ ∩ openUnitTriangle) ×ˢ ball (0 : Fin m → ℝ) δ_E)) := by
    let W : Set ((ℝ × ℝ) × (Fin m → ℝ)) :=
      (openUnitTriangle ∩ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ×ˢ ball (0 : Fin m → ℝ) δ_E
    have hW_open : IsOpen W :=
      (isOpen_openUnitTriangle.inter (isOpen_Ioo.prod isOpen_Ioo)).prod isOpen_ball
    have hW_ne : W.Nonempty := by
      let t := min (δ / 2) (1 / 4)
      have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
      exact ⟨((t, t), 0), ⟨⟨⟨ht_pos, ht_pos, by linarith [min_le_right (δ / 2) (1 / 4)]⟩,
        ⟨⟨by linarith, (min_le_left _ _).trans_lt (by linarith)⟩,
         ⟨by linarith, (min_le_left _ _).trans_lt (by linarith)⟩⟩⟩, mem_ball_self hδ_E⟩⟩
    have h_eq_W : EqOn F_tri f (tubeDomainProd W) := by
      rintro ⟨q', qE'⟩ ⟨⟨hq'_tri, hq'_box⟩, hqE'⟩
      let d := data q' qE' hq'_tri hqE'
      have hp_mem : q' ∈ tubeDomain2 openUnitTriangle ∧ (fun k => (qE' k).im) ∈ ball (0 : Fin m → ℝ) δ_E :=
        ⟨hq'_tri, hqE'⟩
      dsimp [F_tri]; rw [dite_eq_left_of_eq_true (eq_true hp_mem)]
      let g₀ : ℂ → ℂ × ℂ := fun _ => (0, 0)
      have hg₀_bd : ∀ θ : ℝ, (q'.1.im + (g₀ (Complex.exp (I * (θ : ℂ)))).1.im,
          q'.2.im + (g₀ (Complex.exp (I * (θ : ℂ)))).2.im) ∈ lShape2 δ := fun θ => by
        simp only [g₀, Complex.zero_im, add_zero]
        exact Or.inl ⟨⟨hq'_box.1.1, by linarith [hq'_tri.2.1, hq'_tri.2.2]⟩, hq'_box.2⟩
      obtain ⟨r_g', hr_g'_lt1, hr_g'_pos, h_glue⟩ := hartogs_wedge_glue_prod hδ hδ_E hL_sub hf hq'_tri hqE'
        d.hg_diff d.hg0 (d.hq'_bd q' (mem_ball_self d.hε_pos))
        (differentiableOn_const _) rfl hg₀_bd
      let ρ := (max d.r' r_g' + 1) / 2
      have hm : max d.r' r_g' < 1 := max_lt d.hr'_lt1 hr_g'_lt1
      have hρd : ρ ∈ Ioo d.r' 1 :=
        ⟨by dsimp [ρ]; linarith [le_max_left d.r' r_g', hm], by dsimp [ρ]; linarith [hm]⟩
      have hρg : ρ ∈ Ioo r_g' 1 :=
        ⟨by dsimp [ρ]; linarith [le_max_right d.r' r_g', hm], by dsimp [ρ]; linarith [hm]⟩
      have hρ_pos : 0 < ρ := lt_trans hr_g'_pos hρg.1
      rw [d.hF_cif q' (mem_ball_self d.hε_pos) qE' (mem_ball_self d.hε_E_pos) ρ hρd, h_glue ρ hρg ρ hρg]
      simp only [add_zero]
      have h_cif0 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (c := (0 : ℂ)) (w := (0 : ℂ)) (f := fun _ : ℂ => f ((q'.1, q'.2), qE')) Set.countable_empty
        (mem_ball_self hρ_pos) continuousOn_const (fun _ _ => (differentiable_const _).differentiableAt)
      rw [h_cif0, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
    have h_W_sub : tubeDomainProd W ⊆ tubeDomainProd ((lShape2 δ ∩ openUnitTriangle) ×ˢ ball (0 : Fin m → ℝ) δ_E) := by
      rintro ⟨q', qE'⟩ ⟨⟨hq'_tri, hq'_box⟩, hqE'⟩
      exact ⟨⟨Or.inl ⟨⟨hq'_box.1.1, by linarith [hq'_tri.2.1, hq'_tri.2.2]⟩, hq'_box.2⟩, hq'_tri⟩, hqE'⟩
    let e : ((ℂ × ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (2 + m) → ℂ) :=
      { toFun := fun p k => if hk0 : k.1 = 0 then p.1.1 else if hk1 : k.1 = 1 then p.1.2 else p.2 ⟨k.1 - 2, by omega⟩
        invFun := fun z => ((z ⟨0, by omega⟩, z ⟨1, by omega⟩), fun k => z ⟨k.1 + 2, by omega⟩)
        map_add' := fun a b => by ext k; dsimp; split_ifs <;> simp
        map_smul' := fun c a => by ext k; dsimp; split_ifs <;> simp
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by apply Prod.ext (Prod.ext (by simp) (by simp)) (funext fun k => by simp)
        right_inv := fun z => by
          ext k
          by_cases hk0 : k.1 = 0
          · simp [hk0]; exact congrArg z (Fin.ext (by simp [hk0]))
          · by_cases hk1 : k.1 = 1
            · simp [hk1]; exact congrArg z (Fin.ext (by simp [hk1]))
            · simp [hk0, hk1]; exact congrArg z (Fin.ext (by simp; omega))
        continuous_toFun := by
          refine continuous_pi fun k => ?_
          split_ifs
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst
          · exact (continuous_apply _).comp continuous_snd
        continuous_invFun := by
          refine Continuous.prodMk (Continuous.prodMk (continuous_apply _) (continuous_apply _))
            (continuous_pi fun k => continuous_apply _) }
    let eR : ((ℝ × ℝ) × (Fin m → ℝ)) ≃ₜ (Fin (2 + m) → ℝ) :=
      { toFun := fun p k => if hk0 : k.1 = 0 then p.1.1 else if hk1 : k.1 = 1 then p.1.2 else p.2 ⟨k.1 - 2, by omega⟩
        invFun := fun y => ((y ⟨0, by omega⟩, y ⟨1, by omega⟩), fun k => y ⟨k.1 + 2, by omega⟩)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by apply Prod.ext (Prod.ext (by simp) (by simp)) (funext fun k => by simp)
        right_inv := fun y => by
          ext k
          by_cases hk0 : k.1 = 0
          · simp [hk0]; exact congrArg y (Fin.ext (by simp [hk0]))
          · by_cases hk1 : k.1 = 1
            · simp [hk1]; exact congrArg y (Fin.ext (by simp [hk1]))
            · simp [hk0, hk1]; exact congrArg y (Fin.ext (by simp; omega))
        continuous_toFun := by
          refine continuous_pi fun k => ?_
          split_ifs
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst
          · exact (continuous_apply _).comp continuous_snd
        continuous_invFun := by
          refine Continuous.prodMk (Continuous.prodMk (continuous_apply _) (continuous_apply _))
            (continuous_pi fun k => continuous_apply _) }
    let S_inter := (lShape2 δ ∩ openUnitTriangle) ×ˢ ball (0 : Fin m → ℝ) δ_E
    have h_td_eq : e ⁻¹' tubeDomain (eR '' S_inter) = tubeDomainProd S_inter := by
      ext ⟨⟨z₁, z₂⟩, zE⟩
      simp only [mem_preimage, mem_tubeDomain_iff, mem_image, mem_tubeDomainProd_iff]
      constructor
      · rintro ⟨⟨⟨y₁, y₂⟩, yE⟩, hy, hy_eq⟩
        have h0 := congr_fun hy_eq ⟨0, by omega⟩
        have h1 := congr_fun hy_eq ⟨1, by omega⟩
        have h2 : ∀ k : Fin m, yE k = (zE k).im := fun k => by
          have hk := congr_fun hy_eq ⟨k.1 + 2, by omega⟩
          dsimp [eR, e] at hk
          simpa using hk
        simp only [eR, e, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, Homeomorph.homeomorph_mk_coe,
          Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1
        simp only [↓reduceDIte, one_ne_zero] at h0 h1
        rw [← h0, ← h1]
        convert hy using 2
        ext k; exact (h2 k).symm
      · intro h
        refine ⟨((z₁.im, z₂.im), fun k => (zE k).im), h, ?_⟩
        ext k; dsimp [eR, e]
        by_cases hk0 : k.1 = 0
        · have hk0' : k = 0 := Fin.ext (by simp [hk0]); simp [hk0']
        · have hk0' : k ≠ 0 := fun h0 => hk0 (by simp [h0])
          by_cases hk1 : k.1 = 1 <;> simp [hk0', hk1]
    have h_td_eq' : e.symm ⁻¹' tubeDomainProd S_inter = tubeDomain (eR '' S_inter) := by
      ext z; rw [mem_preimage, ← h_td_eq, mem_preimage, e.apply_symm_apply]
    have hS_open : IsOpen S_inter := ((isOpen_lShape2 δ).inter isOpen_openUnitTriangle).prod isOpen_ball
    have hS_conn : IsConnected S_inter :=
      (isConnected_lShape2_inter_openUnitTriangle hδ).prod
        ((convex_ball (0 : Fin m → ℝ) δ_E).isConnected ⟨0, mem_ball_self hδ_E⟩)
    have h_sub_tri : tubeDomainProd S_inter ⊆ tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E) :=
      fun _ hz => ⟨hz.1.2, hz.2⟩
    have h_sub_U : tubeDomainProd S_inter ⊆ tubeDomainProd U :=
      fun _ hz => hL_sub ⟨hz.1.1, hz.2⟩
    have h_eq_fin := eqOn_tubeDomain_of_eqOn_nonempty_open
      (eR.isOpenMap _ hS_open)
      (hS_conn.image eR eR.continuous.continuousOn)
      ((hF_tri_diff.mono h_sub_tri).comp e.symm.differentiableOn
        (fun z hz => by rw [← mem_preimage, h_td_eq']; exact hz))
      ((hf.mono h_sub_U).comp e.symm.differentiableOn
        (fun z hz => by rw [← mem_preimage, h_td_eq']; exact hz))
      (U := e.symm ⁻¹' tubeDomainProd W)
      (by obtain ⟨⟨⟨x, y⟩, yE⟩, hxy⟩ := hW_ne
          exact ⟨e ((I * (x : ℂ), I * (y : ℂ)), fun k => I * (yE k : ℂ)), by
            rw [mem_preimage, e.symm_apply_apply]; simpa [tubeDomainProd] using hxy⟩)
      ((isOpen_tubeDomainProd hW_open).preimage e.symm.continuous)
      (fun z hz => by rw [← h_td_eq', mem_preimage]; exact h_W_sub hz)
      (fun z hz => h_eq_W hz)
    intro z hz
    have hz' : e z ∈ tubeDomain (eR '' S_inter) := by
      rw [← h_td_eq']; simpa [e.symm_apply_apply] using hz
    simpa [e.symm_apply_apply] using h_eq_fin hz'
  let F : (ℂ × ℂ) × (Fin m → ℂ) → ℂ := fun p =>
    if p ∈ tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E) then F_tri p else f p
  have hO_tri : IsOpen (tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E)) :=
    isOpen_tubeDomainProd (isOpen_openUnitTriangle.prod isOpen_ball)
  have hO_L : IsOpen (tubeDomainProd (lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E)) :=
    isOpen_tubeDomainProd ((isOpen_lShape2 δ).prod isOpen_ball)
  refine ⟨F, ?_, ?_⟩
  · rintro p ⟨(hpL | hpT), hpE⟩
    · by_cases hpT' : p ∈ tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E)
      · have h_eq : F =ᶠ[nhds p] F_tri :=
          Filter.eventually_of_mem (hO_tri.mem_nhds hpT') (fun w hw => by simp [F, hw])
        exact ((hF_tri_diff.differentiableAt (hO_tri.mem_nhds hpT')).congr_of_eventuallyEq h_eq).differentiableWithinAt
      · have h_eq : F =ᶠ[nhds p] f := by
          refine Filter.eventually_of_mem (hO_L.mem_nhds ⟨hpL, hpE⟩) ?_
          intro w hwL
          by_cases hwT : w ∈ tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E)
          · simp [F, hwT]; exact hF_tri_eq ⟨⟨hwL.1, hwT.1⟩, hwL.2⟩
          · simp [F, hwT]
        exact (((hf.mono (fun _ h => hL_sub h)).differentiableAt (hO_L.mem_nhds ⟨hpL, hpE⟩)).congr_of_eventuallyEq h_eq).differentiableWithinAt
    · have hpT' : p ∈ tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E) := ⟨hpT, hpE⟩
      have h_eq : F =ᶠ[nhds p] F_tri :=
        Filter.eventually_of_mem (hO_tri.mem_nhds hpT') (fun w hw => by simp [F, hw])
      exact ((hF_tri_diff.differentiableAt (hO_tri.mem_nhds hpT')).congr_of_eventuallyEq h_eq).differentiableWithinAt
  · intro p hpL
    by_cases hpT : p ∈ tubeDomainProd (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E)
    · simp [F, hpT]; exact hF_tri_eq ⟨⟨hpL.1, hpT.1⟩, hpL.2⟩
    · simp [F, hpT]

/-- **Bochner's tube theorem for the 2D L-shape**: any holomorphic function on `tubeDomain2 U`
where `lShape2 δ ⊆ U` extends holomorphically to `tubeDomain2 (lShape2 δ ∪ openUnitTriangle)`. -/
lemma bochner_tube_L_shape {U : Set (ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ) (hL_sub : lShape2 δ ⊆ U)
    {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f (tubeDomain2 U)) :
    ∃ F : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ F (tubeDomain2 (lShape2 δ ∪ openUnitTriangle)) ∧
      EqOn F f (tubeDomain2 (lShape2 δ)) := by
  let f₀ : (ℂ × ℂ) × (Fin 0 → ℂ) → ℂ := fun p => f p.1
  have hL₀ : lShape2 δ ×ˢ ball (0 : Fin 0 → ℝ) 1 ⊆ U ×ˢ Set.univ :=
    fun _ h => ⟨hL_sub h.1, Set.mem_univ _⟩
  have hf₀ : DifferentiableOn ℂ f₀ (tubeDomainProd (U ×ˢ Set.univ)) :=
    hf.comp differentiable_fst.differentiableOn (fun _ hp => hp.1)
  obtain ⟨F₀, hF₀_diff, hF₀_eq⟩ := bochner_tube_L_shape_prod hδ zero_lt_one hL₀ hf₀
  refine ⟨fun z => F₀ (z, 0), ?_, ?_⟩
  · refine hF₀_diff.comp (differentiable_id.prodMk (differentiable_const 0)).differentiableOn ?_
    intro z hz
    exact ⟨hz, by rw [mem_ball, dist_zero_right, Subsingleton.elim (fun k : Fin 0 => ((0 : Fin 0 → ℂ) k).im) (0 : Fin 0 → ℝ), norm_zero]; norm_num⟩
  · intro z hz
    exact hF₀_eq ⟨hz, by rw [mem_ball, dist_zero_right, Subsingleton.elim (fun k : Fin 0 => ((0 : Fin 0 → ℂ) k).im) (0 : Fin 0 → ℝ), norm_zero]; norm_num⟩

/-! ### 4. Extension Across Arbitrary Triangles and General Bochner Tube Theorem -/

private lemma mem_convexHull_triple_decomp {n : ℕ} {p₁ p₀ p₂ x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ ({p₁, p₀, p₂} : Set (Fin n → ℝ))) :
    ∃ t₀ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₂ ∧ t₀ + t₂ ≤ 1 ∧ x = p₁ + t₀ • (p₀ - p₁) + t₂ • (p₂ - p₁) := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _inst, w, z, hw_nonneg, hw_sum, hz_mem, rfl⟩ := hx
  let t₀ : ℝ := ∑ i with z i = p₀ ∧ z i ≠ p₁, w i
  let t₂ : ℝ := ∑ i with z i = p₂ ∧ z i ≠ p₁ ∧ z i ≠ p₀, w i
  refine ⟨t₀, t₂, Finset.sum_nonneg (fun i _ => hw_nonneg i),
    Finset.sum_nonneg (fun i _ => hw_nonneg i), ?_, ?_⟩
  · rw [← hw_sum]
    have h_disj : Disjoint (Finset.univ.filter fun i => z i = p₀ ∧ z i ≠ p₁)
        (Finset.univ.filter fun i => z i = p₂ ∧ z i ≠ p₁ ∧ z i ≠ p₀) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; exact h2.2.2 h1.1
    rw [← Finset.sum_union h_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw_nonneg i)
  · have h_split : ∀ i : ι, w i • z i =
        w i • p₁ + (if z i = p₀ ∧ z i ≠ p₁ then w i else 0) • (p₀ - p₁) +
        (if z i = p₂ ∧ z i ≠ p₁ ∧ z i ≠ p₀ then w i else 0) • (p₂ - p₁) := by
      intro i
      rcases hz_mem i with h1 | h0 | h2
      · rw [h1]; split_ifs <;> simp_all
      · rw [h0]; split_ifs <;> simp_all; module
      · rw [h2]
        by_cases h21 : p₂ = p₁
        · simp [h21]
        · by_cases h20 : p₂ = p₀
          · rw [h20] at h21 ⊢; simp [h21]; module
          · simp [h21, h20]; module
    simp_rw [h_split, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, t₀, t₂]

/-- If `p₀ - p₁` and `p₂ - p₁` are linearly dependent over `ℝ`, then the closed triangle
`convexHull ℝ {p₁, p₀, p₂}` is already contained in `segment ℝ p₁ p₀ ∪ segment ℝ p₁ p₂`. -/
private lemma convexHull_triple_subset_segments_of_not_linearIndependent
    {n : ℕ} {p₁ p₀ p₂ : Fin n → ℝ}
    (h_dep : ¬ LinearIndependent ℝ ![p₀ - p₁, p₂ - p₁]) :
    convexHull ℝ ({p₁, p₀, p₂} : Set (Fin n → ℝ)) ⊆ segment ℝ p₁ p₀ ∪ segment ℝ p₁ p₂ := by
  classical
  let v₁ := p₀ - p₁
  let v₂ := p₂ - p₁
  rw [Fintype.linearIndependent_iff] at h_dep
  push Not at h_dep
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := h_dep
  have h_lin : c 0 • v₁ + c 1 • v₂ = 0 := by
    simpa [Fin.sum_univ_two, v₁, v₂] using hc_sum
  have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    fin_cases i₀ <;> [exact Or.inl hi₀; exact Or.inr hi₀]
  intro x hx
  obtain ⟨t₀, t₂, ht₀_nonneg, ht₂_nonneg, ht_sum_le, rfl⟩ := mem_convexHull_triple_decomp hx
  change p₁ + t₀ • v₁ + t₂ • v₂ ∈ segment ℝ p₁ p₀ ∪ segment ℝ p₁ p₂
  have h_seg1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → p₁ + s • v₁ ∈ segment ℝ p₁ p₀ := fun s hs0 hs1 => by
    rw [segment_eq_image]
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    simp [v₁]; module
  have h_seg2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → p₁ + s • v₂ ∈ segment ℝ p₁ p₂ := fun s hs0 hs1 => by
    rw [segment_eq_image]
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    simp [v₂]; module
  by_cases ha : c 0 = 0
  · have hb : c 1 ≠ 0 := hc_ne.resolve_left (not_not.mpr ha)
    have hv₂ : v₂ = 0 := by
      rw [ha, zero_smul, zero_add] at h_lin
      exact (smul_eq_zero.mp h_lin).resolve_left hb
    left; convert h_seg1 t₀ ht₀_nonneg (by linarith) using 1
    simp [hv₂]
  · by_cases hb : c 1 = 0
    · have hv₁ : v₁ = 0 := by
        rw [hb, zero_smul, add_zero] at h_lin
        exact (smul_eq_zero.mp h_lin).resolve_left ha
      right; convert h_seg2 t₂ ht₂_nonneg (by linarith) using 1
      simp [hv₁]
    · have hv₁_eq : v₁ = (-(c 1 / c 0)) • v₂ := by
        have h1 : c 0 • v₁ = (-c 1) • v₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h_lin
        calc v₁ = (c 0)⁻¹ • (c 0 • v₁) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = (c 0)⁻¹ • ((-c 1) • v₂) := by rw [h1]
          _ = (-(c 1 / c 0)) • v₂ := by rw [smul_smul]; congr 1; ring
      have hv₂_eq : v₂ = (-(c 0 / c 1)) • v₁ := by
        have h1 : c 1 • v₂ = (-c 0) • v₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h_lin
        calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = (c 1)⁻¹ • ((-c 0) • v₁) := by rw [h1]
          _ = (-(c 0 / c 1)) • v₁ := by rw [smul_smul]; congr 1; ring
      let k := -(c 1 / c 0)
      rcases le_total k 0 with hk | hk
      · by_cases hs : 0 ≤ t₂ + k * t₀
        · right
          convert h_seg2 (t₂ + k * t₀) hs (by nlinarith) using 1
          rw [hv₁_eq, smul_smul]; module
        · left
          have hs' : 0 ≤ t₀ + t₂ / k := by
            have hk_neg : k < 0 := lt_of_le_of_ne hk (fun h0 => by
              dsimp [k] at h0; rw [neg_eq_zero, div_eq_zero_iff] at h0
              rcases h0 with h | h <;> contradiction)
            have : t₂ + k * t₀ < 0 := not_le.mp hs
            nlinarith [div_mul_cancel₀ t₂ hk_neg.ne]
          have hs1 : t₀ + t₂ / k ≤ 1 := by
            have hk_neg : k < 0 := lt_of_le_of_ne hk (fun h0 => by
              dsimp [k] at h0; rw [neg_eq_zero, div_eq_zero_iff] at h0
              rcases h0 with h | h <;> contradiction)
            have : t₂ / k ≤ 0 := div_nonpos_of_nonneg_of_nonpos ht₂_nonneg hk
            linarith
          convert h_seg1 (t₀ + t₂ / k) hs' hs1 using 1
          have hk_ne : k ≠ 0 := by
            dsimp [k]; exact neg_ne_zero.mpr (div_ne_zero hb ha)
          have hv₂_eq' : v₂ = k⁻¹ • v₁ := by
            rw [hv₁_eq, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
          rw [hv₂_eq', smul_smul, div_eq_mul_inv]; module
      · rcases le_total k 1 with hk1 | hk1
        · right
          convert h_seg2 (t₂ + k * t₀) (by nlinarith) (by nlinarith) using 1
          rw [hv₁_eq, smul_smul]; module
        · left
          have hk_pos : 0 < k := by linarith
          have hs1 : t₀ + t₂ / k ≤ 1 := by
            have : t₂ / k ≤ t₂ := div_le_self ht₂_nonneg hk1
            linarith
          have hs0 : 0 ≤ t₀ + t₂ / k := add_nonneg ht₀_nonneg (div_nonneg ht₂_nonneg hk_pos.le)
          convert h_seg1 (t₀ + t₂ / k) hs0 hs1 using 1
          have hv₂_eq' : v₂ = k⁻¹ • v₁ := by
            rw [hv₁_eq, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
          rw [hv₂_eq', smul_smul, div_eq_mul_inv]; module

/-- Extension across a single triangle `(p₁, p₀, p₂)` in `Fin n → ℝ` when `U` is open,
star-shaped with respect to `p₁`, and contains both segments `segment ℝ p₁ p₀` and `segment ℝ p₁ p₂`. -/
private lemma bochner_tube_triangle {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {p₁ p₀ p₂ : Fin n → ℝ}
    (hp₁ : p₁ ∈ U) (hU_star : ∀ x ∈ U, segment ℝ p₁ x ⊆ U)
    (h_seg0 : segment ℝ p₁ p₀ ⊆ U) (h_seg2 : segment ℝ p₁ p₂ ⊆ U)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomain U)) :
    ∃ (W_tri : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ),
      IsOpen W_tri ∧
      convexHull ℝ ({p₁, p₀, p₂} : Set (Fin n → ℝ)) ⊆ U ∪ W_tri ∧
      (∀ x ∈ W_tri, ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ U ∪ W_tri) ∧
      (∀ x ∈ W_tri, ∀ t ∈ Ioo (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ W_tri) ∧
      DifferentiableOn ℂ F (tubeDomain (U ∪ W_tri)) ∧
      EqOn F f (tubeDomain U) := by
  classical
  by_cases h_li : LinearIndependent ℝ ![p₀ - p₁, p₂ - p₁]
  · -- Linearly independent case: `2 ≤ n`
    have hn2 : 2 ≤ n := by
      have hcard := h_li.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using hcard
    let m : ℕ := n - 2
    have hm2 : 2 + m = n := by omega
    let v₁ : Fin n → ℝ := p₀ - p₁
    let v₂ : Fin n → ℝ := p₂ - p₁
    -- Widen `p₀, p₂` slightly by `(1 + η)` while keeping segments in `U`
    have hp₀_U : p₀ ∈ U := h_seg0 (right_mem_segment ℝ p₁ p₀)
    have hp₂_U : p₂ ∈ U := h_seg2 (right_mem_segment ℝ p₁ p₂)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀_U
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hU p₂ hp₂_U
    have hv₁_ne : v₁ ≠ 0 := h_li.ne_zero 0
    have hv₂_ne : v₂ ≠ 0 := h_li.ne_zero 1
    let η : ℝ := min (r₀ / (2 * ‖v₁‖)) (r₂ / (2 * ‖v₂‖))
    have hη_pos : 0 < η := lt_min
      (div_pos hr₀_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv₁_ne)))
      (div_pos hr₂_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv₂_ne)))
    let v₁' : Fin n → ℝ := (1 + η) • v₁
    let v₂' : Fin n → ℝ := (1 + η) • v₂
    have h_seg0' : ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • v₁' ∈ U := fun t ⟨ht0, ht1⟩ => by
      by_cases ht_le : t * (1 + η) ≤ 1
      · have h_mem : p₁ + (t * (1 + η)) • v₁ ∈ segment ℝ p₁ p₀ := by
          rw [segment_eq_image]
          refine ⟨t * (1 + η), ⟨mul_nonneg ht0 (by linarith), ht_le⟩, ?_⟩
          simp [v₁]; module
        convert h_seg0 h_mem using 1; dsimp [v₁']; rw [smul_smul]
      · have h_gt : 1 < t * (1 + η) := not_le.mp ht_le
        apply hr₀_sub
        rw [mem_ball, dist_eq_norm]
        have h_diff : p₁ + t • v₁' - p₀ = (t * (1 + η) - 1) • v₁ := by
          dsimp [v₁', v₁]; rw [smul_smul]; module
        rw [h_diff, norm_smul, Real.norm_of_nonneg (by linarith)]
        have h_le_η : t * (1 + η) - 1 ≤ η := by nlinarith
        calc (t * (1 + η) - 1) * ‖v₁‖ ≤ η * ‖v₁‖ := mul_le_mul_of_nonneg_right h_le_η (norm_nonneg _)
          _ ≤ (r₀ / (2 * ‖v₁‖)) * ‖v₁‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
          _ = r₀ / 2 := by field_simp [(norm_pos_iff.mpr hv₁_ne).ne']
          _ < r₀ := by linarith
    have h_seg2' : ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • v₂' ∈ U := fun t ⟨ht0, ht1⟩ => by
      by_cases ht_le : t * (1 + η) ≤ 1
      · have h_mem : p₁ + (t * (1 + η)) • v₂ ∈ segment ℝ p₁ p₂ := by
          rw [segment_eq_image]
          refine ⟨t * (1 + η), ⟨mul_nonneg ht0 (by linarith), ht_le⟩, ?_⟩
          simp [v₂]; module
        convert h_seg2 h_mem using 1; dsimp [v₂']; rw [smul_smul]
      · have h_gt : 1 < t * (1 + η) := not_le.mp ht_le
        apply hr₂_sub
        rw [mem_ball, dist_eq_norm]
        have h_diff : p₁ + t • v₂' - p₂ = (t * (1 + η) - 1) • v₂ := by
          dsimp [v₂', v₂]; rw [smul_smul]; module
        rw [h_diff, norm_smul, Real.norm_of_nonneg (by linarith)]
        have h_le_η : t * (1 + η) - 1 ≤ η := by nlinarith
        calc (t * (1 + η) - 1) * ‖v₂‖ ≤ η * ‖v₂‖ := mul_le_mul_of_nonneg_right h_le_η (norm_nonneg _)
          _ ≤ (r₂ / (2 * ‖v₂‖)) * ‖v₂‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = r₂ / 2 := by field_simp [(norm_pos_iff.mpr hv₂_ne).ne']
          _ < r₂ := by linarith
    -- Build `ℝ`-linear equivalence `e_R : ((ℝ × ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)`
    have h_li' : LinearIndependent ℝ ![v₁', v₂'] := by
      have h_eq : ![v₁', v₂'] = (1 + η) • ![v₁, v₂] := by
        ext i; fin_cases i <;> simp [v₁', v₂']
      rw [h_eq]
      exact h_li.units_smul (fun _ => Units.mk0 (1 + η) (by linarith))
    let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range ![v₁', v₂'])
    obtain ⟨K, h_compl⟩ := Submodule.exists_isCompl S
    have hS_fin : Module.finrank ℝ S = 2 := by
      simpa using finrank_span_eq_card h_li'
    have hK_fin : Module.finrank ℝ K = m := by
      have h_sum := Submodule.finrank_sup_add_finrank_inf_eq S K
      rw [h_compl.sup_eq_top, h_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        hS_fin, Module.finrank_fin_fun] at h_sum
      omega
    let e_S : (ℝ × ℝ) ≃ₗ[ℝ] S :=
      { toFun := fun p => ⟨p.1 • v₁' + p.2 • v₂',
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))⟩
        invFun := fun s =>
          let c := (Module.Basis.span h_li').repr s
          (c 0, c 1)
        map_add' := fun a b => by ext; simp [add_smul]; abel
        map_smul' := fun r a => by ext; simp [smul_smul, smul_add]
        left_inv := fun ⟨a, b⟩ => by
          apply Prod.ext
          · change ((Module.Basis.span h_li').repr ⟨a • v₁' + b • v₂', _⟩) 0 = a
            have := (Module.Basis.span h_li').repr_sum_self ![a, b]
            simpa [Fin.sum_univ_two, Module.Basis.span_apply] using congr_fun this 0
          · change ((Module.Basis.span h_li').repr ⟨a • v₁' + b • v₂', _⟩) 1 = b
            have := (Module.Basis.span h_li').repr_sum_self ![a, b]
            simpa [Fin.sum_univ_two, Module.Basis.span_apply] using congr_fun this 1
        right_inv := fun ⟨s, hs⟩ => by
          apply Subtype.ext
          have h_sum := (Module.Basis.span h_li').sum_repr ⟨s, hs⟩
          simpa [Fin.sum_univ_two, Module.Basis.span_apply] using congr_arg Subtype.val h_sum }
    let e_K : (Fin m → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq (Fin m → ℝ) K (by simp [hK_fin])
    let e_SK : ((ℝ × ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (S × K) :=
      { toFun := fun p => (e_S p.1, e_K p.2)
        invFun := fun p => (e_S.symm p.1, e_K.symm p.2)
        map_add' := fun a b => by ext <;> simp
        map_smul' := fun r a => by ext <;> simp
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    let e_R : ((ℝ × ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
      e_SK.trans (Submodule.prodEquivOfIsCompl S K h_compl)
    have he_R_zero : ∀ x y : ℝ, e_R ((x, y), 0) = x • v₁' + y • v₂' := fun x y => by
      simp [e_R, e_SK, e_S]
    let e_C : ((ℂ × ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin n → ℂ) :=
      { toFun := fun p i =>
          (e_R ((p.1.1.re, p.1.2.re), fun k => (p.2 k).re) i : ℂ) +
            I * (e_R ((p.1.1.im, p.1.2.im), fun k => (p.2 k).im) i : ℂ)
        invFun := fun z =>
          let r := e_R.symm (fun i => (z i).re)
          let im := e_R.symm (fun i => (z i).im)
          (((r.1.1 : ℂ) + I * (im.1.1 : ℂ), (r.1.2 : ℂ) + I * (im.1.2 : ℂ)),
           fun k => (r.2 k : ℂ) + I * (im.2 k : ℂ))
        map_add' := fun a b => by
          ext i; dsimp
          have hre_in : ((a.1.1.re + b.1.1.re, a.1.2.re + b.1.2.re), fun k => (a.2 k).re + (b.2 k).re) =
              ((a.1.1.re, a.1.2.re), fun k => (a.2 k).re) + ((b.1.1.re, b.1.2.re), fun k => (b.2 k).re) := rfl
          have him_in : ((a.1.1.im + b.1.1.im, a.1.2.im + b.1.2.im), fun k => (a.2 k).im + (b.2 k).im) =
              ((a.1.1.im, a.1.2.im), fun k => (a.2 k).im) + ((b.1.1.im, b.1.2.im), fun k => (b.2 k).im) := rfl
          rw [hre_in, him_in, e_R.map_add, Pi.add_apply, e_R.map_add, Pi.add_apply]
          push_cast; ring
        map_smul' := fun c a => by
          ext i
          have hre_eq : (((c * a.1.1).re, (c * a.1.2).re), fun k => (c * a.2 k).re) =
              c.re • ((a.1.1.re, a.1.2.re), fun k => (a.2 k).re) -
              c.im • ((a.1.1.im, a.1.2.im), fun k => (a.2 k).im) := by
            apply Prod.ext (Prod.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_re]))
              (funext fun k => by simp [Complex.mul_re])
          have him_eq : (((c * a.1.1).im, (c * a.1.2).im), fun k => (c * a.2 k).im) =
              c.re • ((a.1.1.im, a.1.2.im), fun k => (a.2 k).im) +
              c.im • ((a.1.1.re, a.1.2.re), fun k => (a.2 k).re) := by
            apply Prod.ext (Prod.ext (by simp [Complex.mul_im]) (by simp [Complex.mul_im]))
              (funext fun k => by simp [Complex.mul_im])
          dsimp
          rw [hre_eq, him_eq, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          conv_rhs => rw [← Complex.re_add_im c]
          ring_nf
          simp [Complex.I_sq]
          ring
        left_inv := fun ⟨⟨z₁, z₂⟩, zE⟩ => by
          apply Prod.ext (Prod.ext _ _) _
          · apply Complex.ext <;> simp
          · apply Complex.ext <;> simp
          · funext k; apply Complex.ext <;> simp
        right_inv := fun z => by
          ext i; apply Complex.ext <;> simp
        continuous_toFun := by
          refine continuous_pi fun i => ?_
          have h_cont : Continuous (e_R : ((ℝ × ℝ) × (Fin m → ℝ)) → (Fin n → ℝ)) :=
            e_R.toLinearMap.continuous_of_finiteDimensional
          refine Continuous.add ?_ (Continuous.mul continuous_const ?_)
          · exact Complex.continuous_ofReal.comp ((continuous_apply i).comp (h_cont.comp (by fun_prop)))
          · exact Complex.continuous_ofReal.comp ((continuous_apply i).comp (h_cont.comp (by fun_prop)))
        continuous_invFun := by
          have h_cont : Continuous (e_R.symm : (Fin n → ℝ) → ((ℝ × ℝ) × (Fin m → ℝ))) :=
            e_R.symm.toLinearMap.continuous_of_finiteDimensional
          refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (continuous_pi fun k => ?_)
          · exact (Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_fst.comp (h_cont.comp (by fun_prop))))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_fst.comp (h_cont.comp (by fun_prop))))))
          · exact (Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_fst.comp (h_cont.comp (by fun_prop))))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_fst.comp (h_cont.comp (by fun_prop))))))
          · exact (Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_snd.comp (h_cont.comp (by fun_prop))))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_snd.comp (h_cont.comp (by fun_prop)))))) }
    let A_R : ((ℝ × ℝ) × (Fin m → ℝ)) → (Fin n → ℝ) := fun p => p₁ + e_R p
    let A_C : ((ℂ × ℂ) × (Fin m → ℂ)) → (Fin n → ℂ) := fun p => (fun i => I * (p₁ i : ℂ)) + e_C p
    have hA_im : ∀ p, (fun i => (A_C p i).im) = A_R ((p.1.1.im, p.1.2.im), fun k => (p.2 k).im) := by
      intro p; ext i; simp [A_C, A_R, e_C]
    -- Find `δ, δ_E > 0` such that `lShape2 δ ×ˢ ball 0 δ_E ⊆ A_R ⁻¹' U`
    let L₀ : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) ∪ (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1)
    have hL₀_cpt : IsCompact L₀ :=
      ((isCompact_Icc.prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc))
    have hL₀_sub : L₀ ×ˢ ({0} : Set (Fin m → ℝ)) ⊆ A_R ⁻¹' U := by
      rintro ⟨⟨x, y⟩, w⟩ ⟨hxy, hw⟩
      rw [mem_singleton_iff] at hw; subst hw
      rw [mem_preimage]
      dsimp [A_R]
      rw [he_R_zero]
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [mem_singleton_iff] at hy; subst hy; simpa using h_seg0' x hx
      · rw [mem_singleton_iff] at hx; subst hx; simpa using h_seg2' y hy
    have hA_R_cont : Continuous A_R :=
      continuous_const.add e_R.toLinearMap.continuous_of_finiteDimensional
    have h_pre_open : IsOpen (A_R ⁻¹' U) := hU.preimage hA_R_cont
    obtain ⟨γ, hγ_pos, hγ_sub⟩ :=
      (hL₀_cpt.prod isCompact_singleton).exists_thickening_subset_open h_pre_open hL₀_sub
    let δ : ℝ := min (γ / 2) (1 / 2)
    let δ_E : ℝ := γ / 2
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_E_pos : 0 < δ_E := by dsimp [δ_E]; linarith
    have hL_sub : lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E ⊆ A_R ⁻¹' U := by
      rintro ⟨⟨x, y⟩, w⟩ ⟨hxy, hw⟩
      apply hγ_sub
      rw [Metric.mem_thickening_iff]
      rcases hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      · let x₀ := max 0 (min 1 x)
        refine ⟨((x₀, 0), 0), ⟨Or.inl ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
        refine max_lt (max_lt ?_ ?_) ?_
        · dsimp [x₀]
          rcases le_total x 0 with hx0 | hx0
          · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0, sub_zero, abs_of_nonpos hx0]
            linarith [min_le_left (γ / 2) (1 / 2)]
          · rw [min_eq_right hx2.le, max_eq_right hx0, sub_self, abs_zero]; exact hγ_pos
        · exact (abs_lt.mpr ⟨by linarith [min_le_left (γ / 2) (1 / 2)], by linarith [min_le_left (γ / 2) (1 / 2)]⟩)
        · exact (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < γ / 2).trans (by linarith)
      · let y₀ := max 0 (min 1 y)
        refine ⟨((0, y₀), 0), ⟨Or.inr ⟨rfl, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
        refine max_lt (max_lt ?_ ?_) ?_
        · exact (abs_lt.mpr ⟨by linarith [min_le_left (γ / 2) (1 / 2)], by linarith [min_le_left (γ / 2) (1 / 2)]⟩)
        · dsimp [y₀]
          rcases le_total y 0 with hy0 | hy0
          · rw [min_eq_right (hy0.trans zero_le_one), max_eq_left hy0, sub_zero, abs_of_nonpos hy0]
            linarith [min_le_left (γ / 2) (1 / 2)]
          · rw [min_eq_right hy2.le, max_eq_right hy0, sub_self, abs_zero]; exact hγ_pos
        · exact (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < γ / 2).trans (by linarith)
    -- Apply `bochner_tube_L_shape_prod` to `f ∘ A_C`
    have hA_C_diff : Differentiable ℂ A_C :=
      (differentiable_const _).add e_C.differentiable
    have hfA_diff : DifferentiableOn ℂ (f ∘ A_C) (tubeDomainProd (A_R ⁻¹' U)) :=
      hf.comp hA_C_diff.differentiableOn (fun p hp => by rw [mem_tubeDomain_iff, hA_im]; exact hp)
    obtain ⟨F_prod, hF_prod_diff, hF_prod_eq⟩ :=
      bochner_tube_L_shape_prod hδ_pos hδ_E_pos hL_sub hfA_diff
    -- Pull back via `A_C_inv`
    let A_R_inv : (Fin n → ℝ) → ((ℝ × ℝ) × (Fin m → ℝ)) := fun x => e_R.symm (x - p₁)
    let A_C_inv : (Fin n → ℂ) → ((ℂ × ℂ) × (Fin m → ℂ)) :=
      fun z => e_C.symm (z - fun i => I * (p₁ i : ℂ))
    have hA_C_inv_left : ∀ p, A_C_inv (A_C p) = p := fun p => by
      dsimp [A_C_inv, A_C]; simp [e_C.symm_apply_apply]
    have hA_C_inv_right : ∀ z, A_C (A_C_inv z) = z := fun z => by
      dsimp [A_C_inv, A_C]; rw [e_C.apply_symm_apply]; abel
    have hA_R_inv_left : ∀ p, A_R_inv (A_R p) = p := fun p => by
      dsimp [A_R_inv, A_R]; simp [e_R.symm_apply_apply]
    have hA_R_inv_right : ∀ x, A_R (A_R_inv x) = x := fun x => by
      dsimp [A_R_inv, A_R]; rw [e_R.apply_symm_apply]; abel
    have hA_inv_im : ∀ z, ((A_C_inv z).1.1.im, (A_C_inv z).1.2.im) = (A_R_inv (fun i => (z i).im)).1 ∧
        (fun k => (A_C_inv z).2 k |>.im) = (A_R_inv (fun i => (z i).im)).2 := by
      intro z
      have hz := hA_im (A_C_inv z)
      rw [hA_C_inv_right] at hz
      have := congr_arg A_R_inv hz
      rw [hA_R_inv_left] at this
      exact ⟨congr_arg Prod.fst this.symm, congr_arg Prod.snd this.symm⟩
    let W_tri : Set (Fin n → ℝ) := A_R '' (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E)
    have hW_tri_open : IsOpen W_tri := by
      have h_eq : W_tri = A_R_inv ⁻¹' (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E) := by
        ext x; simp only [W_tri, mem_image, mem_preimage]
        constructor
        · rintro ⟨p, hp, rfl⟩; rwa [hA_R_inv_left]
        · intro hx; exact ⟨A_R_inv x, hx, hA_R_inv_right x⟩
      rw [h_eq]
      exact (isOpen_openUnitTriangle.prod isOpen_ball).preimage
        (e_R.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    have h_conv_sub : convexHull ℝ ({p₁, p₀, p₂} : Set (Fin n → ℝ)) ⊆ U ∪ W_tri := by
      intro x hx
      obtain ⟨t₀, t₂, ht₀_nonneg, ht₂_nonneg, ht_sum_le, rfl⟩ := mem_convexHull_triple_decomp hx
      change p₁ + t₀ • v₁ + t₂ • v₂ ∈ U ∪ W_tri
      by_cases ht₀ : t₀ = 0
      · left; rw [ht₀, zero_smul, add_zero]
        have : p₁ + t₂ • v₂ ∈ segment ℝ p₁ p₂ := by
          rw [segment_eq_image]; refine ⟨t₂, ⟨ht₂_nonneg, by linarith⟩, ?_⟩
          simp [v₂]; module
        exact h_seg2 this
      · by_cases ht₂ : t₂ = 0
        · left; rw [ht₂, zero_smul, add_zero]
          have : p₁ + t₀ • v₁ ∈ segment ℝ p₁ p₀ := by
            rw [segment_eq_image]; refine ⟨t₀, ⟨ht₀_nonneg, by linarith⟩, ?_⟩
            simp [v₁]; module
          exact h_seg0 this
        · right
          have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀)
          have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_nonneg (Ne.symm ht₂)
          refine ⟨((t₀ / (1 + η), t₂ / (1 + η)), 0), ⟨⟨div_pos ht₀_pos (by linarith),
            div_pos ht₂_pos (by linarith), ?_⟩, mem_ball_self hδ_E_pos⟩, ?_⟩
          · rw [← add_div, div_lt_one (by linarith)]; linarith
          · dsimp [A_R]; rw [he_R_zero]
            have h1 : (t₀ / (1 + η)) • v₁' = t₀ • v₁ := by
              dsimp [v₁']; rw [smul_smul, div_mul_cancel₀ _ (by linarith)]
            have h2 : (t₂ / (1 + η)) • v₂' = t₂ • v₂ := by
              dsimp [v₂']; rw [smul_smul, div_mul_cancel₀ _ (by linarith)]
            rw [h1, h2]; abel
    have hW_star_open : ∀ x ∈ W_tri, ∀ t ∈ Ioo (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ W_tri := by
      rintro x ⟨⟨⟨x₁, x₂⟩, w⟩, ⟨⟨hx₁, hx₂, hx₁₂⟩, hw⟩, rfl⟩ t ⟨ht0, ht1⟩
      refine ⟨((t * x₁, t * x₂), t • w), ⟨⟨mul_pos ht0 hx₁, mul_pos ht0 hx₂, by nlinarith⟩, ?_⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le]
        have hw' : ‖w‖ < δ_E := by simpa [mem_ball, dist_zero_right] using hw
        calc t * ‖w‖ < 1 * δ_E := mul_lt_mul' ht1.le hw' (norm_nonneg _) zero_lt_one
          _ = δ_E := one_mul _
      · dsimp [A_R]; simp only [add_sub_cancel_left]
        have : e_R ((t * x₁, t * x₂), t • w) = t • e_R ((x₁, x₂), w) := by
          rw [← e_R.map_smul]; rfl
        rw [this]
    have hW_star : ∀ x ∈ W_tri, ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ U ∪ W_tri := by
      intro x hx t ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · left; simpa using hp₁
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · right; simpa using hx
        · right; exact hW_star_open x hx t ⟨ht0', ht1'⟩
    -- Prove `U ∩ W_tri` is connected so `F_prod ∘ A_C_inv = f` on `tubeDomain (U ∩ W_tri)`
    have h_inter_conn : IsPreconnected (U ∩ W_tri) := by
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU p₁ hp₁
      let B_loc := ball p₁ r₁ ∩ W_tri
      have hB_loc_conv : Convex ℝ B_loc := by
        refine (convex_ball p₁ r₁).inter ?_
        have h_conv_prod : Convex ℝ (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E) :=
          convex_openUnitTriangle.prod (convex_ball 0 δ_E)
        have h_eq : W_tri = (fun p => p₁ + e_R p) '' (openUnitTriangle ×ˢ ball (0 : Fin m → ℝ) δ_E) := rfl
        rw [h_eq]
        exact h_conv_prod.affine_image
          ((AffineMap.const ℝ _ p₁) + e_R.toLinearMap.toAffineMap)
      have hB_loc_ne : B_loc.Nonempty := by
        let t_sm := min (1 / 4 : ℝ) (r₁ / (2 * (‖v₁'‖ + ‖v₂'‖ + 1)))
        have ht_sm_pos : 0 < t_sm := lt_min (by norm_num) (by positivity)
        have h_pt_W : p₁ + t_sm • v₁' + t_sm • v₂' ∈ W_tri :=
          ⟨((t_sm, t_sm), 0), ⟨⟨ht_sm_pos, ht_sm_pos, by linarith [min_le_left (1 / 4 : ℝ) (r₁ / (2 * (‖v₁'‖ + ‖v₂'‖ + 1)))]⟩,
            mem_ball_self hδ_E_pos⟩, by dsimp [A_R]; rw [he_R_zero]; abel⟩
        have h_pt_B : p₁ + t_sm • v₁' + t_sm • v₂' ∈ ball p₁ r₁ := by
          rw [mem_ball, dist_eq_norm]
          have h_eq : p₁ + t_sm • v₁' + t_sm • v₂' - p₁ = t_sm • (v₁' + v₂') := by module
          rw [h_eq, norm_smul, Real.norm_of_nonneg ht_sm_pos.le]
          calc t_sm * ‖v₁' + v₂'‖ ≤ (r₁ / (2 * (‖v₁'‖ + ‖v₂'‖ + 1))) * (‖v₁'‖ + ‖v₂'‖) :=
                mul_le_mul (min_le_right _ _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
            _ < r₁ := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                nlinarith [hr₁_pos, norm_nonneg v₁', norm_nonneg v₂']
        exact ⟨_, h_pt_B, h_pt_W⟩
      have h_un : U ∩ W_tri = ⋃ x : ↥(U ∩ W_tri),
          (B_loc ∪ (fun t : ℝ => p₁ + t • (x.1 - p₁)) '' Ioc (0 : ℝ) 1) := by
        refine Subset.antisymm ?_ ?_
        · intro x hx
          exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Or.inr ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩⟩
        · refine Set.iUnion_subset ?_
          rintro ⟨x, hxU, hxW⟩
          refine Set.union_subset (fun y hy => ⟨hr₁_sub hy.1, hy.2⟩) ?_
          rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨hU_star x hxU ?_, ?_⟩
          · rw [segment_eq_image]; refine ⟨t, ⟨ht0.le, ht1⟩, ?_⟩
            simp; module
          · rcases eq_or_lt_of_le ht1 with rfl | ht1'
            · simpa using hxW
            · exact hW_star_open x hxW t ⟨ht0, ht1'⟩
      rw [h_un]
      obtain ⟨y₀, hy₀⟩ := hB_loc_ne
      refine isPreconnected_iUnion ⟨y₀, Set.mem_iInter.mpr (fun _ => Or.inl hy₀)⟩ ?_
      rintro ⟨x, hxU, hxW⟩
      have h_seg_pre : IsPreconnected ((fun t : ℝ => p₁ + t • (x - p₁)) '' Ioc (0 : ℝ) 1) :=
        isPreconnected_Ioc.image _ (by fun_prop)
      refine hB_loc_conv.isPreconnected.union' ?_ h_seg_pre
      let t_sm := min (1 / 2 : ℝ) (r₁ / (2 * (‖x - p₁‖ + 1)))
      have ht_sm_pos : 0 < t_sm := lt_min (by norm_num) (by positivity)
      have ht_sm_le : t_sm ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨p₁ + t_sm • (x - p₁), ⟨?_, ?_⟩, ⟨t_sm, ⟨ht_sm_pos, ht_sm_le⟩, rfl⟩⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_sm_pos.le]
        calc t_sm * ‖x - p₁‖ ≤ (r₁ / (2 * (‖x - p₁‖ + 1))) * ‖x - p₁‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < r₁ := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [hr₁_pos, norm_nonneg (x - p₁)]
      · exact hW_star_open x hxW t_sm ⟨ht_sm_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have h_inter_open : IsOpen (U ∩ W_tri) := hU.inter hW_tri_open
    have h_inter_ne : (U ∩ W_tri).Nonempty := by
      let t_sm := min (1 / 4 : ℝ) (δ / 4)
      have ht_sm_pos : 0 < t_sm := lt_min (by norm_num) (by linarith)
      have hp_in : ((t_sm, t_sm), (0 : Fin m → ℝ)) ∈ (lShape2 δ ∩ openUnitTriangle) ×ˢ ball 0 δ_E :=
        ⟨⟨Or.inl ⟨⟨by linarith, by linarith [min_le_right (1 / 4 : ℝ) (δ / 4), min_le_left (1 / 4 : ℝ) (δ / 4)]⟩,
            ⟨by linarith, by linarith [min_le_right (1 / 4 : ℝ) (δ / 4)]⟩⟩,
          ⟨ht_sm_pos, ht_sm_pos, by linarith [min_le_left (1 / 4 : ℝ) (δ / 4)]⟩⟩, mem_ball_self hδ_E_pos⟩
      exact ⟨A_R ((t_sm, t_sm), 0), hL_sub ⟨hp_in.1.1, hp_in.2⟩, ⟨_, ⟨hp_in.1.2, hp_in.2⟩, rfl⟩⟩
    let F_W : (Fin n → ℂ) → ℂ := fun z => F_prod (A_C_inv z)
    have hA_C_inv_diff : Differentiable ℂ A_C_inv :=
      e_C.symm.differentiable.comp (differentiable_id.sub (differentiable_const _))
    have hF_W_diff : DifferentiableOn ℂ F_W (tubeDomain W_tri) := by
      refine hF_prod_diff.comp hA_C_inv_diff.differentiableOn ?_
      rintro z ⟨p, hp, hp_eq⟩
      have h1 := (hA_inv_im z).1
      have h2 := (hA_inv_im z).2
      rw [← hp_eq, hA_R_inv_left] at h1 h2
      exact ⟨by rw [h1]; exact Or.inr hp.1, by rw [h2]; exact hp.2⟩
    have h_eq_inter : EqOn F_W f (tubeDomain (U ∩ W_tri)) := by
      let V₀ := A_R '' ((openUnitTriangle ∩ lShape2 δ) ×ˢ ball (0 : Fin m → ℝ) δ_E)
      have hV₀_open : IsOpen V₀ := by
        have h_eq : V₀ = A_R_inv ⁻¹' ((openUnitTriangle ∩ lShape2 δ) ×ˢ ball (0 : Fin m → ℝ) δ_E) := by
          ext x; simp only [V₀, mem_image, mem_preimage]
          constructor
          · rintro ⟨p, hp, rfl⟩; rwa [hA_R_inv_left]
          · intro hx; exact ⟨A_R_inv x, hx, hA_R_inv_right x⟩
        rw [h_eq]
        exact ((isOpen_openUnitTriangle.inter (isOpen_lShape2 δ)).prod isOpen_ball).preimage
          (e_R.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
      have hV₀_ne : V₀.Nonempty := by
        let t_sm := min (1 / 4 : ℝ) (δ / 4)
        have ht_sm_pos : 0 < t_sm := lt_min (by norm_num) (by linarith)
        exact ⟨A_R ((t_sm, t_sm), 0), ((t_sm, t_sm), 0),
          ⟨⟨⟨ht_sm_pos, ht_sm_pos, by linarith [min_le_left (1 / 4 : ℝ) (δ / 4)]⟩,
            Or.inl ⟨⟨by linarith, by linarith [min_le_left (1 / 4 : ℝ) (δ / 4)]⟩,
              ⟨by linarith, by linarith [min_le_right (1 / 4 : ℝ) (δ / 4)]⟩⟩⟩,
            mem_ball_self hδ_E_pos⟩, rfl⟩
      have hV₀_sub : V₀ ⊆ U ∩ W_tri := by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨hL_sub ⟨hp.1.2, hp.2⟩, ⟨p, ⟨hp.1.1, hp.2⟩, rfl⟩⟩
      have h_eq_V₀ : EqOn F_W f (tubeDomain V₀) := by
        rintro z ⟨p, hp, hp_eq⟩
        have h1 := (hA_inv_im z).1
        have h2 := (hA_inv_im z).2
        rw [← hp_eq, hA_R_inv_left] at h1 h2
        have h_prod_mem : A_C_inv z ∈ tubeDomainProd (lShape2 δ ×ˢ ball (0 : Fin m → ℝ) δ_E) :=
          ⟨by rw [h1]; exact hp.1.2, by rw [h2]; exact hp.2⟩
        have h_eq := hF_prod_eq h_prod_mem
        simpa [F_W, hA_C_inv_right] using h_eq
      exact eqOn_tubeDomain_of_eqOn_nonempty_open h_inter_open ⟨h_inter_ne, h_inter_conn⟩
        (hF_W_diff.mono (fun _ hz => hz.2)) (hf.mono (fun _ hz => hz.1))
        (by obtain ⟨y, hy⟩ := hV₀_ne; exact ⟨fun i => I * (y i : ℂ), by simpa [tubeDomain] using hy⟩)
        (isOpen_tubeDomain hV₀_open) (fun _ hz => hV₀_sub hz) h_eq_V₀
    let F : (Fin n → ℂ) → ℂ := fun z => if z ∈ tubeDomain W_tri then F_W z else f z
    have hO_W : IsOpen (tubeDomain W_tri) := isOpen_tubeDomain hW_tri_open
    have hO_U : IsOpen (tubeDomain U) := isOpen_tubeDomain hU
    refine ⟨W_tri, F, hW_tri_open, h_conv_sub, hW_star, hW_star_open, ?_, ?_⟩
    · rintro z (hzU | hzW)
      · by_cases hzW' : z ∈ tubeDomain W_tri
        · have h_eq : F =ᶠ[nhds z] F_W :=
            Filter.eventually_of_mem (hO_W.mem_nhds hzW') (fun w hw => by simp [F, hw])
          exact ((hF_W_diff.differentiableAt (hO_W.mem_nhds hzW')).congr_of_eventuallyEq h_eq).differentiableWithinAt
        · have h_eq : F =ᶠ[nhds z] f := by
            refine Filter.eventually_of_mem (hO_U.mem_nhds hzU) ?_
            intro w hwU
            by_cases hwW : w ∈ tubeDomain W_tri
            · simp [F, hwW]; exact h_eq_inter ⟨hwU, hwW⟩
            · simp [F, hwW]
          exact ((hf.differentiableAt (hO_U.mem_nhds hzU)).congr_of_eventuallyEq h_eq).differentiableWithinAt
      · have h_eq : F =ᶠ[nhds z] F_W :=
          Filter.eventually_of_mem (hO_W.mem_nhds hzW) (fun w hw => by simp [F, hw])
        exact ((hF_W_diff.differentiableAt (hO_W.mem_nhds hzW)).congr_of_eventuallyEq h_eq).differentiableWithinAt
    · intro z hzU
      by_cases hzW : z ∈ tubeDomain W_tri
      · simp [F, hzW]; exact h_eq_inter ⟨hzU, hzW⟩
      · simp [F, hzW]
  · -- Linearly dependent case
    refine ⟨∅, f, isOpen_empty, ?_, fun _ hx => False.elim hx, fun _ hx => False.elim hx, ?_, fun _ h => rfl⟩
    · exact (convexHull_triple_subset_segments_of_not_linearIndependent h_li).trans
        (Set.union_subset (h_seg0.trans Set.subset_union_left) (h_seg2.trans Set.subset_union_left))
    · simpa using hf

/-! ## Section 5: Gluing over convex unions and Bochner's tube theorem -/

private lemma tubeDomain_mono {n : ℕ} {A B : Set (Fin n → ℝ)} (h : A ⊆ B) :
    tubeDomain A ⊆ tubeDomain B :=
  fun _ hz => h hz

private lemma nonempty_tubeDomain_of_nonempty {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A.Nonempty) :
    (tubeDomain A).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨fun k => (y k : ℂ) * I, by simp [tubeDomain, hy]⟩

private lemma isConnected_of_starShaped {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} {p : E} (hp : p ∈ S)
    (hstar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, p + t • (x - p) ∈ S) :
    IsConnected S := by
  have hpc : IsPathConnected S := by
    refine ⟨p, hp, fun {x} hx => ?_⟩
    refine ⟨⟨⟨fun t : unitInterval => p + (t : ℝ) • (x - p), ?_⟩, ?_, ?_⟩, fun t => hstar x hx t t.2⟩
    · fun_prop
    · simp
    · simp
  exact IsPathConnected.isConnected hpc

private lemma isOpen_convexHull_of_isOpen {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsOpen A) :
    IsOpen (convexHull ℝ A) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rw [mem_convexHull_iff_exists_fintype] at hy
  rcases hy with ⟨ι, _, w, z, hw0, hw1, hzA, rfl⟩
  have hex : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra h
    push Not at h
    have hsum0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw0 i)
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    z i₀ + (w i₀)⁻¹ • (x - ∑ i, w i • z i)
  have hg_cont : Continuous g := by fun_prop
  have hg_at : g (∑ i, w i • z i) = z i₀ := by simp [g]
  let V : Set (Fin n → ℝ) := g ⁻¹' A
  refine ⟨V, ?_, hA.preimage hg_cont, ?_⟩
  · intro x hxV
    have hxA : g x ∈ A := hxV
    have hcm : ∑ i, w i • Function.update z i₀ (g x) i = x := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => w i • Function.update z i₀ (g x) i) (Finset.mem_univ i₀)
      have hsplit0 := Finset.add_sum_erase Finset.univ (fun i => w i • z i) (Finset.mem_univ i₀)
      have hrest : ∑ i ∈ Finset.univ.erase i₀, w i • Function.update z i₀ (g x) i =
          ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [← hsplit, Function.update_self, hrest]
      have hsub : ∑ i ∈ Finset.univ.erase i₀, w i • z i =
          (∑ i, w i • z i) - w i₀ • z i₀ := by
        rw [← hsplit0]; abel
      rw [hsub]
      simp only [g, smul_add, smul_smul, mul_inv_cancel₀ hi₀.ne', one_smul]
      abel
    rw [← hcm, mem_convexHull_iff_exists_fintype]
    refine ⟨ι, inferInstance, w, Function.update z i₀ (g x), hw0, hw1, fun i => ?_, rfl⟩
    by_cases hi : i = i₀
    · subst hi; simpa using hxA
    · rw [Function.update_of_ne hi]; exact hzA i
  · change g (∑ i, w i • z i) ∈ A
    rw [hg_at]; exact hzA i₀

/-- Extending a holomorphic function on the tube over the union of two intersecting open convex
sets `C` and `B` to the tube over `convexHull ℝ (C ∪ B)`. -/
private lemma bochner_tube_convex_union {n : ℕ} {C B : Set (Fin n → ℝ)}
    (hC_open : IsOpen C) (hB_open : IsOpen B)
    (hC_conv : Convex ℝ C) (hB_conv : Convex ℝ B)
    {p₁ : Fin n → ℝ} (hp₁_C : p₁ ∈ C) (hp₁_B : p₁ ∈ B)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomain (C ∪ B))) :
    ∃ F : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ F (tubeDomain (convexHull ℝ (C ∪ B))) ∧
      EqOn F f (tubeDomain (C ∪ B)) := by
  classical
  let U : Set (Fin n → ℝ) := C ∪ B
  have hU_open : IsOpen U := hC_open.union hB_open
  have hp₁_U : p₁ ∈ U := Or.inl hp₁_C
  have hU_star : ∀ x ∈ U, segment ℝ p₁ x ⊆ U := by
    intro x hx
    rcases hx with hxC | hxB
    · exact (hC_conv.segment_subset hp₁_C hxC).trans Set.subset_union_left
    · exact (hB_conv.segment_subset hp₁_B hxB).trans Set.subset_union_right
  let P := {p : (Fin n → ℝ) × (Fin n → ℝ) // p.1 ∈ C ∧ p.2 ∈ B}
  have h_tri : ∀ q : P,
      ∃ (W : Set (Fin n → ℝ)) (F_W : (Fin n → ℂ) → ℂ),
        IsOpen W ∧
        convexHull ℝ ({p₁, q.1.1, q.1.2} : Set (Fin n → ℝ)) ⊆ U ∪ W ∧
        (∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ U ∪ W) ∧
        DifferentiableOn ℂ F_W (tubeDomain (U ∪ W)) ∧
        EqOn F_W f (tubeDomain U) := fun q => by
    rcases bochner_tube_triangle hU_open hp₁_U hU_star
        (hU_star q.1.1 (Or.inl q.2.1)) (hU_star q.1.2 (Or.inr q.2.2)) hf with
      ⟨W, F_W, hW_open, h_conv, h_star, _, hF_diff, hF_eq⟩
    exact ⟨W, F_W, hW_open, h_conv, h_star, hF_diff, hF_eq⟩
  let W : P → Set (Fin n → ℝ) := fun q => (h_tri q).choose
  let F_loc : P → (Fin n → ℂ) → ℂ := fun q => (h_tri q).choose_spec.choose
  have hW_open : ∀ q, IsOpen (W q) := fun q => (h_tri q).choose_spec.choose_spec.1
  have hW_conv : ∀ q, convexHull ℝ ({p₁, q.1.1, q.1.2} : Set (Fin n → ℝ)) ⊆ U ∪ W q :=
    fun q => (h_tri q).choose_spec.choose_spec.2.1
  have hW_star : ∀ q, ∀ x ∈ W q, ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ U ∪ W q :=
    fun q => (h_tri q).choose_spec.choose_spec.2.2.1
  have hF_diff : ∀ q, DifferentiableOn ℂ (F_loc q) (tubeDomain (U ∪ W q)) :=
    fun q => (h_tri q).choose_spec.choose_spec.2.2.2.1
  have hF_eq : ∀ q, EqOn (F_loc q) f (tubeDomain U) :=
    fun q => (h_tri q).choose_spec.choose_spec.2.2.2.2
  let V : P → Set (Fin n → ℝ) := fun q => U ∪ W q
  have hV_open : ∀ q, IsOpen (V q) := fun q => hU_open.union (hW_open q)
  have hV_star : ∀ q, ∀ x ∈ V q, ∀ t ∈ Icc (0 : ℝ) 1, p₁ + t • (x - p₁) ∈ V q := by
    intro q x hx t ht
    rcases hx with hxU | hxW
    · have hseg := hU_star x hxU
      have hmem : p₁ + t • (x - p₁) ∈ segment ℝ p₁ x := by
        refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
        module
      exact Or.inl (hseg hmem)
    · exact hW_star q x hxW t ht
  have h_agree : ∀ q₁ q₂ : P, EqOn (F_loc q₁) (F_loc q₂) (tubeDomain (V q₁ ∩ V q₂)) := by
    intro q₁ q₂
    have h_inter_open : IsOpen (V q₁ ∩ V q₂) := (hV_open q₁).inter (hV_open q₂)
    have h_inter_conn : IsConnected (V q₁ ∩ V q₂) :=
      isConnected_of_starShaped ⟨Or.inl hp₁_U, Or.inl hp₁_U⟩
        (fun x hx t ht => ⟨hV_star q₁ x hx.1 t ht, hV_star q₂ x hx.2 t ht⟩)
    have hU_sub : U ⊆ V q₁ ∩ V q₂ :=
      Set.subset_inter Set.subset_union_left Set.subset_union_left
    refine eqOn_tubeDomain_of_eqOn_nonempty_open h_inter_open h_inter_conn
      ((hF_diff q₁).mono (tubeDomain_mono Set.inter_subset_left))
      ((hF_diff q₂).mono (tubeDomain_mono Set.inter_subset_right))
      (nonempty_tubeDomain_of_nonempty ⟨p₁, hp₁_U⟩) (isOpen_tubeDomain hU_open)
      (tubeDomain_mono hU_sub) ?_
    intro z hzU
    rw [hF_eq q₁ hzU, hF_eq q₂ hzU]
  let Ω_ext : Set (Fin n → ℝ) := ⋃ q : P, V q
  let F : (Fin n → ℂ) → ℂ := fun z =>
    if h : ∃ q : P, (fun i => (z i).im) ∈ V q then F_loc h.choose z else 0
  have hF_on_V : ∀ q : P, EqOn F (F_loc q) (tubeDomain (V q)) := by
    intro q z hz
    have hex : ∃ q' : P, (fun i => (z i).im) ∈ V q' := ⟨q, hz⟩
    dsimp only [F]
    split_ifs
    exact h_agree _ q ⟨‹∃ q' : P, (fun i => (z i).im) ∈ V q'›.choose_spec, hz⟩
  have hF_ext_diff : DifferentiableOn ℂ F (tubeDomain Ω_ext) := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨q, hzq⟩
    have hO : IsOpen (tubeDomain (V q)) := isOpen_tubeDomain (hV_open q)
    have h_eq : F =ᶠ[nhds z] F_loc q :=
      Filter.eventually_of_mem (hO.mem_nhds hzq) (fun w hw => hF_on_V q hw)
    have hdiff_at : DifferentiableAt ℂ F z :=
      ((hF_diff q).differentiableAt (hO.mem_nhds hzq)).congr_of_eventuallyEq h_eq
    exact hdiff_at.differentiableWithinAt
  have h_conv_sub : convexHull ℝ (C ∪ B) ⊆ Ω_ext := by
    let S : Set (Fin n → ℝ) := {y | ∃ c ∈ C, ∃ b ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, y = (1 - t) • c + t • b}
    have hS_conv : Convex ℝ S := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      rcases hy₁ with ⟨c₁, hc₁, b₁, hb₁, t₁, ht₁, rfl⟩
      rcases hy₂ with ⟨c₂, hc₂, b₂, hb₂, t₂, ht₂, rfl⟩
      let s₁ := a * (1 - t₁) + b * (1 - t₂)
      let s₂ := a * t₁ + b * t₂
      have hs₁ : 0 ≤ s₁ := add_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁.2))
        (mul_nonneg hb (sub_nonneg.mpr ht₂.2))
      have hs₂ : 0 ≤ s₂ := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
      have hs_sum : s₁ + s₂ = 1 := by
        dsimp [s₁, s₂]; linarith
      by_cases hs₂0 : s₂ = 0
      · have hs₁1 : s₁ = 1 := by linarith
        have ha_t₁ : a * t₁ = 0 := le_antisymm (by linarith [mul_nonneg hb ht₂.1]) (mul_nonneg ha ht₁.1)
        have hb_t₂ : b * t₂ = 0 := le_antisymm (by linarith [mul_nonneg ha ht₁.1]) (mul_nonneg hb ht₂.1)
        have hc_mem : a • c₁ + b • c₂ ∈ C := hC_conv hc₁ hc₂ ha hb hab
        refine ⟨a • c₁ + b • c₂, hc_mem, p₁, hp₁_B, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        have h1 : a * (1 - t₁) = a := by linarith
        have h2 : b * (1 - t₂) = b := by linarith
        calc a • ((1 - t₁) • c₁ + t₁ • b₁) + b • ((1 - t₂) • c₂ + t₂ • b₂)
            = (a * (1 - t₁)) • c₁ + (a * t₁) • b₁ + ((b * (1 - t₂)) • c₂ + (b * t₂) • b₂) := by
                simp only [smul_add, smul_smul]
          _ = a • c₁ + b • c₂ := by rw [h1, h2, ha_t₁, hb_t₂]; simp
      · have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂ (Ne.symm hs₂0)
        by_cases hs₁0 : s₁ = 0
        · have hs₂1 : s₂ = 1 := by linarith
          have ha_t₁ : a * (1 - t₁) = 0 := le_antisymm
            (by linarith [mul_nonneg hb (sub_nonneg.mpr ht₂.2)])
            (mul_nonneg ha (sub_nonneg.mpr ht₁.2))
          have hb_t₂ : b * (1 - t₂) = 0 := le_antisymm
            (by linarith [mul_nonneg ha (sub_nonneg.mpr ht₁.2)])
            (mul_nonneg hb (sub_nonneg.mpr ht₂.2))
          have hb_mem : a • b₁ + b • b₂ ∈ B := hB_conv hb₁ hb₂ ha hb hab
          refine ⟨p₁, hp₁_C, a • b₁ + b • b₂, hb_mem, 1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
          simp only [sub_self, zero_smul, one_smul, zero_add]
          have h1 : a * t₁ = a := by linarith
          have h2 : b * t₂ = b := by linarith
          calc a • ((1 - t₁) • c₁ + t₁ • b₁) + b • ((1 - t₂) • c₂ + t₂ • b₂)
              = (a * (1 - t₁)) • c₁ + (a * t₁) • b₁ + ((b * (1 - t₂)) • c₂ + (b * t₂) • b₂) := by
                  simp only [smul_add, smul_smul]
            _ = a • b₁ + b • b₂ := by rw [h1, h2, ha_t₁, hb_t₂]; simp
        · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁ (Ne.symm hs₁0)
          let c' := (a * (1 - t₁) / s₁) • c₁ + (b * (1 - t₂) / s₁) • c₂
          let b' := (a * t₁ / s₂) • b₁ + (b * t₂ / s₂) • b₂
          have hc' : c' ∈ C := hC_conv hc₁ hc₂
            (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁.2)) hs₁)
            (div_nonneg (mul_nonneg hb (sub_nonneg.mpr ht₂.2)) hs₁)
            (by rw [← add_div, div_self hs₁_pos.ne'])
          have hb' : b' ∈ B := hB_conv hb₁ hb₂
            (div_nonneg (mul_nonneg ha ht₁.1) hs₂)
            (div_nonneg (mul_nonneg hb ht₂.1) hs₂)
            (by rw [← add_div, div_self hs₂_pos.ne'])
          refine ⟨c', hc', b', hb', s₂, ⟨hs₂, by linarith⟩, ?_⟩
          have h1s : 1 - s₂ = s₁ := by linarith
          rw [h1s]
          dsimp [c', b']
          simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs₁_pos.ne', mul_div_cancel₀ _ hs₂_pos.ne']
          abel
    have hCB_sub_S : C ∪ B ⊆ S := by
      intro y hy
      rcases hy with hyC | hyB
      · refine ⟨y, hyC, p₁, hp₁_B, 0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
      · refine ⟨p₁, hp₁_C, y, hyB, 1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
    intro y hy
    have hyS : y ∈ S := convexHull_min hCB_sub_S hS_conv hy
    rcases hyS with ⟨c, hc, b, hb, t, ht, rfl⟩
    let q : P := ⟨(c, b), hc, hb⟩
    refine Set.mem_iUnion.mpr ⟨q, hW_conv q ?_⟩
    have hc_mem : c ∈ convexHull ℝ ({p₁, c, b} : Set (Fin n → ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hb_mem : b ∈ convexHull ℝ ({p₁, c, b} : Set (Fin n → ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    exact convex_convexHull ℝ _ hc_mem hb_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨F, hF_ext_diff.mono (tubeDomain_mono h_conv_sub), fun z hzU => ?_⟩
  let q₀ : P := ⟨(p₁, p₁), hp₁_C, hp₁_B⟩
  have hzV : z ∈ tubeDomain (V q₀) := Set.subset_union_left hzU
  rw [hF_on_V q₀ hzV]
  exact hF_eq q₀ hzU

/-- **Bochner's tube theorem** (`Q107535899`): any holomorphic function on the tube domain
`tubeDomain Ω` over a connected open set `Ω ⊆ ℝ^n` extends holomorphically to the tube domain
over the convex hull `convexHull ℝ Ω`. -/
theorem bochner_tube_theorem {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (tubeDomain Ω)) :
    ∃ F : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ F (tubeDomain (convexHull ℝ Ω)) ∧
      EqOn F f (tubeDomain Ω) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  let B₀ : Set (Fin n → ℝ) := Metric.ball x₀ r₀
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have hB₀_conv : Convex ℝ B₀ := convex_ball x₀ r₀
  -- Inductive reachability from B₀ via overlapping balls in Ω
  let Reachable : (Fin n → ℝ) → Prop := fun x =>
    ∀ (P : (Fin n → ℝ) → Prop),
      (∀ y ∈ B₀, P y) →
      (∀ c r, 0 < r → Metric.ball c r ⊆ Ω → (∃ y ∈ Metric.ball c r, P y) →
        ∀ y ∈ Metric.ball c r, P y) →
      P x
  have hReach_base : ∀ x ∈ B₀, Reachable x := fun x hx P hbase _ => hbase x hx
  have hReach_step : ∀ c r, 0 < r → Metric.ball c r ⊆ Ω →
      (∃ y ∈ Metric.ball c r, Reachable y) → ∀ x ∈ Metric.ball c r, Reachable x := by
    intro c r hr hsub ⟨y, hyB, hyR⟩ x hxB P hbase hstep
    exact hstep c r hr hsub ⟨y, hyB, hyR P hbase hstep⟩ x hxB
  have hΩ_reach : ∀ x ∈ Ω, Reachable x := by
    let R : Set (Fin n → ℝ) := {x ∈ Ω | Reachable x}
    have hR_open : IsOpen R := by
      rw [Metric.isOpen_iff]
      intro x ⟨hxΩ, hxR⟩
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
      refine ⟨r, hr, fun y hy => ⟨hr_sub hy, hReach_step x r hr hr_sub ⟨x, Metric.mem_ball_self hr, hxR⟩ y hy⟩⟩
    have hNR_open : IsOpen (Ω \ R) := by
      rw [Metric.isOpen_iff]
      intro x ⟨hxΩ, hxNR⟩
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
      refine ⟨r, hr, fun y hy => ⟨hr_sub hy, fun hyR => hxNR ⟨hxΩ, ?_⟩⟩⟩
      exact hReach_step x r hr hr_sub ⟨y, hy, hyR.2⟩ x (Metric.mem_ball_self hr)
    have hx₀_R : x₀ ∈ R := ⟨hx₀, hReach_base x₀ (Metric.mem_ball_self hr₀_pos)⟩
    have hsub : Ω ⊆ R ∪ (Ω \ R) := fun x hx => by
      by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · exact Or.inr ⟨hx, hxR⟩
    have h_inter_ne : (Ω ∩ R).Nonempty := ⟨x₀, hx₀, hx₀_R⟩
    intro x hxΩ
    by_contra hxR
    have h_inter_ne2 : (Ω ∩ (Ω \ R)).Nonempty := ⟨x, hxΩ, hxΩ, fun h => hxR h.2⟩
    rcases hΩ_conn.isPreconnected R (Ω \ R) hR_open hNR_open hsub h_inter_ne h_inter_ne2 with
      ⟨z, _, hzR, hzNR⟩
    exact hzNR.2 hzR
  -- Extending (U, F_U) to include a ball around any reachable point x
  have h_ext_point : ∀ x, Reachable x →
      ∀ (U : Set (Fin n → ℝ)) (F_U : (Fin n → ℂ) → ℂ),
        IsOpen U → Convex ℝ U → B₀ ⊆ U → U ⊆ convexHull ℝ Ω →
        DifferentiableOn ℂ F_U (tubeDomain U) → EqOn F_U f (tubeDomain B₀) →
        ∃ (U' : Set (Fin n → ℝ)) (F' : (Fin n → ℂ) → ℂ) (r_x : ℝ),
          0 < r_x ∧ IsOpen U' ∧ Convex ℝ U' ∧ U ⊆ U' ∧ U' ⊆ convexHull ℝ Ω ∧
          Metric.ball x r_x ⊆ U' ∩ Ω ∧
          DifferentiableOn ℂ F' (tubeDomain U') ∧
          EqOn F' F_U (tubeDomain U) ∧
          EqOn F' f (tubeDomain (Metric.ball x r_x)) := by
    intro x hxR
    apply hxR (fun x => ∀ (U : Set (Fin n → ℝ)) (F_U : (Fin n → ℂ) → ℂ),
      IsOpen U → Convex ℝ U → B₀ ⊆ U → U ⊆ convexHull ℝ Ω →
      DifferentiableOn ℂ F_U (tubeDomain U) → EqOn F_U f (tubeDomain B₀) →
      ∃ (U' : Set (Fin n → ℝ)) (F' : (Fin n → ℂ) → ℂ) (r_x : ℝ),
        0 < r_x ∧ IsOpen U' ∧ Convex ℝ U' ∧ U ⊆ U' ∧ U' ⊆ convexHull ℝ Ω ∧
        Metric.ball x r_x ⊆ U' ∩ Ω ∧
        DifferentiableOn ℂ F' (tubeDomain U') ∧
        EqOn F' F_U (tubeDomain U) ∧
        EqOn F' f (tubeDomain (Metric.ball x r_x)))
    · -- Base: x ∈ B₀
      intro y hyB U F_U hU_open hU_conv hB₀_U hU_sub hF_diff hF_eq
      have hrx_pos : 0 < r₀ - dist y x₀ := sub_pos.mpr (Metric.mem_ball.mp hyB)
      have h_sub_B₀ : Metric.ball y (r₀ - dist y x₀) ⊆ B₀ := by
        intro z hz
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z y x₀]
      exact ⟨U, F_U, r₀ - dist y x₀, hrx_pos, hU_open, hU_conv, Subset.rfl, hU_sub,
        Set.subset_inter (h_sub_B₀.trans hB₀_U) (h_sub_B₀.trans hr₀_sub),
        hF_diff, fun _ _ => rfl, fun z hz => hF_eq (h_sub_B₀ hz)⟩
    · -- Step: overlapping ball B = ball c r ⊆ Ω
      intro c r hr hB_sub ⟨y, hyB, hyIH⟩ x hxB U F_U hU_open hU_conv hB₀_U hU_sub hF_diff hF_eq
      rcases hyIH U F_U hU_open hU_conv hB₀_U hU_sub hF_diff hF_eq with
        ⟨U₁, F₁, r_y, hry_pos, hU₁_open, hU₁_conv, hU_U₁, hU₁_sub, hBy_sub, hF₁_diff, hF₁_eqU, hF₁_eqBy⟩
      let B : Set (Fin n → ℝ) := Metric.ball c r
      have hB_open : IsOpen B := Metric.isOpen_ball
      have hB_conv : Convex ℝ B := convex_ball c r
      have h_inter_open : IsOpen (U₁ ∩ B) := hU₁_open.inter hB_open
      have h_inter_conv : Convex ℝ (U₁ ∩ B) := hU₁_conv.inter hB_conv
      have h_inter_conn : IsConnected (U₁ ∩ B) :=
        h_inter_conv.isConnected ⟨y, (hBy_sub (Metric.mem_ball_self hry_pos)).1, hyB⟩
      let O : Set (Fin n → ℝ) := Metric.ball y r_y ∩ B
      have hO_open : IsOpen O := Metric.isOpen_ball.inter hB_open
      have hO_ne : O.Nonempty := ⟨y, Metric.mem_ball_self hry_pos, hyB⟩
      have hO_sub : O ⊆ U₁ ∩ B := Set.inter_subset_inter_left B (hBy_sub.trans Set.inter_subset_left)
      have h_eq_inter : EqOn F₁ f (tubeDomain (U₁ ∩ B)) := by
        refine eqOn_tubeDomain_of_eqOn_nonempty_open h_inter_open h_inter_conn
          (hF₁_diff.mono (tubeDomain_mono Set.inter_subset_left))
          (hf.mono (tubeDomain_mono (Set.inter_subset_right.trans hB_sub)))
          (nonempty_tubeDomain_of_nonempty hO_ne) (isOpen_tubeDomain hO_open)
          (tubeDomain_mono hO_sub) ?_
        intro z hzO
        exact hF₁_eqBy hzO.1
      let g : (Fin n → ℂ) → ℂ := fun z => if (fun i => (z i).im) ∈ U₁ then F₁ z else f z
      have hg_diff : DifferentiableOn ℂ g (tubeDomain (U₁ ∪ B)) := by
        intro z hz
        rcases hz with hzU₁ | hzB
        · have hO₁ : IsOpen (tubeDomain U₁) := isOpen_tubeDomain hU₁_open
          have h_eq : g =ᶠ[nhds z] F₁ :=
            Filter.eventually_of_mem (hO₁.mem_nhds hzU₁) fun w hw => by
              have hw' : (fun i => (w i).im) ∈ U₁ := hw
              simp [g, hw']
          exact ((hF₁_diff.differentiableAt (hO₁.mem_nhds hzU₁)).congr_of_eventuallyEq h_eq).differentiableWithinAt
        · have hO₂ : IsOpen (tubeDomain B) := isOpen_tubeDomain hB_open
          have h_eq : g =ᶠ[nhds z] f :=
            Filter.eventually_of_mem (hO₂.mem_nhds hzB) fun w hw => by
              dsimp only [g]
              split_ifs with hwU₁
              · exact h_eq_inter ⟨hwU₁, hw⟩
              · rfl
          exact (((hf.mono (tubeDomain_mono hB_sub)).differentiableAt
            (hO₂.mem_nhds hzB)).congr_of_eventuallyEq h_eq).differentiableWithinAt
      have hyU₁ : y ∈ U₁ := (hBy_sub (Metric.mem_ball_self hry_pos)).1
      rcases bochner_tube_convex_union hU₁_open hB_open hU₁_conv hB_conv hyU₁ hyB hg_diff with
        ⟨F₂, hF₂_diff, hF₂_eqg⟩
      let U₂ : Set (Fin n → ℝ) := convexHull ℝ (U₁ ∪ B)
      have hU₂_open : IsOpen U₂ := isOpen_convexHull_of_isOpen (hU₁_open.union hB_open)
      have hU₂_conv : Convex ℝ U₂ := convex_convexHull ℝ (U₁ ∪ B)
      have hU₁_U₂ : U₁ ⊆ U₂ := Set.subset_union_left.trans (subset_convexHull ℝ _)
      have hB_U₂ : B ⊆ U₂ := Set.subset_union_right.trans (subset_convexHull ℝ _)
      have hU₂_sub : U₂ ⊆ convexHull ℝ Ω :=
        convexHull_min (Set.union_subset hU₁_sub (hB_sub.trans (subset_convexHull ℝ Ω)))
          (convex_convexHull ℝ Ω)
      have hrx_pos : 0 < r - dist x c := sub_pos.mpr (Metric.mem_ball.mp hxB)
      have hBx_B : Metric.ball x (r - dist x c) ⊆ B := by
        intro z hz
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z x c]
      refine ⟨U₂, F₂, r - dist x c, hrx_pos, hU₂_open, hU₂_conv, hU_U₁.trans hU₁_U₂, hU₂_sub,
        Set.subset_inter (hBx_B.trans hB_U₂) (hBx_B.trans hB_sub), hF₂_diff, ?_, ?_⟩
      · intro z hzU
        have hzU₁ : z ∈ tubeDomain U₁ := tubeDomain_mono hU_U₁ hzU
        have hz_eq := hF₂_eqg (Set.subset_union_left hzU₁)
        have hzU₁' : (fun i => (z i).im) ∈ U₁ := hzU₁
        dsimp only [g] at hz_eq
        split_ifs at hz_eq
        rw [hz_eq]; exact hF₁_eqU hzU
      · intro z hzBx
        have hzB : z ∈ tubeDomain B := tubeDomain_mono hBx_B hzBx
        have hz_eq := hF₂_eqg (Set.subset_union_right hzB)
        dsimp only [g] at hz_eq
        split_ifs at hz_eq
        · rw [hz_eq]; exact h_eq_inter ⟨‹_›, hzB⟩
        · exact hz_eq
  -- Extending to any finite subset S ⊆ Ω
  have h_ext_finset : ∀ S : Finset (Fin n → ℝ), (↑S : Set (Fin n → ℝ)) ⊆ Ω →
      ∃ (U_S : Set (Fin n → ℝ)) (F_S : (Fin n → ℂ) → ℂ),
        IsOpen U_S ∧ Convex ℝ U_S ∧ B₀ ⊆ U_S ∧ U_S ⊆ convexHull ℝ Ω ∧
        (↑S : Set (Fin n → ℝ)) ⊆ U_S ∧
        DifferentiableOn ℂ F_S (tubeDomain U_S) ∧ EqOn F_S f (tubeDomain B₀) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨B₀, f, hB₀_open, hB₀_conv, Subset.rfl, hr₀_sub.trans (subset_convexHull ℝ Ω),
        by simp, hf.mono (tubeDomain_mono hr₀_sub), fun _ _ => rfl⟩
    | @insert a s _ ih =>
      intro has
      have haΩ : a ∈ Ω := has (Finset.mem_insert_self a s)
      have hsΩ : (↑s : Set (Fin n → ℝ)) ⊆ Ω := (Finset.coe_subset.mpr (Finset.subset_insert a s)).trans has
      rcases ih hsΩ with ⟨U_s, F_s, hUs_open, hUs_conv, hB₀_Us, hUs_sub, hs_Us, hFs_diff, hFs_eq⟩
      rcases h_ext_point a (hΩ_reach a haΩ) U_s F_s hUs_open hUs_conv hB₀_Us hUs_sub hFs_diff hFs_eq with
        ⟨U', F', r_a, hra_pos, hU'_open, hU'_conv, hUs_U', hU'_sub, hBa_sub, hF'_diff, hF'_eq, _⟩
      refine ⟨U', F', hU'_open, hU'_conv, hB₀_Us.trans hUs_U', hU'_sub, ?_, hF'_diff, ?_⟩
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact (hBa_sub (Metric.mem_ball_self hra_pos)).1
        · exact hUs_U' (hs_Us hys)
      · intro z hzB₀
        rw [hF'_eq (tubeDomain_mono hB₀_Us hzB₀)]
        exact hFs_eq hzB₀
  -- Glue over all finite subsets S ⊆ Ω
  let FinSub := {S : Finset (Fin n → ℝ) // (↑S : Set (Fin n → ℝ)) ⊆ Ω}
  let U_fin : FinSub → Set (Fin n → ℝ) := fun S => (h_ext_finset S.1 S.2).choose
  let F_fin : FinSub → (Fin n → ℂ) → ℂ := fun S => (h_ext_finset S.1 S.2).choose_spec.choose
  have hU_open : ∀ S, IsOpen (U_fin S) := fun S => (h_ext_finset S.1 S.2).choose_spec.choose_spec.1
  have hU_conv : ∀ S, Convex ℝ (U_fin S) := fun S => (h_ext_finset S.1 S.2).choose_spec.choose_spec.2.1
  have hB₀_U : ∀ S, B₀ ⊆ U_fin S := fun S => (h_ext_finset S.1 S.2).choose_spec.choose_spec.2.2.1
  have hS_U : ∀ S : FinSub, (↑S.1 : Set (Fin n → ℝ)) ⊆ U_fin S :=
    fun S => (h_ext_finset S.1 S.2).choose_spec.choose_spec.2.2.2.2.1
  have hF_diff : ∀ S, DifferentiableOn ℂ (F_fin S) (tubeDomain (U_fin S)) :=
    fun S => (h_ext_finset S.1 S.2).choose_spec.choose_spec.2.2.2.2.2.1
  have hF_eq : ∀ S, EqOn (F_fin S) f (tubeDomain B₀) :=
    fun S => (h_ext_finset S.1 S.2).choose_spec.choose_spec.2.2.2.2.2.2
  have h_agree : ∀ S₁ S₂ : FinSub, EqOn (F_fin S₁) (F_fin S₂) (tubeDomain (U_fin S₁ ∩ U_fin S₂)) := by
    intro S₁ S₂
    have h_inter_open : IsOpen (U_fin S₁ ∩ U_fin S₂) := (hU_open S₁).inter (hU_open S₂)
    have h_inter_conv : Convex ℝ (U_fin S₁ ∩ U_fin S₂) := (hU_conv S₁).inter (hU_conv S₂)
    have h_inter_conn : IsConnected (U_fin S₁ ∩ U_fin S₂) :=
      h_inter_conv.isConnected ⟨x₀, hB₀_U S₁ (Metric.mem_ball_self hr₀_pos),
        hB₀_U S₂ (Metric.mem_ball_self hr₀_pos)⟩
    have hB₀_sub : B₀ ⊆ U_fin S₁ ∩ U_fin S₂ := Set.subset_inter (hB₀_U S₁) (hB₀_U S₂)
    refine eqOn_tubeDomain_of_eqOn_nonempty_open h_inter_open h_inter_conn
      ((hF_diff S₁).mono (tubeDomain_mono Set.inter_subset_left))
      ((hF_diff S₂).mono (tubeDomain_mono Set.inter_subset_right))
      (nonempty_tubeDomain_of_nonempty ⟨x₀, Metric.mem_ball_self hr₀_pos⟩)
      (isOpen_tubeDomain hB₀_open) (tubeDomain_mono hB₀_sub) ?_
    intro z hzB₀
    rw [hF_eq S₁ hzB₀, hF_eq S₂ hzB₀]
  let F : (Fin n → ℂ) → ℂ := fun z =>
    if h : ∃ S : FinSub, (fun i => (z i).im) ∈ U_fin S then F_fin h.choose z else 0
  have hF_on_U : ∀ S : FinSub, EqOn F (F_fin S) (tubeDomain (U_fin S)) := by
    intro S z hz
    have hex : ∃ S' : FinSub, (fun i => (z i).im) ∈ U_fin S' := ⟨S, hz⟩
    dsimp only [F]
    split_ifs
    exact h_agree _ S ⟨‹∃ S' : FinSub, (fun i => (z i).im) ∈ U_fin S'›.choose_spec, hz⟩
  have h_conv_sub : convexHull ℝ Ω ⊆ ⋃ S : FinSub, U_fin S := by
    intro y hy
    rw [mem_convexHull_iff_exists_fintype] at hy
    rcases hy with ⟨ι, _, w, z, hw0, hw1, hzΩ, rfl⟩
    let S : Finset (Fin n → ℝ) := Finset.univ.image z
    have hS_sub : (↑S : Set (Fin n → ℝ)) ⊆ Ω := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hzΩ i
    let S' : FinSub := ⟨S, hS_sub⟩
    refine Set.mem_iUnion.mpr ⟨S', ?_⟩
    have hcm : (∑ i, w i • z i) ∈ convexHull ℝ (↑S : Set (Fin n → ℝ)) := by
      rw [mem_convexHull_iff_exists_fintype]
      exact ⟨ι, inferInstance, w, z, hw0, hw1,
        fun i => Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i)), rfl⟩
    exact convexHull_min (hS_U S') (hU_conv S') hcm
  have hF_diff_conv : DifferentiableOn ℂ F (tubeDomain (convexHull ℝ Ω)) := by
    intro z hz
    rcases Set.mem_iUnion.mp (h_conv_sub hz) with ⟨S, hzS⟩
    have hO : IsOpen (tubeDomain (U_fin S)) := isOpen_tubeDomain (hU_open S)
    have h_eq : F =ᶠ[nhds z] F_fin S :=
      Filter.eventually_of_mem (hO.mem_nhds hzS) (fun w hw => hF_on_U S hw)
    have hdiff_at : DifferentiableAt ℂ F z :=
      ((hF_diff S).differentiableAt (hO.mem_nhds hzS)).congr_of_eventuallyEq h_eq
    exact hdiff_at.differentiableWithinAt
  refine ⟨F, hF_diff_conv, ?_⟩
  refine eqOn_tubeDomain_of_eqOn_nonempty_open hΩ_open hΩ_conn
    (hF_diff_conv.mono (tubeDomain_mono (subset_convexHull ℝ Ω))) hf
    (nonempty_tubeDomain_of_nonempty ⟨x₀, Metric.mem_ball_self hr₀_pos⟩)
    (isOpen_tubeDomain hB₀_open) (tubeDomain_mono hr₀_sub) ?_
  intro z hzB₀
  let S₀ : FinSub := ⟨∅, by simp⟩
  rw [hF_on_U S₀ (tubeDomain_mono (hB₀_U S₀) hzB₀)]
  exact hF_eq S₀ hzB₀

end BochnerTube
