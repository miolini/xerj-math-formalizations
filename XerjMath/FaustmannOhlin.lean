module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace FaustmannOhlin

/-- Infinite-rotation land expectation value (LEV) of a timber stand with value
function `f`, planting cost `c`, and continuous discount rate `r` at rotation age `T`:
`LEV(T) = (f(T) exp(-r T) - c) / (1 - exp(-r T))`. -/
noncomputable def lev (f : ℝ → ℝ) (c r T : ℝ) : ℝ :=
  (f T * Real.exp (-r * T) - c) / (1 - Real.exp (-r * T))

/-- Alternative form of land expectation value in terms of `exp(r T)`:
`LEV(T) = (f(T) - c exp(r T)) / (exp(r T) - 1)` for `r > 0`, `T > 0`. -/
theorem lev_eq_exp_pos (f : ℝ → ℝ) (c : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    lev f c r T = (f T - c * Real.exp (r * T)) / (Real.exp (r * T) - 1) := by
  have hrT : 0 < r * T := mul_pos hr hT
  have h1 : 1 - Real.exp (-r * T) ≠ 0 := by
    have hlt : Real.exp (-r * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h2 : Real.exp (r * T) - 1 ≠ 0 := by
    have hgt : 1 < Real.exp (r * T) := Real.one_lt_exp_iff.mpr hrT
    linarith
  have hexp : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  simp only [lev]
  rw [div_eq_div_iff h1 h2]
  linear_combination (f T - c) * hexp

/-- Standing-timber plus land-rent identity:
`f(T) + LEV(T) = (f(T) - c) / (1 - exp(-r T))` for `r > 0`, `T > 0`. -/
theorem add_lev_eq (f : ℝ → ℝ) (c : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    f T + lev f c r T = (f T - c) / (1 - Real.exp (-r * T)) := by
  have h1 : 1 - Real.exp (-r * T) ≠ 0 := by
    have hlt : Real.exp (-r * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hr hT])
    linarith
  simp only [lev, neg_mul]
  rw [neg_mul] at h1
  field_simp [h1]
  ring

/-- Derivative of the land expectation value `LEV(T)` at `T > 0`. -/
theorem hasDerivAt_lev {f : ℝ → ℝ} {f' c r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hf : HasDerivAt f f' T) :
    HasDerivAt (lev f c r)
      (((f' - c * r * Real.exp (r * T)) * (Real.exp (r * T) - 1) -
          (f T - c * Real.exp (r * T)) * (r * Real.exp (r * T))) /
        (Real.exp (r * T) - 1) ^ 2) T := by
  have hrT : 0 < r * T := mul_pos hr hT
  have hD_ne : Real.exp (r * T) - 1 ≠ 0 := by
    have hgt : 1 < Real.exp (r * T) := Real.one_lt_exp_iff.mpr hrT
    linarith
  have hexp_d : HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * T)) T := by
    have hlin : HasDerivAt (fun t => r * t) r T := by
      simpa using (hasDerivAt_id T).const_mul r
    simpa [mul_comm] using hlin.exp
  have hN : HasDerivAt (fun t => f t - c * Real.exp (r * t))
      (f' - c * r * Real.exp (r * T)) T := by
    convert hf.sub (hexp_d.const_mul c) using 1
    ring
  have hD : HasDerivAt (fun t => Real.exp (r * t) - 1) (r * Real.exp (r * T)) T :=
    hexp_d.sub_const 1
  have hquot := hN.div hD hD_ne
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with t ht
  exact lev_eq_exp_pos f c hr ht

/-- **Faustmann-Ohlin optimality condition**:
At any interior local maximizer `T > 0` of `LEV`,
`f'(T) = r * (f(T) - c) / (1 - exp(-r T)) = r * (f(T) + LEV(T))`. -/
theorem faustmann_ohlin_optimality {f : ℝ → ℝ} {f' c r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hf : HasDerivAt f f' T)
    (hmax : IsLocalMax (lev f c r) T) :
    f' = r * (f T - c) / (1 - Real.exp (-r * T)) ∧
      f' = r * (f T + lev f c r T) := by
  have hd := hasDerivAt_lev (c := c) hr hT hf
  have hzero := hmax.hasDerivAt_eq_zero hd
  have hD_ne : Real.exp (r * T) - 1 ≠ 0 := by
    have hgt : 1 < Real.exp (r * T) := Real.one_lt_exp_iff.mpr (mul_pos hr hT)
    linarith
  have h1_ne : 1 - Real.exp (-r * T) ≠ 0 := by
    have hlt : Real.exp (-r * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hr hT])
    linarith
  have hnum : (f' - c * r * Real.exp (r * T)) * (Real.exp (r * T) - 1) -
      (f T - c * Real.exp (r * T)) * (r * Real.exp (r * T)) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hD_ne)
  have heq_pos : f' * (Real.exp (r * T) - 1) = r * Real.exp (r * T) * (f T - c) := by
    linear_combination hnum
  have hexp : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hmain : f' = r * (f T - c) / (1 - Real.exp (-r * T)) := by
    rw [eq_div_iff h1_ne]
    linear_combination (Real.exp (-r * T)) * heq_pos + (r * (f T - c) - f') * hexp
  refine ⟨hmain, ?_⟩
  rw [add_lev_eq f c hr hT, mul_div_assoc', hmain]

/-- **Faustmann vs. Fisher rotation comparison**:
Whenever the Faustmann optimal rotation `T_Fst > 0` yields positive land expectation value
(`LEV(T_Fst) > 0`, `f(T_Fst) > 0`), and `T_Fsh > 0` satisfies the single-rotation Fisher
rule `f'(T_Fsh) = r * f(T_Fsh)` (`f(T_Fsh) > 0`), under strictly decreasing relative growth
rate `t ↦ f'(t) / f(t)` on `(0, ∞)`, the Faustmann rotation is strictly shorter than the
Fisher rotation (`T_Fst < T_Fsh`). -/
theorem faustmann_shorter_than_fisher {f f' : ℝ → ℝ} {c r T_Fst T_Fsh : ℝ}
    (hr : 0 < r) (hTFst : 0 < T_Fst) (hTFsh : 0 < T_Fsh)
    (hf_Fst : HasDerivAt f (f' T_Fst) T_Fst)
    (hmax : IsLocalMax (lev f c r) T_Fst)
    (hf_pos_Fst : 0 < f T_Fst) (hlev_pos : 0 < lev f c r T_Fst)
    (hf_pos_Fsh : 0 < f T_Fsh) (hFisher : f' T_Fsh = r * f T_Fsh)
    (hanti : StrictAntiOn (fun t => f' t / f t) (Set.Ioi 0)) :
    T_Fst < T_Fsh := by
  have hopt := (faustmann_ohlin_optimality hr hTFst hf_Fst hmax).2
  have hrel_Fst : r < f' T_Fst / f T_Fst := by
    rw [lt_div_iff₀ hf_pos_Fst, hopt]
    nlinarith [hr, hlev_pos]
  have hrel_Fsh : f' T_Fsh / f T_Fsh = r := by
    rw [hFisher, mul_div_cancel_right₀ _ hf_pos_Fsh.ne']
  have hgt : f' T_Fsh / f T_Fsh < f' T_Fst / f T_Fst := by linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hgt
    exact lt_irrefl _ hgt
  · exact (hanti hTFsh hTFst hlt).not_gt hgt

end FaustmannOhlin
