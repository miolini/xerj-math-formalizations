module

public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic


/-! The theorem on friends and strangers (Q837506): every two-coloring of the
edges of a six-vertex complete graph contains a monochromatic triangle. -/

public section
namespace XerjMath

set_option maxHeartbeats 2000000

/-- In every coloring of the edges among six vertices there are three distinct
vertices whose three edges have the same color. Edges are read in increasing
order, so no symmetry assumption on `color` is needed. -/
theorem friends_and_strangers (color : Fin 6 → Fin 6 → Bool) :
    ∃ a b c : Fin 6, a < b ∧ b < c ∧
      color a b = color a c ∧ color a c = color b c := by
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero]
  norm_num
  simp (config := { singlePass := true }) only [Bool.eq_iff_iff]
  grind

#print axioms friends_and_strangers
end XerjMath
