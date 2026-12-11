module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Absolute convergence theorem

The observatory entry Q332465 asks for the absolute convergence theorem. In a
complete normed additive group, summability of the norms implies convergence
of the original series. Mathlib already contains the underlying Cauchy estimate;
the declaration below supplies an explicit statement for this observatory entry.
-/

public section

namespace XerjMath

open Filter Finset
open scoped Topology

/-- Absolute convergence implies convergence in every complete normed additive group. -/
theorem absolute_convergence {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → E) (h : Summable (fun n => ‖f n‖)) :
    ∃ s : E, Tendsto (fun n => ∑ k ∈ range n, f k) atTop (𝓝 s) := by
  have hs : Summable f :=
    summable_iff_cauchySeq_finset.mpr (cauchySeq_finset_of_summable_norm h)
  exact ⟨∑' n, f n, hs.hasSum.tendsto_sum_nat⟩

#print axioms absolute_convergence

end XerjMath
