module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pointwise convergence after each term of a norm-convergent
operator series suffices on a uniformly bounded set of inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Coordinate

theorem operator_limit {I E U : Type*} {l : Filter I}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {x : I → E} {y : E} {T : ℕ → E →L[ℝ] U} {L : E →L[ℝ] U} (hs : HasSum T L)
    (hb : ∀ i, ‖x i‖ ≤ ‖y‖)
    (h : ∀ j, Tendsto (fun i => T j (x i)) l (𝓝 (T j y))) :
    Tendsto (fun i => L (x i)) l (𝓝 (L y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s,he⟩ := (Metric.tendsto_nhds.mp hs _ (show 0 < ε/3/(‖y‖+1) by positivity)).exists
  let A := ∑ i ∈ s, T i
  have hn (v : E) (hv : ‖v‖ ≤ ‖y‖) : dist (L v) (A v) < ε/3 := by
    have ht : ‖L-A‖ < ε/3/(‖y‖+1) := by rw [norm_sub_rev,← dist_eq_norm]; exact he
    rw [dist_eq_norm,← _root_.sub_apply]
    exact ((L-A).le_opNorm v).trans_lt
      ((mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp ht))
  have ht : Tendsto (fun i => A (x i)) l (𝓝 (A y)) := by
    simp only [A,_root_.sum_apply]
    exact tendsto_finsetSum _ fun j _ => h j
  filter_upwards [Metric.tendsto_nhds.mp ht _ (show 0 < ε/3 by positivity)] with i hi
  linarith only [hn (x i) (hb i),hn y le_rfl,hi,dist_triangle (L (x i)) (A (x i)) (L y),
    dist_triangle (A (x i)) (A y) (L y),dist_comm (A y) (L y)]

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
