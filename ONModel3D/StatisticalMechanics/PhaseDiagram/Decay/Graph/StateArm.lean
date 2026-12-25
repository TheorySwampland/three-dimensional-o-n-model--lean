module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Form

/-! The comparison of arm masses for a boundary state, replica/ward.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State

open MeasureTheory Filter
open Duration (Window push_nonneg)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mass of `k` arms to `q` against the share of one end, by the arithmetic and
geometric means of the root parameters. -/
theorem arm_le (h : BoundaryState β ν) (hij : i ≠ j) {p W q : Window} (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hq : 0 ≤ q) {k : ℕ} (hk : 1 ≤ k) (hA : 0 < arm i j ν p k W) :
    arm i j ν p k q / arm i j ν p k W ≤ share i j ν p k W q ^ k := by
  have hl := arm_limit (i := i) (j := j) h p k W
  refine le_of_tendsto_of_tendsto ((arm_limit h p k q).div hl hA.ne')
    ((share_limit h p k W q hA).pow k) ?_
  filter_upwards [hl.eventually (lt_mem_nhds hA)] with n hn
  exact Graph.Source.arm_le hij (fun _ => h.pos.le) (push_nonneg _ hp) (push_nonneg _ hW)
    (push_nonneg _ hq) hk hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
end
