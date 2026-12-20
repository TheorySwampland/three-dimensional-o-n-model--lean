module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Heat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GreenVariational

/-! Truncated potentials and the single-site Green bound from
ising-ii/random.md, lines 116–148. Each bound is uniform in the
truncation and the source direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open Infrared QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

theorem green_single {N : ℕ+} (v : SpinSpace N) (hv : ‖v‖ = 1) :
    greenForm (Finsupp.single 0 v) ≤ 1.517281 / 6 := by
  refine ciSup_le fun n => ?_
  exact (cost_potential_le_pair n _).trans ((pair_single v hv n).trans_le (lazy_sum_le n))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
