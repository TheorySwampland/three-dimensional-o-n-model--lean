module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Subset

/-! Single-site low-order contractions and the uniform ordinary lower bound in
an arbitrary colour plane, for output C2 and the density estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m : Fin N}

theorem low (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hf : IsFree i j ν) : Selector.Circle.Low i j ν :=
  Mixed.Context.low (β := β) ⟨h,hij,hf,m,hm,hjm⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
