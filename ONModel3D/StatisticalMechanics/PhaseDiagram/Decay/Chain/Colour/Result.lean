module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Extend

/-! The magnetic contraction rule for mutually disjoint windows of arbitrary
complex vectors and symmetric trace-zero tensor colours, output C2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m : Fin N}

theorem colour (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hf : IsFree i j ν) : Colour i j ν :=
  Mixed.Context.colour (β := β) ⟨h,hij,hf,m,hm,hjm⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
