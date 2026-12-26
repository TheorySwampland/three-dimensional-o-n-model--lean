module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total.Sparse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Uniform

/-! The mirror moment bound and its uniform version for higher cancellation orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The signed moment bound for the fine slots and the corrected coarse overlap. -/
theorem mirror_moment (h : Setting β ν i j) : MirrorMoment i j ν :=
  Mirror.Total.of_weak h (Mirror.Weak.estimate h)

/-- The same bound holds for every sufficiently high order in the fine and coarse kernels. -/
theorem mirror_moment' (h : Setting β ν i j) : MirrorMoment' i j ν :=
  (mirror_moment h).uniform

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
