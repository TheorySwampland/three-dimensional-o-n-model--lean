module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mode

/-! Both retained high spaces are kernels of continuous maps. Their low
coordinates are closed subspaces of a finite dimensional band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Network.Eliminate (low)
open Channel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Projection.Signed.Data E)

scoped instance whole_complete (ε : ℝ) : CompleteSpace ↥(a.whole ε) :=
  IsClosed.completeSpace_coe (hs := (a.part ε - 1).isClosed_ker)

scoped instance space_complete (ε : ℝ) : CompleteSpace ↥(a.space ε) :=
  IsClosed.completeSpace_coe (hs := (a.sector ε - 1).isClosed_ker)

variable {Q : FieldLaw 2} {Δ p : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (sp : Spectrum Q Δ) (hp : 0 ≤ p)

set_option synthInstance.maxHeartbeats 240000

scoped instance even_complete : CompleteSpace (evenSpace sp hp) :=
  FiniteDimensional.completeSpace ℝ (evenSpace sp hp)

scoped instance first_complete : CompleteSpace ↥(First.first sp hp) :=
  FiniteDimensional.completeSpace ℝ ↥(First.first sp hp)

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
