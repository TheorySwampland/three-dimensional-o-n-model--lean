module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeEdge

/-! An ordered time stage at each gap arity and each component word.
The growth data produce a tempered boundary, including the zero-gap
case. The frequency support refers to this particular boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction QFTInfra.Foundation

structure TimeFamily (N : ℕ+) where
  stage : (k : ℕ) → (Fin (k+1) → Fin N) → OSIITimeContinuationStage 2 k
  bound : ∀ k l, OSIIFullTimeStageVladimirovGrowthData (stage k l)

namespace TimeFamily

variable {N : ℕ+} (A : TimeFamily N)

def Edges (M : MomentFamily N) : Prop :=
  ∀ (k : ℕ) (l : Fin (k+1) → Fin N), TimeEdge (M (k+1) l) (A.stage k l)

def Supported : Prop :=
  ∀ (k : ℕ) (l : Fin (k+1) → Fin N), HasFourierSupportInDualCone
    (osiiReducedForwardFlatCone 2 k) (osiiCanonicalFrequencyDistribution
      (A.bound k l).toTemperedBoundaryDataAllArity.reducedBoundary)

def reduced (hs : A.Supported) : Reduced N := fun k l =>
  (A.bound k l).toTemperedBoundaryDataAllArity.toReducedForwardTubeBoundarySpectralData (hs k l)

theorem boundary (hs : A.Supported) (k : ℕ) (l : Fin (k+1) → Fin N) :
    (A.reduced hs k l).boundaryDistribution =
      (A.bound k l).toTemperedBoundaryDataAllArity.reducedBoundary := rfl

theorem realization (hs : A.Supported) (k : ℕ) (l : Fin (k+1) → Fin N) :
    OSIIReducedForwardTubeTimeSliceRealizationData
      (A := A.stage k l) ((A.reduced hs).data k l) :=
  (A.bound k l).toTemperedBoundaryDataAllArity.toForwardTubeTimeSliceRealizationData _

end TimeFamily
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
