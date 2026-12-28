module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-! Magnetic recovery from the rectangular-record estimate in the
actual critical law. Every nonzero full weak limit suffices. In
particular the normalization of a given conformal limit can be kept. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery

open Critical Critical.Interaction Scaling NonGaussian MeasureTheory Filter
open Stress.Fixed.Construction.Displacement
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2}

/-- Only the loss for the fixed mirror geometry is needed. -/
theorem of_shield (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hs : Recovery.Layer.Shield ν) : CubeRecovery ν S z μ := by
  obtain ⟨η,L,hη,hL,hg⟩ := Smooth.regular hν hS ⟨z,μ,h,hμ⟩
  obtain ⟨B,hB,hb⟩ := Smooth.fold_lower hν hS h hμ
  exact Prediction.recovery hS h (Smooth.net_of_limit hν hS h hμ)
    (Compression.of_regular hν hη hL hg hB hb hs)

/-- Three rectangles suffice to account for all six boundary increments. -/
theorem of_three (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hs : Recovery.Layer.ThreeStep hν) : CubeRecovery ν S z μ :=
  of_shield hν hS h hμ hs.shield

variable {Δ : ℝ} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem of_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hs : Recovery.Layer.ThreeStep hν) : CubeRecovery ν S z μ :=
  of_three hν hS h.convergence.1 (FirstZero.Ball.law_ne_zero h.nondegenerate) hs

/-- The input used for the exterior annular prediction also gives
recovery from magnetic bits on the inner side of the cube. -/
theorem of_nine (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hs : NineStep hν) : CubeRecovery ν S z μ :=
  of_conformal hν hS h (Recovery.Layer.threeStep hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery
