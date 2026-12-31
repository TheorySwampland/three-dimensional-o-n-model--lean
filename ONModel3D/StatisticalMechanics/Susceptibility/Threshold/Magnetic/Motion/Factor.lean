module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Window

/-! Locality of the mixed pair after subtracting the mean of the even factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)

theorem factor_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) (i : Fin 2) (a : ℕ) : Local r (factor ν r i a) := by
  unfold factor
  split
  · exact local_center (signal_local ..) _
  exact power_local ..

theorem local_separated (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Local (r+l) (Magnetic.separated ν r l a b) :=
  ((factor_local ..).translate (neg_offset_mem l)).mul
    ((factor_local ..).translate (offset_mem l))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion
end
