module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Source

/-! Physical end prices remove the final pressure hypothesis
from the late bound and leave only the refinement step in the
construction of the source estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (Weight patch)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem late (hw : Weight η) : OnSource hν hS hp P (Tip.Late η) :=
  Tip.late_of_prices hν hS hp hw (actual hν hS hp)

theorem sourced (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (ha : OnSource hν hS hp P (Reads η) → OnSource hν hS hp P (Refined η)) :
    Sourced hν hS hp P η :=
  Tip.sourced_of_prices hν hS hp hw hη hn ha (Level.Near.onSource hν hS hp P)
    (Strong.small_pole hν hS hp hw hη) (actual hν hS hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
