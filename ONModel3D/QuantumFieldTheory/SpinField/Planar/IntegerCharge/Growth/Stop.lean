module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Optimize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

/-! The two-scale stopping estimate of large-charge/foldcharge.md (2)
combined with the critical axial lower bound. It retains the charge-two
amplitude at the independent smaller radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem finite_stopping (hν : IsFreeBoundaryState betaChi ν) : FoldBound ν := by
  have hf := Scaling.Endpoint.faceBound_of_comparison hν Scaling.Endpoint.Fold.comparison
  exact Stop.of_estimates hν (Stop.split_of_cut hν hf (Stop.cut hν))
    (Stop.boundary hν) (Stop.interior hν)

theorem prefixGrowth_of_power (hν : IsFreeBoundaryState betaChi ν) :
    PowerBound ν → PrefixGrowth ν :=
  prefixGrowth_of_fold hν (finite_stopping hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
