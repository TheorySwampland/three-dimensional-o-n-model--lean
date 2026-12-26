module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

/-! Failure of the power bound selects a non-Gaussian returning
sample with a strictly positive charge-two reading. The same sample
admits the lowering and two-window argument, so this is impossible. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian

theorem power {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) : PowerBound ν := by
  by_contra h
  obtain ⟨_,_,_,_,_,hs,hb,hp⟩ := Price.exists_bounded hν h
  exact hp.ne' (hs.zero_two hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
