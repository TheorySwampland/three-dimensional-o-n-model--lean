module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound

/-! Changing a magnetic unit before applying the same-color Wick
comparison. This applies to limits of heated and critical laws alike. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open NonGaussian.Pairing MeasureTheory

theorem rescale_bound {Q : FieldLaw 2} (h : WordBound Q) {c : ℝ} (hc : 0 ≤ c) :
    WordBound (Q.map fun ω => c • ω) :=
  Compact.rescale_bound h hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
