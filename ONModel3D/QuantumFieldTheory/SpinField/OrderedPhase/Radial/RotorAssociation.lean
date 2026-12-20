module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! Ginibre association of cosine readings for the conditional rotors in
embedding/association/longitudinal.md, lines 33–38 and continuity/small.md,
lines 68–70 and 87–92. The charges can overlap or coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open StatisticalMechanics.PhaseDiagram

theorem rotor_association {V E : Type} [Fintype V] [Fintype E] {A : E → ℝ}
    (q : E → XY.Charge V) (hA : ∀ e, 0 ≤ A e) (p r : XY.Charge V) :
    XY.angleAverage q A 1 (XY.realTest p 1) * XY.angleAverage q A 1 (XY.realTest r 1) ≤
      XY.angleAverage q A 1 (fun z => XY.realTest p 1 z * XY.realTest r 1 z) := by
  have h := XY.Current.fourier_product_lower q hA p r
  rw [mul_comm, XY.fourier_eq, XY.fourier_eq] at h
  simpa only [XY.Current.cosineProduct, XY.realTest, ContinuousMap.coe_mk, mul_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
