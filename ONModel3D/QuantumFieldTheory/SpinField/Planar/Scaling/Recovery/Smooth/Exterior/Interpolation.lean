module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Fourth

/-! Fourth-moment exterior prediction on an individual cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical MeasureTheory ProbabilityTheory

variable {μ : FieldLaw 2} {X Y : Field 2 → ℝ} {C r s : ℝ}

theorem Second.fourth (h : Second μ C) (hr : 0 < r) (hs : 2*r ≤ s)
    (hX : Measurable[information (core r)] X) (hY : Measurable[information (outside s)] Y)
    (hx : MemLp X 4 μ.toMeasure) (hy : MemLp Y 2 μ.toMeasure) :
    covariance X Y μ.toMeasure ^ 4 ≤ C * Real.sqrt (r / s) *
      (∫ ω, X ω ^ 4 ∂μ.toMeasure) * (∫ ω, Y ω ^ 2 ∂μ.toMeasure)^2 := by
  have hu := fourth_of_unit (information_le _) hX hx hy (fun f hf hb =>
    h r s hr hs f Y 1 hf hY (.of_forall hb) hy)
  exact hu.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
