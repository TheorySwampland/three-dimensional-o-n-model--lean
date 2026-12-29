module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm

/-! Magnetic scalar readings are represented by strong real (L^2) limits
along the full index ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory
open Plane.Bridge (Config)
open scoped Topology

def Scalar {Ξ ι : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (j : ι → ℕ) (V : Ultrafilter ι)
    (f : ι → Config → ℝ) : Prop :=
  ∃ x : Lp ℝ 2 μ.toMeasure,
    Tendsto (fun p => ∫ ξ, (f p (π (j p) ξ) - x (g ξ))^2 ∂ρ) V (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
