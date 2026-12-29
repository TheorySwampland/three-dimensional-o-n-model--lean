module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

/-! Late returns on a thermal plateau. The mark following the prefix
sees the original graph and both tests use its endpoint normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ}

theorem late (hb : Bounds) (h : Plateau γ u H) (hH : 0 < H)
    (V : Record.Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L) :
    Late (row h) V u :=
  Delay.late hb h hH hm (Trace.previous h (Trace.narrow (Trace.rates hb V)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
