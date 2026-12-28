module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Regular

/-! Compatibility with the integral of a window on the ordinary
separated chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

open Multiple.Expansion.Window (window)

theorem interior_of_valid (ha : a.valid) : Interior a :=
  ⟨ha.good, fun i y hy => (ha.inside i y hy).2⟩

theorem radial_eq (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (ha : a.valid) :
    radial K Δ a = window (magneticExtension K) Δ a.l a.f :=
  Packet.value_eq (Multiple.Expansion.Window.integrable hc a.l ha) (packet_measurable hc a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
