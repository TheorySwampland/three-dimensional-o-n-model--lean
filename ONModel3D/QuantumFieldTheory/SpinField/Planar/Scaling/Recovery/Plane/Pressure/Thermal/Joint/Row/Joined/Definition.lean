module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble

/-! The joined layer with one family of spatial legs left open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical

variable {K Z : Type} [Fintype K] [Fintype Z]

def opened (n : ℕ) (f : Fin 2 → Z → Z) (L R : K → Z)
    (p : (K → Angular.Bits n) × (K → Angular.Bits n)) :
    Matrix (Z → Angular.Bits n) (Z → Angular.Bits n) ℝ :=
  Matrix.of fun i j => ∑ x : Z → Angular.Bits n,
    ((Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
      (Kernel.half betaChi (Angular.canonical n) (f 0) (f 1) x)^2) /
      Kernel.vertical betaChi (Angular.canonical n) (x ∘ L) (x ∘ R) *
      (Layer.legs n (x ∘ L) p.1 * Layer.legs n (x ∘ R) p.2) *
      Layer.legs n x i * Layer.legs n x j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
