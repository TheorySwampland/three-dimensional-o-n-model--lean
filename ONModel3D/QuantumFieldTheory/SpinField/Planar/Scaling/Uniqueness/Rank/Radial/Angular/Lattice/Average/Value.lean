module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Move

/-! # Continuity of the two continuum factors of a packet -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory Critical.Interaction
open Thermal.Dose.Leg (Geometry)

variable {X : Type} [TopologicalSpace X] {α Δ : ℝ} {K : Kernel 2}

theorem Track.continuous_value (A : Track α X) (g : Geometry K Δ) :
    Continuous (fun x => (A.sheet x).value K Δ) :=
  continuous_iff_continuousAt.mpr fun x =>
    value_limit g A.q A.good (A.good x) (A.continuous.tendsto x)

theorem Packet.continuous_atPoint [MeasurableSpace X] {μ : Measure X} (P : Packet α μ)
    (g : Geometry K Δ) : Continuous (P.atPoint K Δ) := by
  apply P.continuous.smul
  exact continuous_iff_continuousAt.mpr fun x =>
    Double.simple_limit ((P.left.continuous_value g).tendsto x)
      ((P.right.continuous_value g).tendsto x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
