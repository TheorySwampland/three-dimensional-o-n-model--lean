module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Visit

/-! Measure the seam error on the late part of every admissible scene. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Source.Lattice (Window)
open Source.Motion (shiftTime atPoint)
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point)
open Peak (Sample)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def General (s : Scene hν hS hp) : Prop :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    ∀ a ∈ Peak.Exchange.band (γ*M),
      |value s r z.L z.R z.j 1 a - value s r z.L z.R (z.j+1) 0 a| ≤ C * exp (-(2*(γ*M)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
