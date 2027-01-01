module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Endpoint

/-! The physical magnetic readout has a common fixed-angle limit and a superlinear seam estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

def General (s : Scene hν hS hp) :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ),
    let H := fun L R j => value s r L R j 0
    s.Fixed H ∧ s.Covered γ C H ∧
      s.Late (fun z => ∀ a ∈ Peak.Exchange.band (γ*s.depth z.L z.R z.j),
        |value s r z.L z.R z.j 1 a - H z.L z.R (z.j+1) a| ≤
          C * exp (-(2*(γ*s.depth z.L z.R z.j))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole
end
