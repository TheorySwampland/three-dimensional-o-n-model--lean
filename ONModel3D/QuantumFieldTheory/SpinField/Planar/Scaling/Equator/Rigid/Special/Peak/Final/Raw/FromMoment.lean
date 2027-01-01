module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Physical

/-! The full and shortened lattice moments suffice for the
curvature estimate. All mixed derivative bounds are consequences. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene

open Critical NonGaussian Stress.Fixed

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

theorem raw_of_moments (s : Scene hν hS hp) (h : Moment.WeightedAt s)
    (h' : Moment.TrimmedAt s) : s.Uniform s.RawBound :=
  Raw.Low.uniform (Moment.mixedAt s h) (Moment.short s) (Moment.trimControl s h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene
