module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Recovery

/-! Physical mixed response estimates on the full and shortened gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}


theorem mixedAt (s : Scene hν hS hp) (h : WeightedAt s) : MixedAt s :=
  Balance.mixed h (Parameter.rough s)

theorem short (s : Scene hν hS hp) : Short s :=
  Parameter.shortened s

theorem trimControl (s : Scene hν hS hp) (h : TrimmedAt s) : TrimControl s :=
  Parameter.recover s h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
