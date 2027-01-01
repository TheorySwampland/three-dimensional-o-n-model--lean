module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Result

/-! The unit estimates hold simultaneously on the original angular
families, including the visits used to remove each auxiliary cutoff. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Stress.Fixed

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

theorem weighted_at (s : Scene hν hS hp) : WeightedAt s :=
  Stamp.weighted_at (Stamp.uniform (stamped s))

theorem trimmed_at (s : Scene hν hS hp) : TrimmedAt s :=
  Stamp.trimmed_at (Stamp.uniform (stamped s))

theorem small_gate (s : Scene hν hS hp) : SmallGate s :=
  Stamp.small_gate (Stamp.uniform (stamped s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
