module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Corollary

/-! The differentiated angular moments and the central gate
together supply the physical tests on every smaller neighborhood. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Critical NonGaussian Stress.Fixed
open Final (Scene)
open Final.Moment (MixedAt SmallGate)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

theorem tests (hm : MixedAt s) (hg : SmallGate s) : s.LocalTests := by
  obtain ⟨ht,ha⟩ := Final.Raw.comparison hm
  exact Compare.tests ha (Fixed.compact_sensor ht) (Fixed.Threshold.compact_gate hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
