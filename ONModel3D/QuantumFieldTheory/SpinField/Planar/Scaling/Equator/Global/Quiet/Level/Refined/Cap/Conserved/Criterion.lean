module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Criterion

/-! Discharge the higher-spin clause in the row comparison on the actual one-colour core at a selected cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open Critical NonGaussian
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ c : ℝ}

theorem criterion_higher (s : Radial.System Q Δ) (j : Vertex.Joint Q) (a : Scalar.Law Q c Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∀ (d : ℝ) (m : ℕ), 3 ≤ m → d = (m:ℝ)+1 →
      ∀ v ∈ Ward.Spin.allowed s (Mode.core s c) d, ‖v‖ ≤ 1 →
        Ward.Compare.Label s m v → v = 0 := by
  intro d m hm hd v hv _ he
  have hU := (Visibility.core s j a hν hS hp hQ).le
  exact ((strict s hν hS hp hQ hU hm hv he).ne hd.symm).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
