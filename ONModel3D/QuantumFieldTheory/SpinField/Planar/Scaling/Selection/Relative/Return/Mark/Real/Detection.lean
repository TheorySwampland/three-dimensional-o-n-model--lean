module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Transfer

/-! The gradient reads the center directions injectively in the
original low packet, already at its root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical NonGaussian
open Meet.Restart.Layer (gradient)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Setup v r)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem direction_eq_zero_of_root_gradient (u : Fin r → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hu : Period.packetGradient (v := v) 0 (∑ i, u i • s.dynamics.basis i) = 0) :
    u = 0 := by
  have hg : gradient v.homogeneous v.estimates 0 (s.potential u) = 0 := by
    rw [s.potential_eq u]
    exact hu
  obtain ⟨⟨a,w,ha,hlim⟩,hn⟩ := Plane.source v.system hν hS hp hQ
  let J := Plane.Vertex.joint v.system hν hS hp hQ
  exact Plane.Vertex.detected_of_saving J s u hν hS hp hQ he
    (Plane.Vertex.saving v J hν hS hp hQ ha hlim hn (s.state_mode u)
      (Plane.Vertex.lowest s u) (s.symmetric u)) (s.silent_of_root_gradient_eq_zero u hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
