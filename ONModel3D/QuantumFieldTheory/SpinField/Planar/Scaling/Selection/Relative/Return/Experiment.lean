module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Experiment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Source

/-! A single free state provides the required saving in every
direction of the packet. The experiment keeps its actual law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical NonGaussian Reference MvPowerSeries
open Annulus.Symmetry (fixedEigen)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Setup v r)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem experiment
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) :
    let b := s.orthonormalBasis.toBasis
    let P := Center.Test.words v.estimates s.dynamics.Q
    ∃ (D : Detector A (fixedEigen v.system v.orthogonal 3)) (t : Fin r → ℝ)
      (f : Fin r → MvPowerSeries (Fin r) ℝ),
      (∀ i, constantCoeff (f i) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (f i) = if i = j then 1 else 0) ∧
      (∀ i, subst f (column b D _ P i - C (t i)) = X i) ∧
      (∀ i, subst (fun j => column b D _ P j - C (t j)) (f i) = X i) ∧
      Nonempty (Experiment v.K b D (subst f ∘ P) v.q) ∧
      (∀ i, column b D _ (subst f ∘ P) i = C (t i) + X i) ∧
      force v.K b D (subst f ∘ P) = subst f ∘ force v.K b D P ∧
      ∀ i, step (force v.K b D (subst f ∘ P)) i =
        subst f (subst (step s.dynamics.F) (column b D _ P i - C (t i))) := by
  obtain ⟨⟨a,w,ha,hlim⟩,hn⟩ := Plane.source v.system hν hS hp hQ
  apply s.experiment_of_saving hν hS hp hQ he
  intro u
  exact Plane.Vertex.saving v (Plane.Vertex.joint v.system hν hS hp hQ)
    hν hS hp hQ ha hlim hn (s.state_mode u) (Plane.Vertex.lowest s u) (s.symmetric u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
