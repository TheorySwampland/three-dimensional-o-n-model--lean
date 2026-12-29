module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Experiment.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Detector

/-! The detected packet yields an experiment on its original alphabet
and stationary law. Its new coordinates are a formal change of
variables of the actual packet dynamics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical NonGaussian Reference MvPowerSeries
open Annulus.Symmetry (fixedEigen)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Setup v r)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem experiment_of_saving
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hE : ∀ u, Plane.Vertex.Saving (Plane.Vertex.joint v.system hν hS hp hQ) v
      (s.state u) (s.potential u)) :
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
  exact Center.detector s.orthonormalBasis.toBasis
    (Center.Test.marginal v.estimates s.dynamics.Q) v.fixed
    (Center.Test.origin v.estimates s.dynamics.law.initial) s.orbit
    s.dynamics.graph.zero s.dynamics.graph.flat (fun u hu =>
      Plane.Vertex.detected_of_saving (Plane.Vertex.joint v.system hν hS hp hQ)
        s u hν hS hp hQ he (hE u) hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
