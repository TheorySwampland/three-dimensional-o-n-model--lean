module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Projection

/-! Reciprocity of the measured return map for the physical letter channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical NonGaussian Reference
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {m r : ℕ}

/-- A symmetric form with identity residue intertwines the neutral transfer and
its transpose in every stationary quotient. -/
theorem reciprocal
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    {v : Model Q Δ m A} {s : Setup v r} (hi : Low.Inner v) (he : Low.Outer v) (ha : Smooth.Available s)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (w : Letter.Period.Neutral s) (M : ℕ) :
    ∃ H : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M), Hᵀ = H ∧
      H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H ∧
      H.map (Letter.Period.Separated.residue a.experiment.zero) = 1 := by
  obtain ⟨z,⟨p⟩⟩ := resolution s he hi 3 le_rfl
  have hJ := Plane.Vertex.joint v.system hν hS hf hQ
  exact reciprocal_of_zero a M p w ha hν hS hf hQ
    (fun N ψ => Response.conformal_zero a N p w ha hJ ψ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
