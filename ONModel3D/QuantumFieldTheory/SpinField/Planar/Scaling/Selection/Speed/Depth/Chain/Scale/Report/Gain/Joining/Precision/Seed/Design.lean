module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Specify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Smooth

/-! The rank of a stationary packet is determined, but its basis
matters. Keep the equality of frames with the actual observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Reference
open Letter Letter.Packet.Field Letter.Period
open Annulus.Symmetry (fixedEigen)
open Selection.Return.Local.Smooth (Available)
open Equator.Law (dimension)
open Radial.Magnetic
open scoped Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {B : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3)}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem Stationary.rank_eq (s : Stationary v)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3)) :
    s.rank = r := by
  rw [← s.setup.finrank_eq,Module.finrank_eq_card_basis y.toBasis,Fintype.card_fin]

structure Design (v : Model Q Δ m A)
    (B : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3)) where
  setup : Low.Setup v r
  chosen : setup.orthonormalBasis = B
  coordinates : StationaryCoordinates v.K setup.orthonormalBasis.toBasis
    (Center.Test.words v.estimates setup.dynamics.Q) v.q setup.dynamics.F
  direction : Neutral setup
  available : Available setup
  reciprocal : ∀ M, ∃ H : Matrix (Fin r) (Fin r) (Separated.Quotient coordinates.drift M),
    Hᵀ = H ∧ H * coordinates.measured M direction.increment =
      (coordinates.measured M direction.increment)ᵀ * H ∧
    H.map (Separated.residue coordinates.experiment.zero) = 1
  tests : ∀ M : ℕ, Nonempty (Period.Test coordinates.drift
    (Insert.mark setup coordinates (Insert.response setup direction) direction.increment)
    coordinates.experiment.zero (1 : Matrix (Fin r) (Fin r) ℝ) M)

def Design.packet (z : Design v B) (hi : Low.Inner v) (he : Low.Outer v) :
    Stationary v := ⟨hi,he,r,z.setup,z.coordinates,z.direction,z.reciprocal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
