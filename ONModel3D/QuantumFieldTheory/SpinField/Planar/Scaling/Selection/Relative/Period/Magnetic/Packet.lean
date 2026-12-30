module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Physical

/-! In the actual low packet the coordinate marker is the derivative
of the inverse detector. The ordinary inner product is unchanged by
the normalized magnetic frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Critical NonGaussian Reference
open Letter.Packet.Field
open Speed.Depth.Radial.Magnetic.Insert (marker)
open scoped Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (w : Neutral s) {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {y : Fin r → Fin r → List (Fin r) → ℂ} {M : ℕ}

set_option maxHeartbeats 420000 in
/-- Only the magnetic feedback and its directional readings depend
on the chosen network. Reciprocity and the differential of the
drift come from the same stationary packet for every such reading. -/
theorem packet_test
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (hG : ∃ H : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M),
      Hᵀ = H ∧ H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H ∧
      H.map (Separated.residue a.experiment.zero) = 1)
    (d : RowData a.drift M a.experiment.zero (a.marker M) (a.measured M w.increment) y) :
    Nonempty (Test a.drift (Canonical.register y) a.experiment.zero (Metric.setupGram s) M) := by
  rw [Metric.setupGram_eq_one]
  exact d.test (a.marker_normal M) (marker s a w hν hS hp hQ he M) hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
