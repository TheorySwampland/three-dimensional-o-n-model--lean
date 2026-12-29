module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Identity

/-! The same unaveraged posterior supplies both the invariant
columns and the measured period. No choice of an additional
spectral projection enters the stationary test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Neutral

open Critical NonGaussian Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Packet.Field

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (w : Neutral s)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "δ₀" => packetGradient (v := v) 0

theorem gradient
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (j : Fin r) (g : Dual ℝ (LocalTest.regular v.fixed)) :
    a.eval M (evaluate (g.comp δ₀) (packetTangent s j)) =
      a.eval M (evaluate (g.comp δ₀) (w.column j)) :=
  (w.identify a M hν hS hp hQ he (fun i => packet_stationary_tangent s a M i 0)).1 j g

theorem period
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v) :
    a.marker M * Separated.differential a.drift M =
      a.measured M w.increment * a.marker M :=
  a.marker_step M w.increment
    (w.identify a M hν hS hp hQ he (fun i => packet_stationary_tangent s a M i 0)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Neutral
end
