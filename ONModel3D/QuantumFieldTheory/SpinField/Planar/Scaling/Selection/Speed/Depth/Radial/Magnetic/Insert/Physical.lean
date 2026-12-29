module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Response

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

variable (w : Neutral s) {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)

include hν hS hp hQ he

theorem variation : differentiates s a (response s w) :=
  fun _ _ hn ψ x => response_euler s a hn ψ w hν hS hp hQ he x

theorem actual_equation :
    Equation.OnQuotients (observe s a (direction s a (response s w))) a.drift
      (reading s a ∘ follow (direction s a (response s w))) :=
  quotients s a _ fun _ _ hn ψ x =>
    directional s a (variation s a w hν hS hp hQ he) hn ψ x

theorem marker (M : ℕ) :
    a.marker M * Separated.differential a.drift M =
      a.measured M w.increment * a.marker M :=
  a.marker_step M w.increment
    (w.identify a M hν hS hp hQ he
      (fun j g => packet_stationary_tangent s a M j 0 g)).2

/-- The finite period experiment uses the ordinary identity Gram
matrix. Reciprocity and symmetry are required only on the given
separated quotient. -/
theorem physical (M : ℕ)
    {H : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M)}
    (hH : Hᵀ = H) (hU : H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H)
    (hbase : H.map (Separated.residue a.experiment.zero) = 1) :
    Nonempty (Period.Test a.drift (mark s a (response s w) w.increment)
      a.experiment.zero (1 : Matrix (Fin r) (Fin r) ℝ) M) := by
  have hb : H.map (Period.Metric.zeroMap a.experiment.zero) = 1 := hbase
  rw [← hb]
  exact ⟨periodTest s a w.increment (variation s a w hν hS hp hQ he) M
    (marker s a w hν hS hp hQ he M) hH hU⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
