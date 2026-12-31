module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Model

/-! Identify the limiting word coefficients by the same physical
stationary experiment used to read the detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Letter.Packet.Field.Low (Setup)
open Letter
open MvPowerSeries
variable {v} {r : ℕ} (s : Setup v r)
    {a : Fin r → MvPowerSeries Unit ℝ} {T : Kernel v}


open NonGaussian

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Letter.Packet.Field.Low.Outer v)
    {H : ℤ → Potential v} {G : ℤ → Law v} (h : Solution v T H G)

local notation "z" => coordinates s H


open Chain.Scale.Cap.Physical (Stationary)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem result (st : Stationary v)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (h : Solution v T H G)
    {y : Fin st.rank → ℝ}
    (hy : Calibrated v st.setup.orthonormalBasis.toBasis st.coordinates.detector G y)
    (t : Letter.Pattern A) (n : ℕ) :
    coeff (Finsupp.single () n) (Center.Test.words v.estimates (G 0) t) =
      Chart.direction (subst st.coordinates.inverse
        (Center.Test.words v.estimates st.setup.dynamics.Q t)) n y :=
  chart st.setup hν hS hp hQ st.outer h st.coordinates hy t n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
