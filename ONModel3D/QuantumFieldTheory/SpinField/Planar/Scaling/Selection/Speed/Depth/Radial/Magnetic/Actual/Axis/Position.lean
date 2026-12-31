module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Law

/-! Read every stationary pattern in the original alphabet. The
detector at time zero fixes the input to the stationary center graph. -/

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


theorem word (ha : ∀ i, constantCoeff (a i) = 0) (t : Letter.Pattern A) :
    Center.Test.words v.estimates (law s a) t =
      subst a (Center.Test.words v.estimates s.dynamics.Q t) := by
  rw [Center.Test.words,Center.Test.words,Center.reading_embed,Center.reading_embed,
    law,evaluate_pull ha]

open Letter.Period (StationaryCoordinates)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : Basis (Fin r) ℝ V}
    (w : StationaryCoordinates v.K b (Center.Test.words v.estimates s.dynamics.Q)
      v.q s.dynamics.F)
    {y : Fin r → ℝ} (hy : Calibrated v b w.detector G y)

include hν hS hp hQ he h hy

theorem position : coordinates s H 0 = subst (line y) ∘ w.inverse := by
  have hx : Center.Test.words v.estimates (G 0) =
      subst (coordinates s H 0) ∘ Center.Test.words v.estimates s.dynamics.Q := by
    rw [identify_law s hν hS hp hQ he h]
    exact funext (word s (coordinate_zero s h 0))
  apply detector w (coordinate_zero s h 0)
  rw [← hx]
  exact hy

theorem chart (t : Letter.Pattern A) (n : ℕ) :
    coeff (Finsupp.single () n) (Center.Test.words v.estimates (G 0) t) =
      Chart.direction (subst w.inverse (Center.Test.words v.estimates s.dynamics.Q t)) n y := by
  rw [identify_law s hν hS hp hQ he h,word s (coordinate_zero s h 0),
    position s hν hS hp hQ he h w hy,← direction,subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero w.centered) (hasSubst_of_constantCoeff_zero (line_zero y))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
