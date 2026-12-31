module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Update

/-! The inhomogeneous source at the middle time and at any fixed
integer translate. Both limits use the same interpolation weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Update.Power (Pair extract)
open Meet.Restart.Layer (average)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {T : Axis.Kernel v}
    {w : Data v D x U}


def Data.force (w : Data v D x U) (j : ℤ) (n i : ℕ) : Pair A (w.S i) :=
  Jet.source v.interior w.hκ (w.hq i) (w.Y i) (w.F i) n (index w.R j i)

namespace Profile

variable (z : Profile w)

def pathH (j : ℤ) (n : ℕ) (t : ℝ) : Axis.State v :=
  ∑ i : Fin n, t^(i.val+1) • z.h i.val j

def pathG (j : ℤ) (n : ℕ) (t : ℝ) : Module.Dual ℝ (regular v.fixed) :=
  ∑ i : Fin n, t^(i.val+1) • z.g i.val (j+1)

def forceH (T : Axis.Kernel v) (j : ℤ) (n : ℕ) : Axis.State v :=
  ∑ d ∈ range n, extract ((n+1)^2) (n+1) fun t =>
    v.U.C v.estimates (Cylinder.vector v T (z.pathH j n t) (d+1))

def forceG (T : Axis.Kernel v) (j : ℤ) (n : ℕ) : Module.Dual ℝ (regular v.fixed) :=
  ∑ d ∈ range n, extract ((n+1)^2) (n+1) fun t =>
    (z.pathG j n t).comp (operator v T (z.pathH j n t) (d+1)) +
      (average v.fixed).comp (operator v T (z.pathH j n t) (d+2))

theorem path_input (j : ℤ) (n : ℕ) (t : ℝ) :
    Input v U (w.base j) (w.next j)
      (fun i => Jet.curve (fun r => w.point j r i) n t) (z.pathH j n t) (z.pathG j n t) :=
  Input.sum univ (P := fun r : Fin n => fun i => t^(r.val+1) • w.point j r.val i)
    (X := fun r => t^(r.val+1) • z.h r.val j)
    (g := fun r => t^(r.val+1) • z.g r.val (j+1))
    fun r _ => (z.input j r.val).smul _

set_option maxHeartbeats 700000 in
theorem force_match (j : ℤ) (b : Bridge v U (w.base j) (w.next j) ν η)
    (ht : Station v T) (n : ℕ) :
    Match v U (w.next j) (w.force j n) (z.forceH T j n) (z.forceG T j n) := by
  unfold Data.force Jet.source forceH forceG
  refine Match.sum (range n) ?_
  intro d _
  exact Match.extract (fun t => (z.path_input j n t).update b ht w.panel (d+1))
    ((n+1)^2) (n+1)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
