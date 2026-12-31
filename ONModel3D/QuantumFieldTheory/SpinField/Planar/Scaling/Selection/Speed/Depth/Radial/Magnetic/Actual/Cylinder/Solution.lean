module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Result

/-! The moving recursions give the two fixed formal identities.
On the law side equality on panels suffices by continuity. -/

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

open Reference.Action Reference.Action.Series
open LocalTest (Predicts weight_box)
open Meet.Reading (cubes)

namespace Profile

variable (z : Profile w) (b : ∀ j, Bridge v U (w.base j) (w.next j) ν η)
    (ht : Station v T)
    (hT : ∀ x hx, Predicts (weight_box v.estimates x hx) cubes.box (T x))

include b ht hT

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem solution : Axis.Solution v T z.H z.G := by
  have hp : Letter.Center.Test.Predicts v.estimates T := fun x hx => (hT x hx).approaches
  refine ⟨hp,z.origin,z.initial,z.unit,?_,?_,z.bounded,z.priced⟩
  · intro j
    apply Series.ext
    intro d
    by_cases hd : d = 0
    · subst d
      exact z.initial_forward T j
    obtain ⟨n,rfl⟩ := positive hd
    rw [h_coeff,Interpolation.forward v T hT (z.H j) (fun n => z.h n j) (z.origin j)
      (z.h_coeff j) n]
    exact z.forward j (b j) ht n
  intro j
  apply Series.ext
  intro d
  by_cases hd : d = 0
  · subst d
    exact z.initial_backward hp j
  refine tested (z.law_control j d) (z.prior_control hp j d) ?_
  obtain ⟨n,rfl⟩ := positive hd
  intro r f
  rw [g_coeff,Interpolation.backward v T hT (z.H j) (fun n => z.h n j) (z.origin j)
    (z.h_coeff j) (z.G (j+1)) (fun n => z.g n (j+1)) (z.initial (j+1)) (z.g_coeff (j+1)) n]
  exact z.backward j (b j) ht n r f

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
