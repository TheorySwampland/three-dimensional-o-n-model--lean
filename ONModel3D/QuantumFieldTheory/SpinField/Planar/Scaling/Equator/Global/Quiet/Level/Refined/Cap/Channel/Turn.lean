module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Double
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A single quarter turn handles the exterior leg and the diagonal observation. For the diagonal the reflected source is added before the turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

theorem negative (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a)
    (hx : x ∈ tsupport ⇑(shape e (transform d a).f)) : x 2 < 0 := by
  rcases side e hx with h|h
  · exact Cayley.low d ha x h
  simpa [coordinateFieldMirror_reflect_apply] using Cayley.low d ha _ h

def turn (d : Scalar.Law Q c Δ) (e : Bool) {a : Test Q c} (ha : Far a) : Test Q c := by
  let g := shape e (transform d a).f
  have hc : HasCompactSupport (fun x => g (tiltMatrix (π/2) *ᵥ x)) :=
    (compact e (transform d a)).comp_homeomorph (tiltPoint (π/2))
  let r : RealTest := hc.toSchwartzMap
    ((g.smooth ⊤).comp (Matrix.mulVecLin (tiltMatrix (π/2))).toContinuousLinearMap.contDiff)
  have hw : Collision.Window r := ⟨hc,fun x => nonnegative e (transform d a) _⟩
  refine ⟨r,hc,hw.2,fun x hx => ?_,d.mem hw⟩
  have hm : tsupport ⇑r ⊆ tiltPoint (π/2) ⁻¹' tsupport ⇑g :=
    closure_minimal (fun _ h => subset_closure h) ((isClosed_tsupport _).preimage (tiltPoint _).continuous)
  have hi : (tiltMatrix (π/2) *ᵥ x) 2 < 0 := negative d e ha (hm hx)
  simpa [tiltMatrix_two] using hi

theorem turn_apply (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a) (x : Point 2) :
    (turn d e ha).f x = shape e (transform d a).f (tiltMatrix (π/2) *ᵥ x) := rfl

theorem doubled (d : Scalar.Law Q c Δ) (a : Test Q c) :
    shape true (transform d a).f = (transform d a).f + reflect 0 (transform d a).f := by
  refine SchwartzMap.ext fun x => ?_
  change _ = (transform d a).f x + (transform d a).f (point 0 x)
  rw [source,mirror]

theorem diagonal (d : Scalar.Law Q c Δ) (ha : Far a)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) :
    Quarter.turn d.tilts hr (Level.reading d.unit (transform d a).f) =
      Level.reading d.unit (turn d true ha).f := by
  change Lp.compMeasurePreserving _ (d.tilts (-(π/2)))
    (Level.reading d.unit (transform d a).f + Lp.compMeasurePreserving _ hr
      (Level.reading d.unit (transform d a).f)) = _
  rw [Origin.reflected d hr,← Condition.Laplace.reading_add,← doubled d a]
  exact Stack.reading_tilt d.unit (d.tilts (-(π/2))) fun x => by rw [neg_neg,turn_apply]

theorem flip (d : Scalar.Law Q c Δ) (e : Bool) (a : Test Q c) (x : Point 2) :
    shape e (transform d a).f (Cayley.flip x) =
      shape e (transform d (radial d a)).f x := by
  have he : (coordinateFieldMirror 0).reflect (Cayley.flip x) = Cayley.flip ((coordinateFieldMirror 0).reflect x) := by
    ext i
    fin_cases i <;> simp [coordinateFieldMirror_reflect_apply,Cayley.flip]
  cases e
  · exact Cayley.flip_value d a x
  rw [source,source,he,Cayley.flip_value,Cayley.flip_value]

theorem plain (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a) (w : Field 2) :
    Level.value c (turn d e ha).f w =
      Level.value c (shape e (transform d a).f) (tiltField (-(π/2)) w) := by
  change c * w (componentTest 0 (turn d e ha).f) =
    c * tiltField (-(π/2)) w (componentTest 0 (shape e (transform d a).f))
  refine congrArg (c * ·) ?_
  rw [tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun x => ?_)
  rw [tiltTest_apply,componentTest_apply,componentTest_apply,turn_apply,neg_neg]

theorem reflected (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a) (w : Field 2) :
    Level.value c (turn d e ha).f (zeroMirror w) =
      Level.value c (shape e (transform d (radial d a)).f) (tiltField (-(π/2)) w) := by
  change c * zeroMirror w (componentTest 0 (turn d e ha).f) =
    c * tiltField (-(π/2)) w (componentTest 0 (shape e (transform d (radial d a)).f))
  refine congrArg (c * ·) ?_
  refine (zeroMirror_component w 0 (turn d e ha).f).trans ?_
  rw [tiltField_apply]
  refine congrArg w (SchwartzMap.ext fun x => ?_)
  rw [tiltTest_apply]
  change (turn d e ha).f (point 0 x) • EuclideanSpace.single (0 : Fin 2) (1:ℝ) =
    shape e (transform d (radial d a)).f (tiltMatrix (- -(π/2)) *ᵥ x) •
      EuclideanSpace.single (0 : Fin 2) (1:ℝ)
  rw [turn_apply,neg_neg,Cayley.exchange,flip]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
