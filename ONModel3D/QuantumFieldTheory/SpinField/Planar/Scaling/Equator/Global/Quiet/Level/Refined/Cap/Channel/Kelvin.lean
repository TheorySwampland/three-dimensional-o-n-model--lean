module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Shape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Kelvin inversion of a punctured source and of its time double are simultaneous changes of one magnetic record. -/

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
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open Disk (centreTest centreTest_circle kelvin_pairs)
open Cayley (pole positive joint joint_center)

theorem kelvin_shape (e : Bool) (Δ : ℝ) {f : RealTest} (hf : UniqueCFT.Kelvin.Good f)
    (he : UniqueCFT.Kelvin.Good (shape e f)) :
    kelvin Δ (shape e f) = shape e (kelvin Δ f) := by
  cases e
  · rfl
  refine SchwartzMap.ext fun x => ?_
  rw [kelvin_acts Δ _ he,source,source,kelvin_acts Δ _ hf,kelvin_acts Δ _ hf,mul_add]
  have hi : UniqueCFT.Kelvin.inv ((coordinateFieldMirror 0).reflect x) = (coordinateFieldMirror 0).reflect (UniqueCFT.Kelvin.inv x) := by
    change (radius ((coordinateFieldMirror 0).reflect x)^2)⁻¹ • (coordinateFieldMirror 0).reflect x = (coordinateFieldMirror 0).reflect ((radius x^2)⁻¹ • x)
    rw [map_smul,radius_mirror]
  change radius x ^ (2 * Δ - 6) * f (UniqueCFT.Kelvin.inv x) +
    radius x ^ (2 * Δ - 6) * f ((coordinateFieldMirror 0).reflect (UniqueCFT.Kelvin.inv x)) =
    radius x ^ (2 * Δ - 6) * f (UniqueCFT.Kelvin.inv x) +
    radius ((coordinateFieldMirror 0).reflect x) ^ (2 * Δ - 6) * f (UniqueCFT.Kelvin.inv ((coordinateFieldMirror 0).reflect x))
  rw [hi,radius_mirror]

theorem radial_shape (d : Scalar.Law Q c Δ) (e : Bool) (a : Test Q c) :
    kelvin Δ (shape e a.f) = shape e (radial d a).f := by
  have hu (f : RealTest) : centreTest Δ 0 one_pos f = f := by
    refine SchwartzMap.ext fun x => ?_
    rw [Disk.centreTest_apply,one_rpow,inv_one,one_mul,one_smul,Cayley.origin,add_zero]
  rw [kelvin_shape (f := a.f) e Δ (good false a) (good e a)]
  have he := centreTest_circle Δ 0 one_pos a.f
  rw [hu,hu] at he
  exact congrArg (shape e) he.symm

theorem transport (d : Scalar.Law Q c Δ) (e : Bool) (a : Test Q c) :
    centreTest Δ pole positive (shape e (transform d a).f) =
      kelvin Δ (centreTest Δ pole positive (shape e a.f)) := by
  have hh : UniqueCFT.Kelvin.Good (shape e (centreTest Δ pole positive a.f)) := by
    rw [← tilt_plane]
    exact centered e a Δ pole positive
  rw [tilt_plane,tilt_plane,kelvin_shape _ _ (Disk.centreTest_good Δ pole positive a.inside) hh]
  exact congrArg (shape e) (centreTest_circle Δ pole positive a.f)

theorem joint_transform (d : Scalar.Law Q c Δ) (e h : Bool) (a b : Test Q c)
    (F : ℝ → ℝ → ℂ) (hf : Measurable (Function.uncurry F)) :
    Cayley.joint Q c F (shape e (transform d a).f) (shape h (transform d b).f) =
      Cayley.joint Q c F (shape e a.f) (shape h b.f) := by
  rw [← joint_center d F pole positive,← joint_center d F pole positive (shape e a.f)
    (shape h b.f),transport,transport]
  have he := kelvin_pairs d.conformal d.plane (fun _ : Fin 2 => 0)
    ![centreTest Δ pole positive (shape e a.f),centreTest Δ pole positive (shape h b.f)]
    (by
      intro i
      fin_cases i
      · exact centered e a Δ pole positive
      exact centered h b Δ pole positive)
    (fun t => F (c*t 0) (c*t 1))
    (hf.comp (show Measurable (fun t : Fin 2 → ℝ => (c*t 0,c*t 1)) by fun_prop))
  exact he.integral.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
