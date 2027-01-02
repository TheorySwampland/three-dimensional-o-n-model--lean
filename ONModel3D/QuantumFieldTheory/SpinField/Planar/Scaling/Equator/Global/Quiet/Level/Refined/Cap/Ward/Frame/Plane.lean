module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Place
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! All recenterings use the same plane chart. Orthogonal inversions
of a physical disk then reduce to inversions of the unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}
open Pose (near)
open Planar.Recovery.Plane.Footprint (planeLift)
variable {w z : ℂ}

theorem near_value (d : Scalar.Law Q c Δ) (w : ℂ) (ha : 0 < a) (f : Test Q c) :
    Local Δ (planeLift w) a f (near d w ha f) := by
  intro x
  rw [Port.coordinates,Disk.centreTest_apply,← rpow_neg ha.le,neg_sub]

theorem near_injective (d : Scalar.Law Q c Δ) (w : ℂ) (ha : 0 < a) :
    Function.Injective (near d w ha) := by
  intro f g h
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  have he := congrArg (fun z : Test Q c => z.f (a⁻¹ • (x-planeLift w))) h
  rw [near_value,near_value,smul_inv_smul₀ ha.ne',sub_add_cancel] at he
  exact mul_left_cancel₀ (rpow_pos_of_pos ha _).ne' he

theorem near_near (d : Scalar.Law Q c Δ) (w z : ℂ) (ha : 0 < a) (hb : 0 < b)
    (f : Test Q c) :
    near d z hb (near d w ha f) = near d (w+a • z) (mul_pos ha hb) f := by
  have he : planeLift (w+a • z) = planeLift w + a • planeLift z := by
    ext i
    fin_cases i <;> simp [planeLift]
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [near_value,near_value,near_value,he,mul_rpow ha.le hb.le,smul_add,smul_smul,
    add_assoc,add_comm (a • planeLift z),← mul_assoc,mul_comm (b^(3-Δ))]

theorem near_circle (d : Scalar.Law Q c Δ) (w z : ℂ) (ha : 0 < a) (hb : 0 < b)
    (f : Test Q c) :
    near d w ha (f.circle d (w+a • z) (mul_pos ha hb)) = (near d w ha f).circle d z hb := by
  apply near_injective d z hb
  rw [near_near,Port.centre_near,Port.centre_near,near_near]

theorem near_scale (d : Scalar.Law Q c Δ) (w : ℂ) (ha : 0 < a) (hb : 0 < b)
    (f : Test Q c) :
    (near d w ha f).resize d.scales hb = near d w (mul_pos ha hb) f :=
  Cayley.resize_twice d _ ha hb

theorem near_multiply (d : Scalar.Law Q c Δ) (w : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (he : a*b = r) (f : Test Q c) :
    (near d w ha f).resize d.scales hb = near d w hr f := by
  subst r
  exact near_scale d _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
