module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Integral.Divergence
import Mathlib.Tactic.Ring

/-! The two spatial terms of the primary disk integral are exact
planar divergences with a common scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open Critical Filter
open Equator.Rigid (normalizedKernel)
open QFTInfra.Foundation (Point Config radius)
open Planar.Recovery.Plane.Footprint (planeLift)
open Stress.Insertion.Radial (Good Primary Eigen Lowest K₀ Word raw lin_raw)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x w : Config 2 n}
    (T : Component Q Δ) (l : Fin n → Fin 2)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "H" => value T.vector l
open Metric Real MeasureTheory
variable {R : Spacing} {D : ℝ}

def coefficient (D : ℝ) (R : Spacing) (i : Fin 3) : ℝ :=
  (if i = 0 then -1 else 1) * (D/R.val)^2

def residual (R : Spacing) (D : ℝ) (w : Config 2 n) (i : Fin 3) (z : ℂ) :=
  weight 0 D z * (action Δ H (position R w z) (R.val⁻¹ • planeLift z) i -
    coefficient D R i * translationDerivative H (position R w z) i)

theorem space_one (h : Clear R w D) (hD : 0 < D) :
    (∫ z in ball 0 D, residual T l R D w 1 z) = 0 := by
  let F := test T.system.geometry.conformal T.vector l h
  have he := Integral.spatial hD F 1 0
  refine Eq.trans ?_ ((congrArg (π/D*R.val⁻¹ * ·) he).trans (mul_zero _))
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  rw [residual,horizontal T l (h z (ball_subset_closedBall hz)) (time_zero R z),
    real_part,imaginary_part,offset_radius,weight,sub_zero,coefficient,ite_eq_right (by decide)]
  simp only [F,test,Function.comp_apply,div_eq_mul_inv]
  ring

theorem space_two (h : Clear R w D) (hD : 0 < D) :
    (∫ z in ball 0 D, residual T l R D w 2 z) = 0 := by
  let F := test T.system.geometry.conformal T.vector l h
  have he := Integral.spatial hD F 0 1
  refine Eq.trans ?_ ((congrArg (π/D*R.val⁻¹ * ·) he).trans (mul_zero _))
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  rw [residual,vertical T l (h z (ball_subset_closedBall hz)) (time_zero R z),
    real_part,imaginary_part,offset_radius,weight,sub_zero,coefficient,ite_eq_right (by decide)]
  simp only [F,test,Function.comp_apply,div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
