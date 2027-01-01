module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conservation turns the time component into a second disk flux.
Its sign is opposite to both spatial signs. -/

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

theorem time_zero_integral (hT : T.Shear) (h : Clear R w D) (hD : 0 < D) :
    (∫ z in ball 0 D, residual T l R D w 0 z) = 0 := by
  let F := test T.system.geometry.conformal T.first.val l h
  let G := test T.system.geometry.conformal T.second.val l h
  have he := Integral.time hD F G
  refine Eq.trans ?_ ((congrArg ((-(π/D)*R.val⁻¹/2) * ·) he).trans (mul_zero _))
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have hx := h z (ball_subset_closedBall hz)
  have ht : translationDerivative H (position R w z) 0 =
      -(translationDerivative (value T.first.val l) (position R w z) 1 +
        translationDerivative (value T.second.val l) (position R w z) 2)/2 := by
    linarith only [divergence T l hT hx]
  rw [residual,time T l hx (time_zero R z),real_part,imaginary_part,offset_radius,ht,
    weight,sub_zero,coefficient,ite_eq_left rfl]
  simp only [F,G,test,Function.comp_apply,div_eq_mul_inv]
  ring

theorem cancel (hT : T.Shear) (h : Clear R w D) (hD : 0 < D) (i : Fin 3) :
    (∫ z in ball 0 D, residual T l R D w i z) = 0 := by
  fin_cases i
  · exact time_zero_integral T l hT h hD
  · exact space_one T l h hD
  exact space_two T l h hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
