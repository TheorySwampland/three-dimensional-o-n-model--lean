module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line.Chord
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use two rational circles orthogonal to a prescribed disk. The second passes through the pole of the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor)
open Stress (reflection)
open Stress.Geometry (interaction_radius radius_sq reflection_apply reflection_symm reflection_orthogonal)
open scoped Matrix

variable {w p q n : ℂ} {r t b a : ℝ} {x : Point 2}

def first (w n : ℂ) (b : ℝ) := w+(5/4*b) • n
def second (w n : ℂ) (b : ℝ) := w+(41/40*b) • n
def major (b : ℝ) := 3/4*b
def minor (b : ℝ) := 9/40*b
def matrix (n : ℂ) := reflection (planeLift n)

theorem left (hb : 0 < b) : 0 < major b := by unfold major; positivity

theorem right (hb : 0 < b) : 0 < minor b := by unfold minor; positivity

theorem first_meet (hn : ‖n‖ = 1) (w : ℂ) (b : ℝ) :
    major b ^ 2 + b^2 = ‖first w n b-w‖^2 := by
  rw [first,major,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem second_meet (hn : ‖n‖ = 1) (w : ℂ) (b : ℝ) :
    minor b ^ 2 + b^2 = ‖second w n b-w‖^2 := by
  rw [second,minor,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem cross (hn : ‖n‖ = 1) (w : ℂ) (b : ℝ) :
    ‖second w n b-first w n b‖^2 = minor b ^ 2 := by
  rw [second,first,minor,add_sub_add_left_eq_sub,← sub_smul,norm_smul,hn,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring

theorem lift (w n : ℂ) (r : ℝ) :
    planeLift (w+r • n) = planeLift w+r • planeLift n := by
  ext j
  fin_cases j <;> simp [planeLift]

theorem difference (w n : ℂ) (b : ℝ) :
    planeLift (second w n b) - planeLift (first w n b) = (-minor b) • planeLift n := by
  rw [second,first,minor,lift,lift,add_sub_add_left_eq_sub,← sub_smul]
  congr 1
  ring

theorem dot (hn : ‖n‖ = 1) : planeLift n ⬝ᵥ planeLift n = 1 := by
  rw [← radius_sq,← interaction_radius,Disk.plane_radius,hn,one_pow]

theorem orthogonal (hn : ‖n‖ = 1) : (matrix n)ᵀ * matrix n = 1 := by
  apply reflection_orthogonal
  intro he
  have hh := dot hn
  rw [he,zero_dotProduct] at hh
  exact zero_ne_one hh

theorem symm (n : ℂ) : (matrix n)ᵀ = matrix n := reflection_symm _

theorem reflected (hn : ‖n‖ = 1) (x : Point 2) :
    (matrix n)ᵀ *ᵥ x = x - (2 * (x ⬝ᵥ planeLift n)) • planeLift n := by
  rw [symm,matrix,reflection_apply,← interaction_radius,Disk.plane_radius,hn,one_pow,
    div_one,dotProduct_comm (planeLift n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line
end
