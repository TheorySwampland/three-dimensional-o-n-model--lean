module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A differentiable test on the physical time-zero disk obtained by
moving the observation inside a fixed enclosing sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis inversion ScalarStressKernel)
open Stress.Insertion.Radial
open Stress.Geometry (radius_pos)
open Filter
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {n : ℕ}
    {w x : Config 2 n} {v : Space G Δ}

open Critical (Spacing)
open Planar.Recovery.Plane.Footprint (planeLift)
open Metric
open scoped ContDiff

variable {D : ℝ} {R : Spacing}

def test (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    (l : Fin n → Fin 2) (h : Clear R w D) : Integral.Test D where
  val := value v l ∘ position R w
  dx z := R.val⁻¹ * translationDerivative (value v l) (position R w z) 1
  dy z := R.val⁻¹ * translationDerivative (value v l) (position R w z) 2
  cont z hz := ((differentiable hc v l (h z hz)).continuousAt.comp
    (position_continuous R w).continuousAt).continuousWithinAt
  cont_x := slope_cont h (fun _ => smooth hc v l) 1
  cont_y := slope_cont h (fun _ => smooth hc v l) 2
  slope_x := slope h (fun _ => differentiable hc v l) 1 1 (by
    intro z t
    funext i
    fin_cases i <;> simp [axis,planeLift])
  slope_y := slope h (fun _ => differentiable hc v l) Complex.I 2 (by
    intro z t
    funext i
    fin_cases i <;> simp [axis,planeLift])

theorem offset_radius (R : Spacing) (z : ℂ) :
    radius (R.val⁻¹ • planeLift z)^2 = R.val⁻¹^2 * ‖z‖^2 := by
  rw [Stress.Geometry.radius_smul (inv_pos.mpr R.property).le,mul_pow,← Stress.Geometry.interaction_radius,Disk.plane_radius]

theorem time_zero (R : Spacing) (z : ℂ) : (R.val⁻¹ • planeLift z) 0 = 0 := by
  simp [planeLift]

theorem real_part (R : Spacing) (z : ℂ) : (R.val⁻¹ • planeLift z) 1 = R.val⁻¹ * z.re := rfl

theorem imaginary_part (R : Spacing) (z : ℂ) : (R.val⁻¹ • planeLift z) 2 = R.val⁻¹ * z.im := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
