module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Direction
import Mathlib.Tactic.Ring

/-! The two frame rotations and the exponentiated rapidity act
exactly by the light-coordinate map of the angular window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open UniqueCFT.Geometry.Wedge (Point ofSpaceTime boost)
open UniqueCFT.Geometry.Pulse (plane time position)
open UniqueCFT.Cap (rotate)
open Rigid.Special.Axis.Dilation (rotate_apply)
open Twist.Fan (point real imag)
open Real (sin cos)
open scoped Real ComplexConjugate

open Twist

theorem exponential (s t r b : ℝ) : boost (Real.exp s) (ofSpaceTime t r b) =
    ofSpaceTime (Real.cosh s*t+Real.sinh s*r) (Real.cosh s*r+Real.sinh s*t) b := by
  ext <;> simp only [boost,ofSpaceTime,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,div_eq_mul_inv] <;>
    ring

theorem aligned {σ w : ℝ} (hs : |σ| = 1) (hw : 0 < w) (a : ℝ) (p : ℝ × ℂ) :
    rotate (π/2) (boost (Real.exp (σ*Real.log w)) (rotate (a-π/2) (event p.1 p.2))) =
      event (Sheet.boost σ w (point a) p).1 (Sheet.boost σ w (point a) p).2 := by
  rw [align,exponential,return_axes,Sheet.time hs hw]
  have he : (Sheet.boost σ w (point a) p).2 =
      ⟨Real.cosh (σ*Real.log w)*Sheet.axial (point a) p +
        Real.sinh (σ*Real.log w)*p.1,Sheet.cross (point a) p⟩ :=
    Complex.ext (Sheet.longitudinal hs hw _ _) (Sheet.boost_imag _ _ _ _)
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
