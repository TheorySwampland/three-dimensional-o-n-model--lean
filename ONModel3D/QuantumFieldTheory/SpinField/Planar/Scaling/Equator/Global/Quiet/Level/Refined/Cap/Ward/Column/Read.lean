module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Column
import Mathlib.Tactic.Ring

/-! The primary readings of the integrated row are a common negative
multiple of the indicated energy-three component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Primary Eigen Lowest)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d D : ℝ} {r R : Spacing} {y z : ℂ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
variable (T : Component Q Δ)

theorem read (v : Primary K₁ Δ d) (z : ℂ) (hs : r.val + D ≤ R.val) :
    ⟪Port.column T z D r R,v.val⟫ = -mass z D R * ⟪T.vector,v.val⟫ := by
  have hp (y : ℂ) (hy : y ∈ ball z D) :
      r.val + radius (planeLift y-planeLift z) ≤ R.val := by
    have hh := Port.distance (planeLift y) z y
    rw [sub_self,show radius (0 : Point 2) = 0 by simp [radius],zero_add] at hh
    exact (add_le_add_right (hh.trans (mem_ball.mp hy).le) _).trans hs
  rw [Port.column,ContinuousLinearMap.adjoint_inner_left,Component.row,
    real_inner_comm,← integral_inner (T.row_integrable z D r)]
  calc
    _ = ∫ y in ball z D, weight z D y * -((R.val^3)⁻¹ * ⟪v.val,T.vector⟫) := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      rw [real_inner_smul_right]
      exact congrArg (weight z D y * ·) (point T v (hp y hy))
    _ = _ := by
      rw [integral_mul_const,mass,real_inner_comm]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Column
end
