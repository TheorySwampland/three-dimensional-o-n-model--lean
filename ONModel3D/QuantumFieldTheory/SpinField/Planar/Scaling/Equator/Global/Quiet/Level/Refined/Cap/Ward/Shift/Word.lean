module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Balance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Integrate the exterior identity first on small magnetic words.
The disk response and all infinitesimal generators use the same
fixed magnetic cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Planar.Recovery.Plane.Footprint (planeLift)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {w : Config 2 n} {r R : Spacing}
    (T : Component Q Δ) (l : Fin n → Fin 2) (z : ℂ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
open Stress.Insertion.Radial.Compressed (inverseShift act)
open Ward.Exterior (image value diagonal twice)
variable {y : ℂ}
open Stress.Insertion.Radial (through P K special specialCoefficient translation)
open Ward.Exterior (action translationDerivative derivative_special derivative_translation)
open MeasureTheory Metric
open Ward.Exterior (coefficient position)
variable {x : Config 2 n}

theorem clear (hx : Good x) (hs : Small x) (hD : D ≤ R.val) :
    Exterior.Clear R (image x) D := by
  intro u hu
  rw [mem_closedBall,dist_zero_right] at hu
  have hh : radius (R.val⁻¹ • planeLift u) ≤ 1 := by
    have he : radius (planeLift u) = ‖u‖ :=
      (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) (norm_nonneg _)).mp
        (Disk.plane_radius _)
    rw [Stress.Geometry.radius_smul (inv_pos.mpr R.property).le,he,
      inv_mul_eq_div,div_le_one R.property]
    exact hu.trans hD
  exact remote hx hs hh

private theorem collect {a b p q u v : ℝ} (hp : a * u = b * p)
    (hq : a * v = b * q) (c t : ℝ) :
    a * (t * (u - c*v)) = b * (t * (p - c*q)) := by
  linear_combination t * hp - (c*t) * hq

theorem outside (hT : T.Shear) (hr : r.val + D ≤ R.val) (hD : 0 < D)
    (hw : Good (image w)) (h : Exterior.Clear R w D) (i : Fin 3) :
    ⟪Port.column T z D r R,P K₁ Δ l (image w) i⟫ =
      coefficient D R i * ⟪Port.column T z D r R,K K₁ Δ l (image w) i⟫ := by
  let b := P K₁ Δ l (image w) i - coefficient D R i • K K₁ Δ l (image w) i
  have he : Stress.Insertion.Radial.size Δ (image w) * ⟪Port.column T z D r R,b⟫ = 0 := by
    have hd := Exterior.cancel T l hT h hD i
    refine Eq.trans ?_ ((congrArg (-((R.val^3)⁻¹) * ·) hd).trans (mul_zero _))
    rw [column,← integral_const_mul,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
    have hx := h u (ball_subset_closedBall hu)
    rw [mem_ball,dist_zero_right] at hu
    have hy := (add_le_add_right hu.le r.val).trans hr
    dsimp only [b]
    rw [inner_sub_right,real_inner_smul_right]
    exact collect (raise_read T l z hy hw hx i) (lower_read T l z hy hw hx i) _ _
  have hz := (mul_eq_zero.mp he).resolve_left (Stress.Insertion.Radial.size_pos Δ hw).ne'
  dsimp only [b] at hz
  rw [inner_sub_right,real_inner_smul_right,sub_eq_zero] at hz
  exact hz

theorem word (hT : T.Shear) (hr : r.val + D ≤ R.val) (hD : 0 < D)
    (hx : Good x) (hs : Small x) (i : Fin 3) :
    ⟪Port.column T z D r R,P K₁ Δ l x i⟫ =
      coefficient D R i * ⟪Port.column T z D r R,K K₁ Δ l x i⟫ := by
  have he := outside T l z hT hr hD (w := image x) (by rwa [twice])
    (clear hx hs ((le_add_of_nonneg_left r.property.le).trans hr)) i
  rwa [twice] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
