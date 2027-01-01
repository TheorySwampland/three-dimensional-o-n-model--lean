module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transported probability density as a compact kernel centered at
the physical moving point with its actual carried width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

def breadth (t s : ℝ) (x : Point 2) (u : ℝ) :=
  chartScale t s x / slot (atPoint s x) u ^ 2

theorem breadth_pos (t : ℝ) (hs : 0 < s) (x : Point 2) (hu : 0 ≤ u) :
    0 < breadth t s x u :=
  div_pos (chartScale_pos t hs x) (sq_pos_of_pos (slot_pos _ hu))

theorem probeFactor_eq (t s : ℝ) (x : Point 2) (u : ℝ) :
    probeFactor t s x u = (breadth t s x u)⁻¹ ^ 3 := by
  rw [probeFactor,multiplier,denominator_self]
  rfl

theorem center_scale (t : ℝ) (hs : 0 < s) (x : Point 2) (u : ℝ) :
    (chartScale t s x)⁻¹ • moving t s x u =
      (slot (atPoint s x) u)⁻¹ • atPoint s x := by
  apply smul_right_injective (Point 2) (chartScale_pos t hs x).ne'
  dsimp only
  rw [smul_inv_smul₀ (chartScale_pos t hs x).ne',smul_comm,initial t hs,smul_smul,slot,
    quadratic_atPoint hs.le,exp_shiftTime t hs.le,moving,J]
  congr 1
  ring

theorem center_plus (t : ℝ) (hs : 0 < s) (x : Point 2) (u h : ℝ) (z : Point 2) :
    (chartScale t s x)⁻¹ • (moving t s x u + (h*breadth t s x u) • z) =
      localPoint (atPoint s x) u h z := by
  rw [smul_add,center_scale t hs,localPoint,smul_smul,breadth]
  have hh := chartScale_pos t hs x
  suffices he : (chartScale t s x)⁻¹ * (h * (chartScale t s x / slot (atPoint s x) u ^ 2)) =
      h / slot (atPoint s x) u ^ 2 by rw [he]
  rw [← mul_div_assoc,← mul_div_assoc, mul_left_comm, inv_mul_cancel₀ hh.ne',mul_one]

theorem centered_sensor (t : ℝ) (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    {h : ℝ} (hh : h ∈ Ioc (0:ℝ) (1/100)) (hx : h ≤ ‖atPoint s x‖) (y : Point 2) :
    probeFactor t s x u * Lattice.direction t s h x u y =
      ((h*breadth t s x u)⁻¹)^3 * localKernel (skew (atPoint s x) u h)
        ((h*breadth t s x u)⁻¹ • (y-moving t s x u)) := by
  let r := h*breadth t s x u
  let z := r⁻¹ • (y-moving t s x u)
  have hr : 0 < r := mul_pos hh.1 (breadth_pos t hs x hu.1)
  have he : (chartScale t s x)⁻¹ • y = localPoint (atPoint s x) u h z := by
    rw [← center_plus t hs,show (h*breadth t s x u) • z = y-moving t s x u from
      smul_inv_smul₀ hr.ne' _,add_comm (moving t s x u),sub_add_cancel]
  rw [probeFactor_eq,Lattice.direction,pushed,Diagonal.probe,he,shifted_kernel _ hu hh hx]
  change _ = r⁻¹ ^ 3 * localKernel (skew (atPoint s x) u h) z
  rw [← mul_assoc,← mul_pow,← mul_inv_rev]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
