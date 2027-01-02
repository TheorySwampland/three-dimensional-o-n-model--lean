module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Perturb
import Mathlib.Tactic.FieldSimp

/-! Track the unit as well as the insertion point in two applications of the displaced inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

open Reverse (reflected reflected_leg reflected_injective opposite dilation turn turn_eq)
open Atlas (north north_norm)
open Stress.Geometry (radius_pos)
open UniqueCFT.Kelvin (inv)

theorem avoid_center {z : Point 2} (hr : 0 < r) (hz : z ≠ c) : reflected c r z ≠ c := by
  have he : reflected c r c = c := by
    rw [reflected,sub_self,turn_eq,smul_zero,zero_add]
  intro h
  exact hz (reflected_injective c hr (h.trans he.symm))

theorem dilation_reverse {z : Point 2} (hr : 0 < r) (hz : z ≠ c) :
    dilation c r (reflected c r z) * dilation c r z = 1 := by
  have ha := radius_pos (sub_ne_zero.mpr hz)
  have he : QFTInfra.Foundation.radius (inv (z-c)) = (QFTInfra.Foundation.radius (z-c))⁻¹ :=
    UniqueCFT.Kelvin.radius_inv (sub_ne_zero.mpr hz)
  rw [dilation,dilation,reflected,add_sub_cancel_right,turn,
    Stress.Geometry.radius_smul (sq_nonneg _),he]
  field_simp

theorem involution {i : Leg} (hr : 0 < r) (hi : i.1 ≠ c) :
    opposite c r (opposite c r i) = i := by
  have hd := dilation_reverse hr hi
  have h : (opposite c r i).1 ≠ c := avoid_center hr hi
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change reflected c r (reflected c r i.1) = i.1
    rw [reflected,turn_eq,show r^2 / QFTInfra.Foundation.radius (reflected c r i.1-c)^2 =
      dilation c r (reflected c r i.1) from rfl]
    have he : reflected c r i.1 - c = dilation c r i.1 • (i.1-c) := by
      rw [reflected,add_sub_cancel_right,turn_eq]; rfl
    rw [he,smul_smul,hd,one_smul,sub_add_cancel]
  rw [(reflected_leg hr h).unit,(reflected_leg hr hi).unit,← mul_assoc,
    (reflected_leg hr hi).center,hd,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
