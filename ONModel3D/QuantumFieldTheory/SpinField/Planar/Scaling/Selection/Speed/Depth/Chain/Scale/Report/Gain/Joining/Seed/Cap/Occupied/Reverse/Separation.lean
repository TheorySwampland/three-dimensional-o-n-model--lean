module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The map of either exterior is injective on positions. Its input reflection is injective as well and maps every strict exterior strictly inside the cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Lens (View pole pole_norm)
open Atlas (north north_norm openDomain)
open UniqueCFT.Kelvin (inv inv_inv)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : ℝ} {x y : Leg}
    {z : Atlas.Space} {b : Bool}

theorem reflected_injective (c : Point 2) (hr : 0 < r) : Function.Injective (reflected c r) := by
  intro x y h
  change r^2 • inv (x-c) + c = r^2 • inv (y-c) + c at h
  have he := smul_right_injective (Point 2) (pow_pos hr 2).ne' (add_right_cancel h)
  have hi := (show Function.LeftInverse inv inv from inv_inv).injective he
  simpa only [sub_add_cancel] using congrArg (· + c) hi

theorem Outside.inside (hx : Outside c r x) (hr : 0 < r) :
    QFTInfra.Foundation.radius (reflected c r x.1-c) < r := by
  have hp := hr.trans hx
  have hi : QFTInfra.Foundation.radius (inv (x.1-c)) = (QFTInfra.Foundation.radius (x.1-c))⁻¹ :=
    UniqueCFT.Kelvin.radius_inv (sub_ne_zero.mpr (hx.ne hr))
  rw [reflected,add_sub_cancel_right,turn,Stress.Geometry.radius_smul (sq_nonneg _),hi,
    ← div_eq_mul_inv,div_lt_iff₀ hp,pow_two]
  exact mul_lt_mul_of_pos_left hx hr

theorem Outside.axis (hx : Outside c r x) (v : View F c r) : x.1 ∈ openDomain north v.axis := by
  intro he
  rw [Lens.View.axis,neg_neg] at he
  exact hx.avoid v (Atlas.chart_inj _ he)

def output (v : View F c r) (z : Atlas.Space) (b : Bool) (x : Leg) :=
  Mixed.leg (pole b) z (side v x)

theorem output_eq (v : View F c r) (z : Atlas.Space) (b : Bool) (h : x.1 = y.1) :
    (output v z b x).1 = (output v z b y).1 := by
  change Atlas.change _ _ (side v x).1 = Atlas.change _ _ (side v y).1
  rw [center,center,Lens.View.normalize,Lens.View.normalize,h]

theorem output_injective (v : View F c r) (hz : ‖z‖ = 1) (he : z 3 = 0)
    (hx : Outside c r x) (hy : Outside c r y)
    (h : (output v z b x).1 = (output v z b y).1) : x.1 = y.1 := by
  have h₁ := Atlas.change_injOn (pole_norm b) hz (hx.domain v he b) (hy.domain v he b) h
  rw [center,center,Lens.View.normalize,Lens.View.normalize,add_left_inj] at h₁
  exact Atlas.change_injOn north_norm v.norm_axis (hx.axis v) (hy.axis v)
    (smul_right_injective (Point 2) v.scale.property.ne' h₁)

theorem output_separate (v : View F c r) (hz : ‖z‖ = 1) (he : z 3 = 0)
    (hx : Outside c r x) (hy : Outside c r y) :
    (output v z true x).1 ≠ (output v z false y).1 := by
  intro h
  exact hx.separate hy v ((Atlas.chart_change (pole_norm true) hz (hx.domain v he true)).symm.trans
    ((congrArg (Atlas.chart z) h).trans (Atlas.chart_change (pole_norm false) hz (hy.domain v he false))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
