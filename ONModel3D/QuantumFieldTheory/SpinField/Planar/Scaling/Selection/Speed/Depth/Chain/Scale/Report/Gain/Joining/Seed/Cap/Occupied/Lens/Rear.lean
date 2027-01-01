module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pull the exceptional point of the common chart back to the
original sphere. It belongs to the deleted collar, uniformly in
the period scale and on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open scoped Classical

local notation "length₀" => QFTInfra.Foundation.radius

def exception (b : Bool) := Atlas.coord (Lens.pole b) (-equator)

theorem at_exception (b : Bool) : Atlas.chart (Lens.pole b) (exception b) = -equator := by
  refine Atlas.chart_coord (pole_norm b) ((norm_neg _).trans equator_norm) ?_
  intro h
  have he := congrArg (fun z : Atlas.Space => z 3) (neg_injective h)
  cases b <;> norm_num [equator,pole,Atlas.north] at he

theorem radius_exception (b : Bool) : length₀ (exception b) = 2 := by
  have he := height b (exception b)
  rw [at_exception,show (-equator) 3 = 0 by change -(0:ℝ) = 0; exact neg_zero,neg_zero,
    ite_self] at he
  have hu := Atlas.unit_eq (exception b)
  rw [show Atlas.unit (exception b) = 1/2 by linarith only [he]] at hu
  rw [← sq_eq_sq₀ (Mobius.radius_nonneg _) zero_le_two]
  linarith only [hu]

namespace View

variable {κ : Type} {F : Frame κ} {c : Point 2} {r A B d : ℝ}
    {g : Graph} (v : View F c r)

def back (b : Bool) := v.scale.val⁻¹ • (exception b-v.shift)

def second (b : Bool) := -Atlas.chart v.axis (v.back b)

theorem second_norm (b : Bool) : ‖v.second b‖ = 1 :=
  (norm_neg _).trans (Atlas.chart_norm ..)

theorem arrive (b : Bool) : v.scale.val • v.back b + v.shift = exception b := by
  rw [back,smul_inv_smul₀ v.scale.property.ne',sub_add_cancel]

theorem domain (b : Bool) (x : Point 2) (hx : x ∈ Atlas.openDomain v.axis (v.second b)) :
    v.shift + v.scale.val • x ∈ Atlas.openDomain (Lens.pole b) equator := by
  intro h
  rw [← at_exception b] at h
  have he := Atlas.chart_inj _ h
  rw [add_comm,← v.arrive b,add_left_inj] at he
  have hh := smul_right_injective (Point 2) v.scale.property.ne' he
  change Atlas.chart v.axis x ≠ -v.second b at hx
  rw [second,neg_neg,hh] at hx
  exact hx rfl

theorem back_length (b : Bool) : 4*margin F ≤ v.scale.val*length₀ (v.back b) := by
  have h := Mobius.radius_triangle (v.scale.val • v.back b) v.shift
  rw [v.arrive b,radius_exception,Stress.Geometry.radius_smul v.scale.property.le] at h
  linarith only [v.shift_bound,h]

theorem behind (b : Bool) (ha : 0 < A) :
    dist (-v.second b) (-v.axis) ≤ depth F A*r/2 := by
  rw [second,neg_neg]
  have h := Atlas.Gap.radius_pole v.norm_axis (v.back b)
  have hd := mul_le_mul_of_nonneg_right (v.back_length b)
    (dist_nonneg (x := Atlas.chart v.axis (v.back b)) (y := -v.axis))
  have h₁ := mul_le_mul_of_nonneg_left h v.scale.property.le
  have hm := margin_pos F
  apply le_of_mul_le_mul_left _ hm
  rw [show margin F * (depth F A*r/2) = 8*(1+A*F.period)*r by unfold depth; field_simp; ring]
  linarith only [h₁,hd,v.upper,mul_nonneg (mul_pos ha F.period_pos).le v.pos.le,v.pos]

theorem second_clear (b : Bool) (ha : 0 < A)
    (hc : g.Clearance d B v.axis) (hr : v.remote A g) :
    g.Clearance (d/2) B (v.second b) := by
  intro i
  linarith only [v.behind b ha,hr i,hc i,dist_triangle (g.point i) (-v.second b) (-v.axis)]

end View

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
