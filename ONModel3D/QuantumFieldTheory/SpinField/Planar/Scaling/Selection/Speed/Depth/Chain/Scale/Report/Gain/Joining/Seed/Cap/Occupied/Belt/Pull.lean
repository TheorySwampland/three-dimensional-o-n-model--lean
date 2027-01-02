module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Equatorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pull an arbitrary equatorial pole back inside the deleted neighbourhood in both exterior charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open scoped Classical
open Lens (View height pole pole_norm margin margin_pos depth)

variable {z : Atlas.Space} (hz : Equatorial z)

local notation "length₀" => QFTInfra.Foundation.radius

def exception (z : Atlas.Space) (b : Bool) := Atlas.coord (Lens.pole b) (-z)

include hz in
theorem at_exception (b : Bool) : Atlas.chart (Lens.pole b) (exception z b) = -z := by
  refine Atlas.chart_coord (pole_norm b) ((norm_neg _).trans hz.norm) ?_
  intro h
  have he := congrArg (fun z : Atlas.Space => z 3) (neg_injective h)
  rw [hz.zero] at he
  cases b <;> norm_num [Lens.pole,Atlas.north] at he

include hz in
theorem radius_exception (b : Bool) : length₀ (exception z b) = 2 := by
  have he := height b (exception z b)
  rw [at_exception hz,hz.negative,neg_zero,
    ite_self] at he
  have hu := Atlas.unit_eq (exception z b)
  rw [show Atlas.unit (exception z b) = 1/2 by linarith only [he]] at hu
  rw [← sq_eq_sq₀ (Mobius.radius_nonneg _) zero_le_two]
  linarith only [hu]

namespace Pull

variable {κ : Type} {F : Frame κ} {c : Point 2} {r A B d : ℝ}
    {g : Graph} (v : View F c r)

def back (z : Atlas.Space) (b : Bool) := v.scale.val⁻¹ • (exception z b-v.shift)

def second (z : Atlas.Space) (b : Bool) := -Atlas.chart v.axis (back v z b)

theorem second_norm (b : Bool) : ‖second v z b‖ = 1 :=
  (norm_neg _).trans (Atlas.chart_norm ..)

theorem arrive (b : Bool) : v.scale.val • back v z b + v.shift = exception z b := by
  rw [back,smul_inv_smul₀ v.scale.property.ne',sub_add_cancel]

include hz in
theorem domain (b : Bool) (x : Point 2) (hx : x ∈ Atlas.openDomain v.axis (second v z b)) :
    v.shift + v.scale.val • x ∈ Atlas.openDomain (Lens.pole b) z := by
  intro h
  rw [← at_exception hz b] at h
  have he := Atlas.chart_inj _ h
  rw [add_comm,← arrive v b,add_left_inj] at he
  have hh := smul_right_injective (Point 2) v.scale.property.ne' he
  change Atlas.chart v.axis x ≠ -second v z b at hx
  rw [second,neg_neg,hh] at hx
  exact hx rfl

include hz in
theorem back_length (b : Bool) : 4*margin F ≤ v.scale.val*length₀ (back v z b) := by
  have h := Mobius.radius_triangle (v.scale.val • back v z b) v.shift
  rw [arrive v b,radius_exception hz,Stress.Geometry.radius_smul v.scale.property.le] at h
  linarith only [v.shift_bound,h]

include hz in
theorem behind (b : Bool) (ha : 0 < A) :
    dist (-second v z b) (-v.axis) ≤ depth F A*r/2 := by
  rw [second,neg_neg]
  have h := Atlas.Gap.radius_pole v.norm_axis (back v z b)
  have hd := mul_le_mul_of_nonneg_right (back_length hz v b)
    (dist_nonneg (x := Atlas.chart v.axis (back v z b)) (y := -v.axis))
  have h₁ := mul_le_mul_of_nonneg_left h v.scale.property.le
  have hm := margin_pos F
  apply le_of_mul_le_mul_left _ hm
  rw [show margin F * (depth F A*r/2) = 8*(1+A*F.period)*r by unfold depth; field_simp; ring]
  linarith only [h₁,hd,v.upper,mul_nonneg (mul_pos ha F.period_pos).le v.pos.le,v.pos]

include hz in
theorem second_clear (b : Bool) (ha : 0 < A)
    (hc : g.Clearance d B v.axis) (hr : v.remote A g) :
    g.Clearance (d/2) B (second v z b) := by
  intro i
  linarith only [behind hz v b ha,hr i,hc i,dist_triangle (g.point i) (-second v z b) (-v.axis)]

end Pull

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
