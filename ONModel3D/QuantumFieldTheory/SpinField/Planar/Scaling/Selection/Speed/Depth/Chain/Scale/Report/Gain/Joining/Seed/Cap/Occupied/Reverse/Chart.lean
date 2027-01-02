module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Conjugacy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Switch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two opposing polar charts differ by inversion at radius two. In the cap coordinates this is the original spherical inversion, with the same tangent-unit factor on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Spherical
open QFTInfra.Foundation (Point)
open Atlas (change north north_norm openDomain)
open UniqueCFT.Kelvin (inv)

variable {κ : Type} {F : Frame κ} {x c : Point 2} {r : ℝ}

theorem south : ‖-north‖ = 1 := (norm_neg _).trans north_norm

theorem opposed : -north ≠ north := by
  intro h
  have he := congrArg (fun z : Atlas.Space => z 3) h
  norm_num [Atlas.north] at he

theorem pole_zero : Atlas.pole (-north) = 0 := by
  rw [Atlas.pole,neg_neg]
  exact (congrArg (Atlas.coord north) (Atlas.chart_zero north_norm).symm).trans (Atlas.coord_chart ..)

theorem modulus : Atlas.modulus (-north) = 4 := by
  rw [Atlas.modulus,pole_zero]
  norm_num [Atlas.unit,QFTInfra.Foundation.radius]

theorem domain (hx : x ≠ 0) : x ∈ openDomain (-north) north := by
  intro he
  exact hx (Atlas.chart_inj (-north) (he.trans (Atlas.chart_zero south).symm))

theorem switch (hx : x ≠ 0) : change (-north) north x = (4:ℝ) • inv x := by
  rw [Atlas.pole_change south opposed (domain hx),pole_zero,modulus,sub_zero,add_zero]

theorem switch_scale (hx : x ≠ 0) :
    (Mixed.scale (-north) north x).val = 4 / QFTInfra.Foundation.radius x^2 := by
  change Atlas.quotient (-north) x = _
  rw [← Atlas.quotient_eq south opposed (domain hx),pole_zero,modulus,sub_zero,
    Atlas.factorAt,div_eq_mul_inv]

def reflected (c : Point 2) (r : ℝ) (x : Point 2) := turn r (x-c) + c

variable (v : Lens.View F c r)

theorem normalize (ha : x ≠ v.pole) :
    v.normalize x = image r (v.pole-c) (x-c) := by
  rw [v.formula _ ha,image,offset,sub_sub_sub_cancel_right]

theorem reflected_ne (hb : reflected c r x ≠ v.pole) : turn r (x-c) ≠ v.pole-c :=
  fun h => hb (by rw [reflected,h,sub_add_cancel])

theorem normalize_ne (hx : x ≠ c) (ha : x ≠ v.pole)
    (hb : reflected c r x ≠ v.pole) : v.normalize x ≠ 0 := by
  rw [normalize v ha]
  exact nonzero v.pos (sub_ne_zero.mpr hx) (fun he => ha (sub_left_inj.mp he))
    (reflected_ne v hb)

theorem normalize_reflected (hx : x ≠ c) (ha : x ≠ v.pole)
    (hb : reflected c r x ≠ v.pole) :
    v.normalize (reflected c r x) = change (-north) north (v.normalize x) := by
  rw [switch (normalize_ne v hx ha hb),normalize v ha,normalize v hb,reflected,add_sub_cancel_right]
  exact conjugate v.pos (sub_ne_zero.mpr hx) (fun he => ha (sub_left_inj.mp he))
    (reflected_ne v hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
