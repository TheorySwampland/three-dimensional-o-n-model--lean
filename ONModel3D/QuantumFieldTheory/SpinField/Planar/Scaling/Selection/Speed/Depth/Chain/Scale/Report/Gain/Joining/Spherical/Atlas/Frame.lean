module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Microscopic coordinate frames share the normal of their facet.
A prescribed Euclidean ball lies strictly inside its observation cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


open Critical (Spacing)

def probeBall (R : Spacing) := {x : Point 2 | QFTInfra.Foundation.radius x ≤ R.val}

namespace Resolution

variable (s : Resolution) (m : ℕ) (i : Fin (s.count m))

def normal := (number (s.width m) i).face.normal

theorem normal_unit : ‖s.normal m i‖ = 1 := Face.normal_norm _

def offset := coord (s.normal m i) (s.center m i)

theorem offset_chart : chart (s.normal m i) (s.offset m i) = s.center m i :=
  Cell.recover _

theorem normal_pair : s.normal m (s.pair m i) = flip (s.normal m i) := by
  rw [normal,pair_eq,Cell.normal_mirror]
  rfl

theorem offset_pair : s.offset m (s.pair m i) = reflect (s.offset m i) := by
  rw [offset,normal_pair,center_pair,flip_coord]
  rfl

variable (R : Spacing)

def pitch : Spacing :=
  ⟨s.room m / (2 * R.val),div_pos (s.room_pos _) (mul_pos (by norm_num) R.property)⟩

def localPoint (x : Point 2) := (s.pitch m R).val • x + s.offset m i

theorem local_dist {x : Point 2} (hx : x ∈ probeBall R) :
    dist (chart (s.normal m i) (s.localPoint m i R x)) (s.center m i) < s.room m := by
  let y := s.localPoint m i R x
  have hh := chart_dist (s.normal m i) y (s.offset m i)
  rw [s.offset_chart] at hh
  rw [hh]
  have hu : Real.sqrt (unit y * unit (s.offset m i)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((mul_le_of_le_one_left (unit_pos _).le (unit_le _)).trans (unit_le _))
  refine lt_of_le_of_lt (mul_le_of_le_one_left (show 0 ≤ QFTInfra.Foundation.radius (y - s.offset m i) from Real.sqrt_nonneg _) hu) ?_
  unfold y localPoint
  rw [add_sub_cancel_right,Stress.Geometry.radius_smul (s.pitch m R).property.le]
  have hr : 0 < R.val := R.property
  have hp := s.room_pos m
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (s.pitch m R).property.le) ?_
  change s.room m / (2 * R.val) * R.val < _
  rw [← div_div,div_mul_cancel₀ _ hr.ne']
  linarith

theorem local_safe {x : Point 2} (hx : x ∈ probeBall R) :
    s.localPoint m i R x ∈ openDomain (s.normal m i) north := by
  intro he
  have hd := s.local_dist m i R hx
  rw [he] at hd
  have hs := (component_dist (-north) (s.center m i) 0).trans_lt hd
  have hv : gap (s.width m) / 2 ≤ |s.center m i 0| := Cell.margin _ 0
  rw [show (-north) 0 = 0 by simp [north],zero_sub,abs_neg] at hs
  unfold room at hs
  linarith only [hs,hv,gap_pos (s.width_pos m)]

def site (x : Point 2) := change (s.normal m i) north (s.localPoint m i R x) + origin

theorem site_embed {x : Point 2} (hx : x ∈ probeBall R) :
    embed (s.site m i R x) = chart (s.normal m i) (s.localPoint m i R x) := by
  rw [site,embed,add_sub_cancel_right,chart_change (s.normal_unit m i) north_norm
    (s.local_safe m i R hx)]

theorem site_cap : Set.MapsTo (s.site m i R) (probeBall R) (s.cap m i) := by
  intro x hx
  change dist (embed _) _ < _
  rw [s.site_embed m i R hx]
  exact s.local_dist m i R hx

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
