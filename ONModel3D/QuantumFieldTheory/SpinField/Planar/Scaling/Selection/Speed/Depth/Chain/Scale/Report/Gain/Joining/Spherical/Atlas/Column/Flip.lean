module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Use the face normal as original chart on both hemispheres.
The action on negative inputs is a single tangent reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mark (Leg token)
open Finset
open scoped Classical

namespace Resolution
variable (s : Resolution) (m : ℕ) (i : Fin (s.count m))

theorem unit_mirror (x : Point 2) : unit (reflect x) = unit x := by
  rw [unit,unit,radius_sq,radius_sq]
  simp [reflect]

theorem chart_mirror (z : Space) (x : Point 2) :
    chart (flip z) (reflect x) = flip (chart z x) := by
  have he : stereo (reflect x) = flip (stereo x) := by
    ext i
    fin_cases i <;> simp [stereo,unit_mirror,flat,north,reflect,flip]
  rw [chart,chart,he,flip_swing]

theorem change_mirror (z : Space) (x : Point 2) :
    change (flip z) north (reflect x) = reflect (change z north x) := by
  rw [change,chart_mirror,change,← flip_coord,flip_north]

theorem mirror_origin (x : Point 2) :
    Collision.Mirror.point (1/2) (x + origin) = reflect x + origin := by
  funext j
  rw [Collision.Mirror.point_apply]
  by_cases h : j = 0 <;> simp [reflect,origin,h]
  ring

open Column (windowRadius)

def oriented (x : Point 2) := if i ∈ s.side m then x else reflect x

def localAt (x : Point 2) := s.localPoint m i windowRadius (s.oriented m i x)

theorem local_mirror (x : Point 2) (h : i ∉ s.side m) :
    s.localAt m i x = reflect (s.localPoint m (s.pair m i) windowRadius x) := by
  rw [localAt,localPoint,localPoint,oriented,ite_eq_right h,s.offset_pair]
  funext j
  by_cases hj : j = 0 <;> simp [reflect,hj]
  ring

theorem change_at (x : Point 2) (h : i ∉ s.side m) :
    change (s.normal m i) north (s.localAt m i x) =
      reflect (change (s.normal m (s.pair m i)) north
        (s.localPoint m (s.pair m i) windowRadius x)) := by
  rw [s.local_mirror m i x h]
  conv_lhs => rw [← flip_twice (s.normal m i),← s.normal_pair,change_mirror]

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
