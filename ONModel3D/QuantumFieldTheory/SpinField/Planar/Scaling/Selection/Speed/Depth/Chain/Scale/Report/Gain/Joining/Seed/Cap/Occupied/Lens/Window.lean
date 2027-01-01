module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Equator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Selection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Words outside a fixed multiple of the cap keep the uniform
equatorial margin. The displacement allowance is charged using
the old containing branch, including after selecting a chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open Folded (Selected chart_radius chart_size)

local notation "length₀" => QFTInfra.Foundation.radius

variable {κ : Type} {F : Frame κ} {c : Point 2} {r A K : ℝ}
    {g : Graph} {x : Network.Flow.Family}

def depth (F : Frame κ) (A : ℝ) := 16*(1+A*F.period)/margin F

theorem depth_pos (F : Frame κ) (hA : 0 < A) : 0 < depth F A := by
  have hp := F.period_pos
  exact div_pos (by positivity) (margin_pos _)

namespace View

variable (v : View F c r)

def remote (A : ℝ) (g : Graph) : Prop :=
  ∀ i, depth F A*r ≤ dist (g.point i) (-v.axis)

def moved (p : Point 2) := v.scale.val • p + v.shift

theorem shrink (ha : 0 < A) :
    v.scale.val * ((1+A*F.period)*(4/(depth F A*r))) ≤ margin F/8 := by
  have hd := mul_pos (depth_pos F ha) v.pos
  have hp := F.period_pos
  refine (mul_le_mul_of_nonneg_right v.upper (by positivity :
    0 ≤ (1+A*F.period)*(4/(depth F A*r)))).trans_eq ?_
  have hε := margin_pos F
  have hr := v.pos
  have hq : 0 < 1+A*F.period := by positivity
  unfold depth
  field_simp
  ring

theorem contained (ha : 0 < A) (hs : g.Safe F.ratio.val v.axis)
    (hd : v.remote A g) (hy : Selected {F with protect := A} g v.axis K x)
    (i : Fin x.1) :
    v.scale.val * (length₀ (x.2 i).center + A*(x.2 i).last F.ratio.val) ≤ margin F/8 := by
  obtain ⟨j,hj⟩ := hy.held i
  have h₀ := mul_pos (depth_pos F ha) v.pos
  have hc := chart_radius hs F.ratio_ge v.norm_axis h₀ hd j
  have hl := chart_size hs F.ratio_ge v.norm_axis h₀ hd j
  have hh := Mobius.radius_sub_le (x.2 i).center ((g.place v.axis).2 j).center 0
  rw [sub_zero,sub_zero] at hh
  change length₀ ((x.2 i).center-((g.place v.axis).2 j).center) +
    A*(x.2 i).last F.ratio.val ≤ A*F.period*((g.place v.axis).2 j).last F.ratio.val at hj
  refine le_trans (mul_le_mul_of_nonneg_left ?_ v.scale.property.le) (v.shrink ha)
  linarith only [hh,hc,hj,mul_le_mul_of_nonneg_left hl (mul_pos ha F.period_pos).le]

theorem position (ha : 0 < A) (hs : g.Safe F.ratio.val v.axis)
    (hd : v.remote A g) (hy : Selected {F with protect := A} g v.axis K x)
    (i : Fin x.1) : length₀ (v.moved (x.2 i).center) + 3*margin F ≤ 2 := by
  have hh := Mobius.radius_triangle (v.scale.val • (x.2 i).center) v.shift
  rw [Stress.Geometry.radius_smul v.scale.property.le] at hh
  have ht := v.contained ha hs hd hy i
  have hu := mul_pos v.scale.property (mul_pos ha ((x.2 i).last_pos F.ratio_ge))
  unfold moved
  linarith only [hh,ht,hu,v.shift_bound,margin_pos F]

end View

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
