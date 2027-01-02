module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Seat
import Mathlib.Tactic.Linarith

/-! The two selected ordinary families may be tested at any equatorial direction. In particular that direction may depend on a third graph of the middle region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open Lens (View height pole pole_norm margin margin_pos)
open Folded (Selected Visible)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r A K : ℝ}
    {g h : Graph} {x y : Network.Flow.Family} {v : View F c r}
    {M : Spherical.Projection.Registration.Model F}
    {z : Atlas.Space}

local notation "length₀" => QFTInfra.Foundation.radius

structure Equatorial (z : Atlas.Space) : Prop where
  norm : ‖z‖ = 1
  zero : z 3 = 0

theorem chosen (D B : ℝ) (g : Graph) : Equatorial (common D B g) :=
  ⟨norm_common ..,zero_common ..⟩

theorem Equatorial.negative (hz : Equatorial z) : (-z) 3 = 0 := by
  change -(z 3) = 0
  rw [hz.zero,neg_zero]

theorem Equatorial.gap (hz : Equatorial z) (b : Bool) {q : Point 2} {d : ℝ}
    (hd : 0 < d) (hq : length₀ q + 3*d ≤ 2) :
    d/2 ≤ dist (Atlas.chart (pole b) q) (-z) := by
  have he := Lens.latitude hd hq
  rw [← height b] at he
  refine le_trans ?_ (Atlas.component_dist _ _ 3)
  rw [hz.negative,sub_zero]
  split at he
  · exact he.trans (le_abs_self _)
  exact he.trans (neg_le_abs _)

theorem Equatorial.visible (hz : Equatorial z) (hf : Fit F)
    (ha : 2*M.guard ≤ A) (hs : g.Safe F.ratio.val v.axis)
    (hd : v.remote A g) (hy : Selected {F with protect := A} g v.axis K x)
    (b : Bool) : Visible M (pole_norm b) z v.pose x := by
  have hh := v.visible hf ha hs hd hy b
  have hu : 0 < A := by linarith only [ha,M.guard_pos]
  refine ⟨hh.legal,hh.full,?_⟩
  intro i
  change M.guard / 2 * (v.placed b x).finalScale F.ratio.val i ≤
    dist ((v.placed b x).point i) (-z)
  erw [v.point b x i]
  refine le_trans ?_ (hz.gap b (margin_pos F) (v.position hu hs hd hy i))
  linarith only [v.last ha hs hd hy b i,margin_pos F]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
