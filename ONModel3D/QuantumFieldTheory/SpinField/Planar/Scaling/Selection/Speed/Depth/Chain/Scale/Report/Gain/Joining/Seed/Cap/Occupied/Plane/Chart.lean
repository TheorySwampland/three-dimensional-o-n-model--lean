module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Protect
import Mathlib.Tactic.Linarith

/-! The high protection budget places every retained local word on its native north chart with the weaker guard, preserving its original units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

def chart (w : Network.Flow.Family) := Graph.single Atlas.north Atlas.north_norm w

variable (hb : b < 1/2) (hp : 2*M.guard ≤ G.protect)
    (he : F.ratio.val = G.ratio.val) (ht : F.period = G.period)
    (x : Slot.Local G b)

include hb hp in
theorem small (i : Fin x.val.1) : QFTInfra.Foundation.radius (x.val.2 i).center ≤ 2 := by
  have ha : 0 ≤ G.protect := le_trans (by linarith only [M.guard_pos]) hp
  have hh := mul_nonneg ha ((x.val.2 i).last_pos G.ratio_ge).le
  have hn := x.property.2.2 i
  exact (Current.Multiple.radius_le_norm _).trans (by linarith only [hh,hn,hb])

include hb hp he ht in
theorem full : Folded.Full M (chart x.val) := by
  have h₁ : Legal G.protect F.ratio.val x.val.2 := he.symm ▸ x.property.1
  have h₂ : F.Tuned x.val := by
    intro i
    apply Slot.tuned_of_power F (p := G.octave (x.val.2 i).first)
    rw [ht]
    exact (x.property.2.1 i).symm
  apply Folded.full_single Atlas.north_norm hp h₁ h₂ (small hb hp x)
  intro i
  rw [he]
  have ha := mul_le_mul_of_nonneg_right hp ((x.val.2 i).last_pos G.ratio_ge).le
  linarith only [x.property.2.2 i,norm_nonneg (x.val.2 i).center,hb,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
