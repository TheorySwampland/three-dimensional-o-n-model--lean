module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single

/-! A shifted single letter can be evaluated by paired observations. Normality extends the signed identity from its actual point graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Support (toSingle toSlot single slot)
variable {x y : Mass F u}

theorem Same.single (h : Same η (Cube.push g x) y) (r : ℝ) :
    Paired η g (toSingle r x) (toSingle r y) := by
  intro L R hL hR hp
  let A := L.comp (toSingle r)
  let B := R.comp (toSingle r)
  have ha : Tested A := tested_reindex _ _ hL
  have hb : Tested B := tested_reindex _ _ hR
  have hv (w : Local F u) : A (Slot.point η w) = B (Cube.push g (Slot.point η w)) := by
    rw [Cube.push_point,map_smul,smul_eq_mul]
    simp only [A,B,ContinuousLinearMap.comp_apply,single_point]
    apply hp
    exact (Cube.nodes g w.val).symm
  have he := ha.ext_point η (Cube.tested_push g hb) hv
  refine (congrFun he x).trans (h _ hb ?_)
  intro a b hab
  let c := Cube.turn g⁻¹ a
  have hc : (nodes c.val).image (Cube.item g) = nodes a.val := by
    change (nodes (Cube.family g⁻¹ a.val)).image _ = _
    rw [← Cube.nodes,Cube.family_cancel]
  have hx := (hp (Support.single r c) (Support.single r a) hc).symm.trans
    (hp (Support.single r c) (Support.single r b) (hc.trans hab))
  simp only [B,ContinuousLinearMap.comp_apply,single_point]
  exact mul_left_cancel₀ (abs_pos.mp (by rw [Mark.Orbit.abs_polarity]; exact one_pos)) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
