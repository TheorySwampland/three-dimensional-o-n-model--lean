module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cut

/-! Sum the full grid before comparing the forward linear maps. The finite sum is reindexed by the action on digits. -/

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

open Lag (Cut Collar)
open Slot (Room scale)
open Letter.Period.Magnetic.Placement (shift)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter.Restart.Symmetry (digit point_linear)
variable {γ δ : ℝ} {a l : ℕ} (h : Room F u η γ) (c : Cut F u a)
    (w : Collar F u r δ a)

theorem cut_push (d : Cut F u a) (hd : point_linear g.1 c.z = d.z) (x : Mass F u) :
    Cube.push g (c.push h x) = d.push h (Cube.push g x) := by
  apply N.ext
  intro t
  let L := (ContinuousLinearMap.apply ℝ ℝ t).comp (N.eval (Local F u))
  have ht : Tested L := ⟨t,fun _ => rfl⟩
  have ha := cut_tested h c (L := L.comp (Cube.push g)) (Cube.tested_push g ht)
  have hb := Cube.tested_push g (cut_tested h d ht)
  refine congrFun (ha.ext_point η hb fun z => ?_) x
  change L (Cube.push g (c.push h (Slot.point η z))) =
    L (d.push h (Cube.push g (Slot.point η z)))
  rw [c.point,Cube.push_point,Cube.push_point,map_smul (d.push h),d.point,cut_turn c d hd,cut_sign]

theorem grid_push (g : Group3) (i : Grid l) (x : Mass F u) :
    Cube.push g (w.move h i x) = w.move h (digit g.1 l i) (Cube.push g x) := by
  apply cut_push
  change point_linear g.1 (r • Letter.Period.Magnetic.Report.center i) =
    r • Letter.Period.Magnetic.Report.center (digit g.1 l i)
  rw [map_smul,Cube.center_digit]

theorem grid_sum {x : Mass F u} (hx : Fixed η x) :
    Fixed η (∑ i : Grid l, w.move h i x) := by
  intro k L ht hp
  rw [map_sum,map_sum,map_sum]
  refine Fintype.sum_equiv (digit k.1 l) _ _ fun i => ?_
  rw [grid_push]
  exact (hx k).place h (w.cut (digit k.1 l i)) L ht hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
