module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Enumerate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pane

/-! Place the outer endpoints at the moving sphere before comparing nodes, signs and individual template positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow Finset
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Motor (capped word tip)
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count} (R : Rigid)
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2))

include h

theorem cap (he : (nodes w).image R.item = nodes v) (q : Flow.Sphere) :
    (nodes (capped F true i (w,q))).image R.item = nodes (capped F true j (v,R.sphere q)) := by
  change (nodes (join w ((F.ends.outer i).at F.ends.unit q))).image R.item =
    nodes (join v ((F.ends.outer j).at F.ends.unit (R.sphere q)))
  rw [nodes_join,nodes_join,image_union,he,
    R.pattern_link q (p := F.ends.unit) (t := F.ends.outer i) (t' := F.ends.outer j) h]

theorem positions (hf : Fit F) (w v : Flow.Family) (q : Flow.Sphere) :
    ∃ e : Fin (word F true i).size ≃ Fin (word F true j).size, ∀ a,
      R.item (tip F true i a (w,q)) = tip F true j (e a) (v,R.sphere q) :=
  enumerate R hf (w := (F.ends.outer i).at F.ends.unit q)
    (v := (F.ends.outer j).at F.ends.unit (R.sphere q))
    ((hf.outer i).legal q) ((hf.outer j).legal _)
    (R.pattern_link q (p := F.ends.unit) (t := F.ends.outer i) (t' := F.ends.outer j) h)

omit h in
theorem cap_sign (F : Frame κ) (i : Fin F.ends.count) (w : Flow.Family) (q : Flow.Sphere) :
    polarity R.turn.2 (capped F true i (w,q)) =
      polarity R.turn.2 w * polarity R.turn.2 (F.topWord i Frame.unit.2) := by
  rw [capped,polarity_join,Rigid.pattern_sign]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
