module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Nesting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reading

/-! Evaluate narrow graphs with the board measurement. The two views have the same physical nodes and the same price at every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Exterior (Reading Separation)
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
variable {o : F.Tables} {Q : Space F v r X →L[ℝ] ℝ}

theorem physical_same (hA : 1 ≤ F.protect) (hQ : Reading η o Placement.empty Q)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    {x y : Space F v r X} (he : Same η x y) : Q x = Q y := by
  have hs : Separation F v r X Placement.empty :=
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩
  exact test he hQ.tested (hQ.permute hA hi hs)

theorem physical_window (h : u ≤ v) (hQ : Reading η o Placement.empty Q)
    {f : Table.Map (Fiber F u r X)}
    (hf : Reading η o Placement.empty ((N.eval _).flip f)) (x : Space F u r X) :
    Q (window h x) = N.eval _ x f := by
  refine congrFun (Parent.on_points η
    (show Tested (Q.comp (Start.includeCell F r h (Subset.rfl : X ⊆ X))) from
      Turn.tested_reindex _ _ hQ.tested) hf.tested ?_) x
  intro a
  rw [ContinuousLinearMap.comp_apply,Start.includeCell_point,hQ.point,hf.point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
