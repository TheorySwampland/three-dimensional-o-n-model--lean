module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test

/-! Enlarge an admissible window without changing its graph or its price. Equality on symmetric tests survives the enlargement. -/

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

open Acceleration.Start (includeCell includeCell_point)
variable {p q d : ℝ}
set_option maxHeartbeats 800000

def window (hv : u ≤ v) (x : Space F u r X) : Space F v r X :=
  includeCell F r hv Subset.rfl x

theorem same_window (hv : u ≤ v) {x y : Space F u r X} (he : Same η x y) :
    Same η (window hv x) (window hv y) := by
  intro R hR
  unfold window includeCell
  rw [N.eval_reindex,N.eval_reindex]
  refine he _ fun a b hab => ?_
  rw [N.pre_apply,N.pre_apply]
  exact hR ⟨a.val,a.property.enlarge hv Subset.rfl⟩
    ⟨b.val,b.property.enlarge hv Subset.rfl⟩ hab

theorem window_point (hv : u ≤ v) (a : Fiber F u r X) :
    window hv (Support.point η a) =
      Support.point η (⟨a.val,a.property.enlarge hv Subset.rfl⟩ : Fiber F v r X) :=
  includeCell_point hv _ _

theorem window_refl (x : Space F u r X) : window le_rfl x = x := by
  unfold window includeCell
  exact N.reindex_id _

theorem smaller (h : RoomFor r u v w X Y Z) (ha : p ≤ u) (hb : q ≤ v)
    (hc : p ≤ d) (hd : q ≤ d) : RoomFor r p q d X Y Z :=
  ⟨h.fst,h.snd,hc,hd,fun x hx y hy => (add_le_add ha hb).trans (h.gap x hx y hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
