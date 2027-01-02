module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Shrink

/-! On disjoint supports the label stays on the marked side. Each register is clipped before taking the union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Circuit.Board (RoomFor)
open Mark.Tree (nodes)
open scoped Classical
variable {κ I Z J B : Type} {F : Frame κ} {u r : ℝ} {X Y W : Finset Site}
    (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
abbrev combinedSet (X Y : Finset Site) := X ∪ Y

local notation "Left" => State I Z F u r X
local notation "Right" => State J B F u r Y
local notation "Both" => State I Z F u r (combinedSet X Y)

def symmetric (f : Table.Map Left) : Prop :=
  ∀ x y : Left, x.1 = y.1 → tracked x = tracked y → nodes x.2.2.val = nodes y.2.2.val →
    Slot.price F a.val x.2.2.val * f x = Slot.price F a.val y.2.2.val * f y

def assemble (p : Left × Right) : Both :=
  (p.1.1,tracked p.1 ∪ tracked p.2,h.joined (p.1.2.2,p.2.2.2))

theorem measurable_assemble :
    Measurable (assemble (I := I) (Z := Z) (J := J) (B := B) (F := F) h) :=
  (measurable_fst.comp measurable_fst).prodMk
    (((measurable_of_countable (fun p : Finset Site × Finset Site => p.1 ∪ p.2)).comp
      ((measurable_tracked.comp measurable_fst).prodMk
        (measurable_tracked.comp measurable_snd))).prodMk
      (h.measurable_joined.comp
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).comp measurable_snd))))

theorem tracked_assemble (x : Left) (y : Right) :
    tracked (assemble h (x,y)) = tracked x ∪ tracked y :=
  inter_eq_left.mpr (union_subset_union inter_subset_right inter_subset_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
