module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Reverse

/-! After the exact marked cut, the passive input is lowered once, independently of the degree of the active history. -/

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

open Shield.Frontier.Letter.Activation.Record
open Passive (Compatible Accord)
variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : Wide} {B : ℝ} (D : ∀ X, Bare F u r X η θ B)
    (S : Start.Source F u r θ E) (e : E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ)

set_option maxHeartbeats 2100000

theorem passive_product {h : RoomFor r u v u X Y Z}
    (hc : Compatible h (D X) (D Z)) (hn : ∀ Z, (D Z).Natural)
    (ht : t ≠ 0) (x : ↥X → A) (y : Space F v r Y) (z : ↥Z → A)
    (h₀ : ∀ k, Accord h θ (labelledSource S e J U W t x k) y
      (labelledSource S e J U W t z k))
    (hs : ∀ (Z : Finset Site) (c : ↥Z → A), Summable fun n => ‖t^n • localRows D S e J U W t Z c n‖) :
    Direct.Stack.Same η (Passive.project X ((Shield.Frontier.Letter.Activation.Record.marked (D Z)).gathered (labelledSource S e J U W t z) t))
      (h.glue η (activity (D X) S J U W t e x) (Start.drop F v r Y (D X).room.le y)) := by
  let w := Start.drop F v r Y (D X).room.le y
  refine Direct.Stack.Same.limit ((hs Z z).of_norm.hasSum.mapL (Passive.project X))
    ((active_sum D S e J U W t x ht (hs X x)).mapL ((h.fuse η).comp (N.right w))) ?_
  intro n
  rw [map_smul,map_smul]
  exact (hc.project_reverse h₀ (hn X) (hn Z) n).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
