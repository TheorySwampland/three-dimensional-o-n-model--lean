module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.JoinRows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Convolution

/-! For a word with two active regions the inverse histories sum to their glued product, tested on the same measurement. -/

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
open Passive (Double Compatible)
variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : Wide} {B : ℝ} (D : ∀ X, Bare F u r X η θ B)
    (S : Start.Source F u r θ E) (e : E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ)

set_option maxHeartbeats 2100000

theorem active_product {h : RoomFor r u u u X Y (X ∪ Y)}
    (hd : Disjoint X Y) (hc : Double h (D X) (D Y) (D (X ∪ Y)))
    (hn : ∀ Z, (D Z).Natural) (ht : t ≠ 0) (c : ↥(X ∪ Y) → A)
    (hs : ∀ (Z : Finset Site) (x : ↥Z → A), Summable fun n => ‖t^n • localRows D S e J U W t Z x n‖) :
    Direct.Stack.Same η (activity (D (X ∪ Y)) S J U W t e c)
      (h.glue η (activity (D X) S J U W t e (subword h.fst c))
        (activity (D Y) S J U W t e (subword h.snd c))) := by
  rw [labelled_activity _ _ _ _ _ _ _ _ ht,labelled_activity _ _ _ _ _ _ _ _ ht,
    labelled_activity _ _ _ _ _ _ _ _ ht]
  refine same_product h η (p := activeRows D S e J U W t X (subword h.fst c))
    (q := activeRows D S e J U W t Y (subword h.snd c))
    (s := activeRows D S e J U W t (X ∪ Y) c) t
    (active_rows D S e J U W t (subword h.fst c) (hs _ _))
    (active_rows D S e J U W t (subword h.snd c) (hs _ _))
    (active_rows D S e J U W t c (hs _ _)) ?_
  exact hc.project_reverse (hn X) (hn Y) (hn _) hd (labelled_join S J W e U t hd c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
