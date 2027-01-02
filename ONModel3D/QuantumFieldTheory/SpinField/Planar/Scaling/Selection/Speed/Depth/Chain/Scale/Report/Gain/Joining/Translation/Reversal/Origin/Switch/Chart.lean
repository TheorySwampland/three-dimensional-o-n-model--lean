module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pressed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Raw

/-! Keep the inverse input fixed when the domain changes. The measured terminal chart restricts without any change of price or order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Route.Trace (enlarge measurable_enlarge)
open Precision.Seed (Bare Rows)
open Support (Fiber Space)
open scoped Classical Topology

variable {κ A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {η θ a b : Wide} {u r B t : ℝ} {X V : Finset Site}
    (D : Bare F u r X η θ B) (S : Start.Source F u r θ E) (v : E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0})
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (ha : η.val < b.val) (hb : b.val < θ.val)

def chartRead (t : ℝ) (c : ↥X → A) :=
  N.eval _ (pressed D S v J U W t c ha hb) (markedChart hA hu o y r X η b t)

theorem chart_restrict (hX : X ⊆ V) :
    N.pre (enlarge hX) (measurable_enlarge hX) (onChart hA hu r V η η o y t) =
      onChart hA hu r X η η o y t := by
  refine Table.ext fun w => ?_
  rw [N.pre_apply]
  apply mul_left_cancel₀ (Slot.price_pos F η.val w.val).ne'
  exact (Arc.change_value hA hu le_rfl _ (enlarge hX w)).trans
    (Arc.change_value hA hu le_rfl _ w).symm

theorem chart_symmetric {Z : Flow.Family → ℝ}
    (hm : Direct.Stack.Matches F η (Start.Transfer.RealArc.sample F o η y t) Z)
    (hi : Initial.Place.Invariant F Z) :
    Direct.Stack.Symmetric η (onChart hA hu r V η η o y t) := by
  have he (w : Fiber F u r V) : Slot.price F η.val w.val * onChart hA hu r V η η o y t w = Z w.val :=
    (Arc.change_value hA hu le_rfl _ w).trans (hm _)
  intro w z hz
  rw [he,he]
  exact Direct.Joint.same_nodes hi ⟨w.property.1,w.property.2.1⟩ ⟨z.property.1,z.property.2.1⟩ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
