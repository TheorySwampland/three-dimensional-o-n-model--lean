module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pulse.Print

/-! In the velocity of a pinned vacuum each cell supplies exactly one allowed letter. The unmarked operator keeps the entire residual decision region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse

open Network Network.Flow Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open Acceleration.Support (Fiber unit)
open Translation.Reversal.Monomial (Responses stamped place)
open Route (Body)
open scoped Classical Topology

variable {κ Z : Type} [Fintype Z] {G : Frame κ} {u r B K : ℝ}
    {X V : Finset Site} {η θ a β : Wide}
    (D : Body (↥V) Z G u r X η θ B K)
    (f : Table.Map (Label.State (↥V) Z G u r X))
    {H : Responses G u r X V Z} (p : ↥V → Z)
    (hf : ∀ w, Slot.price G η.val w.2.val * f w = stamped p H w)
    (z : Z)

set_option maxHeartbeats 900000

def current (β : Wide) (y : Label (↥V) Z) : Table.Map (Site × Fiber G u r X) :=
  N.pre Prod.snd measurable_snd (printed D f β y)

include hf in
theorem channel (hβ : η.val ≤ β.val) :
    N.eval _ (D.record.run β 0 (Route.Body.initial (↥V) z G u r X)) (D.signal f β 0) =
      N.eval _ ((D.ordinary ∅).run β 0 (unit G u r X))
        (current D f β (Label.start z)) +
      ∑ i : ↥V, N.eval _ (D.marked.run β 0 ∅ i (p i) (unit G u r X))
        (printed D f β ((Label.start z).add i (p i))) := by
  rw [Route.Body.record,Patch.total_eval]
  simp only [Route.Body.initial,Label.start,compl_empty]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  refine sum_eq_single_of_mem (p i) (mem_univ _) fun y _ hy => ?_
  change N.eval _ _ (printed D f β ((Label.start z).add i y)) = 0
  rw [unmatched D f p hf z hβ i hy,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
