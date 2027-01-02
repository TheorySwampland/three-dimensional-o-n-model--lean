module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pulse.Channel

/-! Read the real first derivative of the finite signal at the unmodified vacuum price. -/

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

include hf in
theorem signal (ha : η.val < a.val) (ha' : a.val < θ.val)
    (hβ : a.val ≤ β.val) (hβ' : β.val ≤ θ.val) :
    N.eval _ (vacuum β (Route.Body.initial (↥V) z G u r X)) (D.signal f β 1) =
      Slot.price G β.val empty * N.eval _ ((D.ordinary ∅).run β 0 (unit G u r X))
        (current D f β (Label.start z)) +
      ∑ i : ↥V, Slot.price G β.val empty *
        N.eval _ (D.marked.run β 0 ∅ i (p i) (unit G u r X))
          (printed D f β ((Label.start z).add i (p i))) := by
  let w := Route.Body.initial (↥V) z G u r X
  have hm := (D.record.generated ha ha' _ D.natural (D.record.seed_matches f)).2 β hβ hβ' 0 w
  change (∑ i ∈ range (0+1), N.eval _ (D.record.run β i w)
    (D.signal f β (0-i))) = ((0+1:ℕ):ℝ) * D.signal f β (0+1) w at hm
  simp only [zero_add,range_one,sum_singleton,tsub_zero,Nat.cast_one,one_mul] at hm
  rw [vacuum,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul,price_empty,← mul_sum,← mul_add]
  exact congrArg (Real.exp β.val * ·)
    (hm.symm.trans (channel D f p hf z (ha.le.trans hβ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
