module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Empty

/-! Identify the table read after exactly one pin has been activated. A word differing from the prescribed one contributes zero. -/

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

def printed (β : Wide) (y : Label (↥V) Z) :=
  Patch.slice y (D.signal f β 0)

include hf in
theorem printed_at (hβ : η.val ≤ β.val) (y : Label (↥V) Z)
    (w : Fiber G u r X) :
    Slot.price G β.val w.val * printed D f β y w = stamped p H (y,w) := by
  rw [printed,Patch.slice,N.pre_apply,Route.Body.signal,evolution,jet]
  exact (D.record.seed_price f β hβ (y,w)).trans (hf _)

include hf in
theorem matched (hβ : η.val ≤ β.val) (i : ↥V) (w : Fiber G u r X) :
    Slot.price G β.val w.val * printed D f β ((Label.start z).add i (p i)) w =
      H {i} w (p ∘ place V {i}) := by
  rw [printed_at D f p hf hβ]
  have he : ∀ k ∈ ((Label.start z).add i (p i)).seen,
      ((Label.start z).add i (p i)).value k = p k := by simp [Label.start,Label.add]
  rw [stamped,ite_eq_left he]
  rfl

include hf in
theorem unmatched (hβ : η.val ≤ β.val) (i : ↥V) {y : Z} (hy : y ≠ p i) :
    printed D f β ((Label.start z).add i y) = 0 := by
  refine Table.ext fun w => ?_
  apply mul_left_cancel₀ (Slot.price_pos G β.val w.val).ne'
  rw [printed_at D f p hf hβ]
  have he : ¬ ∀ k ∈ ((Label.start z).add i y).seen, ((Label.start z).add i y).value k = p k := by
    intro h
    exact hy (by simpa [Label.add] using h i (mem_insert_self _ _))
  rw [stamped,ite_eq_right he]
  change 0 = _ * (0:ℝ)
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
