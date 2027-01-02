module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pulse.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Payment

/-! Price the explicit letter derivative on the actual initial vacuum. The passive graph after the hit is the sole nonempty input to the current. -/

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

open Route.Band (front cash enlarge cash_at)
open Acceleration.Start.Transfer.Shell (test test_eq)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo (join_blank)
variable {v : ℝ} {χ : Wide}

theorem front_empty (hχ : θ.val < χ.val) (hβ : β.val ≤ θ.val) (hv : v ≤ u)
    {i : Site} (hi : i ∈ X) (T : Table.Map (Site × Fiber G u r X))
    (q : Fiber G v r {i}) :
    Slot.price G χ.val q.val * cash hχ hv (front β θ empty i T) q =
      Slot.price G β.val q.val *
        T (i,⟨q.val,q.property.enlarge hv (singleton_subset_iff.mpr hi)⟩) := by
  have hp : FreePair G.protect G.ratio.val empty q.val := fun j => Fin.elim0 j
  rw [cash_at]
  refine (Route.Band.paste_exact (first := true) (w := empty) hβ (Acceleration.Start.Transfer.Shell.test T i)
    (enlarge G r i hv q)).trans ?_
  change Route.Band.permit G empty q.val *
    (Slot.price G β.val (Flow.join q.val empty) * Acceleration.Start.Transfer.Shell.test T i (Flow.join q.val empty)) = _
  rw [Route.Band.permit,ite_eq_left hp,one_mul,join_blank,
    Acceleration.Start.Transfer.Shell.test_eq T i (q.property.enlarge hv (singleton_subset_iff.mpr hi))]

include hf in
theorem front_letter (hV : V ⊆ X) (hχ : θ.val < χ.val) (h₀ : η.val ≤ β.val)
    (hβ : β.val ≤ θ.val) (hv : v ≤ u) (i : ↥V) (q : Fiber G v r {i.val}) :
    Slot.price G χ.val q.val * cash hχ hv (front β θ empty i.val
      (current D f β ((Label.start z).add i (p i)))) q =
      H {i} ⟨q.val,q.property.enlarge hv (singleton_subset_iff.mpr (hV i.property))⟩
        (p ∘ place V {i}) := by
  rw [front_empty hχ hβ hv (hV i.property),current,N.pre_apply]
  exact matched D f p hf z h₀ i
    ⟨q.val,q.property.enlarge hv (singleton_subset_iff.mpr (hV i.property))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
