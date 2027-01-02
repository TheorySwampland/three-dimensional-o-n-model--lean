module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Agree

/-! Prices change at the exterior test without changing the physical value. A letter pays its own price once in this calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory Filter
open Acceleration.Start.Transfer
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    {a β χ : Wide} {z : Site}

local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 1100000

theorem load_reprice (ha : a.val ≤ χ.val) (hb : β.val ≤ χ.val)
    (hz : z ∈ X) (hv : v ≤ u) (m : Space F v r {z}) {f g : Obs}
    (he : ∀ y : Fiber F u r X, Slot.price F a.val y.val * f y = Slot.price F β.val y.val * g y)
    (w : Fiber F u r X) :
    Slot.price F a.val w.val * loadLetter a χ m f w =
      Slot.price F β.val w.val * loadLetter β χ m g w := by
  rw [load_value,load_value]
  refine Band.attach_agree (first := false) m w.property hv hz (Or.inr ⟨ha,hb⟩)
    (Shell.test (fixed f) z) (Shell.test (fixed g) z) ?_
  intro q hq
  rw [Shell.test_eq _ _ hq,Shell.test_eq _ _ hq,fixed_apply,fixed_apply]
  exact he ⟨q,hq⟩

theorem collect_reprice (ha : a.val ≤ χ.val) (hb : β.val ≤ χ.val)
    (hV : V ⊆ X) (hv : v ≤ u) (U : ∀ i : ↥V, Space F v r {i.val}) (l : List ↥V)
    {f g : Obs}
    (he : ∀ y : Fiber F u r X, Slot.price F a.val y.val * f y = Slot.price F β.val y.val * g y)
    (w : Fiber F u r X) :
    Slot.price F a.val w.val * collect a χ U l f w =
      Slot.price F β.val w.val * collect β χ U l g w := by
  induction l generalizing f g with
  | nil => exact he w
  | cons i l ih => exact ih (load_reprice ha hb (hV i.property) hv (U i) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
