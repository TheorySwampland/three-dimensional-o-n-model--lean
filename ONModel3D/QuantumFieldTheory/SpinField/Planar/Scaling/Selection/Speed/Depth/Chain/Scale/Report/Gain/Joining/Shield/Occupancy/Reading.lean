module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Rest

/-! The physical marked table reads every unused moving letter at the same parameter. The formula holds pointwise on all supported joint graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (price_stack)
open Acceleration.Support (Space Carrier Fiber)
open Acceleration.Start.Local (clip measurable_clip)
open Translation.Reversal.Monomial
  (Frozen frozen frozenPrice frozenPrice_pos join join_measurable join_carrier unassigned)
open scoped Classical

variable {κ Z : Type} {F : Frame κ}
    {V X W Y M : Finset Site} {u v r u₁ : ℝ} {η a χ : Wide}

set_option maxHeartbeats 1000000

namespace Entry

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

open Translation.Reversal.Monomial (unfilled frozenLift frozenLift_apply frozenChart)
open Translation.Reversal.Origin (onChart)
open Shield.Frontier.Letter.Activation.Record.Arc (change_value)

variable {β : Wide}
    (p : ↥V → Z) (hβ : β.val ≤ χ.val)
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (z : ℝ → Table.Map F.Tone)

variable (η : Wide) (y : ℝ → ∀ i : ↥V, Space F v r {i.val})

def observation (t : ℝ) : Table.Map Front :=
  ∑ J : Finset ↥V, mask J (N.average (frozen (unfilled J (y t)))
    (test p (le_refl β.val) hβ (onChart hA hu r X η β o z t)))

theorem observation_select (t : ℝ) (w : Front) :
    observation p hβ hA hu o z η y t w =
      N.average (frozen (unfilled w.1.seen (y t)))
        (test p (le_refl β.val) hβ (onChart hA hu r X η β o z t)) w :=
  selected _ w

theorem observation_at (t : ℝ) (w : Front)
    (h : ∀ q : Frozen F v r (unassigned V w.1.seen), Carrier F u r X (Translation.Reversal.Monomial.join w.2.val q)) :
    Slot.price F β.val w.2.val * observation p hβ hA hu o z η y t w =
      if matchesPin p w.1 then
        N.eval _ (frozen (unfilled w.1.seen (y t)))
          (frozenChart hA hu o z (unassigned V w.1.seen) v hβ w.2 η t)
      else 0 := by
  rw [observation_select]
  refine matched p (le_refl β.val) hβ w _ _ _ ?_
  intro q
  rw [frozenChart,frozenLift_apply hβ w.2 _ q (h q),clip,dite_eq_left (h q)]

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
