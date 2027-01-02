module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Names
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Reading

/-! The test of the initial slot agrees with the physical table on every reachable inverse state. Both tests retain the entire unvisited tensor. -/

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


variable (hη : η.val ≤ β.val) (hu₁ : u₁ ≤ 1)
    (hr : 0 < r) (hl : r/2 ≤ u) (hg : u+v < r) (hw : u ≤ u₁)
    (hs : V ∪ W ⊆ X)

include hr hl hg hw hs

theorem equal_at (t : ℝ) (w : Front) (h : OnBoard W w)
    (y : Frozen F v r (unassigned V (names V W))) :
    test p hη (hη.trans hβ) (onChart hA hu₁ r (V ∪ W) η η o z t) (w,y) =
      test p (le_refl β.val) hβ (onChart hA hu r X η β o z t) (w,y) := by
  apply mul_left_cancel₀ (frozenPrice_pos χ y).ne'
  apply mul_left_cancel₀ (Slot.price_pos F β.val w.2.val).ne'
  rw [price_test,price_test]
  split
  · have h₁ := joint h hr hl hg hw Subset.rfl y
    have h₂ := joint h hr hl hg le_rfl hs y
    rw [clip,dite_eq_left h₁,clip,dite_eq_left h₂,onChart,onChart]
    let e := Acceleration.Start.Transfer.RealArc.sample F o η z t
    exact (change_value hA hu₁ (le_refl η.val) e ⟨_,h₁⟩).trans
      (change_value hA hu hη e ⟨_,h₂⟩).symm
  rfl

variable (y : ℝ → ∀ i : ↥V, Space F v r {i.val})

theorem compare (t : ℝ) (w : Front) (h : OnBoard W w) :
    N.average (frozen (unfilled (names V W) (y t)))
      (test p hη (hη.trans hβ) (onChart hA hu₁ r (V ∪ W) η η o z t)) w =
    observation p hβ hA hu o z η y t w := by
  rw [observation_select,names_eq h,N.average_apply,N.average_apply]
  refine congrArg (N.eval _ _) (Table.ext fun q => ?_)
  rw [N.slice_apply,N.slice_apply]
  exact equal_at p hβ hA hu o z hη hu₁ hr hl hg hw hs t w h q

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
