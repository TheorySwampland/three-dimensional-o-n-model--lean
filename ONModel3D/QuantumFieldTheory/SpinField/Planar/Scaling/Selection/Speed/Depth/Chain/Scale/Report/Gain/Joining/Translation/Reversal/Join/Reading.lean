module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Signed

/-! Read the same priced magnetic table at the initial parameter and after any choice of registered letters. Only the support disjoint from the unassigned letters is tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space Carrier)
open Translation.Reversal.Monomial (Responses place unassigned)
open Translation.Reversal.Origin (onChart)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Shield.Frontier.Letter.Activation.Record.Arc (change_value)
open scoped Classical Topology

variable {κ Z : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    {a η χ : Wide} {o : F.Tables} {z : ℝ → Table.Map F.Tone}
    (hA : 1 ≤ F.protect) (hu : u ≤ 1)
    (h₀ : z 0 = F.slice o η.width) (hz : AnalyticAt ℝ z 0)
    (ha : η.val ≤ a.val)
local notation "value₀" => Flow.value F.cost F.period_pos o η.width
set_option maxHeartbeats 900000

structure MeasuredPins (a χ : Wide) (p : ↥V → Z) (H : Responses F u r X V Z)
    (U : ∀ i : ↥V, Space F v r {i.val}) (f : Table.Map (Fiber F u r X)) : Prop where
  symmetric : Symmetric a (fixed f)
  value : ∀ (J : Finset ↥V) (l : List ↥V), l.Nodup → (∀ i, i ∈ l ↔ i ∉ J) →
    ∀ Y : Finset Site, Disjoint (unassigned V J) Y → Y ⊆ X →
    ∀ w : Fiber F u r X, Carrier F u r Y w.val →
      Slot.price F a.val w.val * collect a χ U l f w = H J w (p ∘ place V J)

include h₀ hz ha in
theorem chart_at_zero (w : Fiber F u r X) :
    Slot.price F a.val w.val * onChart hA hu r X η a o z 0 w = value₀ w.val := by
  rw [onChart,change_value hA hu ha]
  have he := (Translation.Reversal.Direct.Stack.matched η hz h₀).self_of_nhds
  rw [h₀,F.put_slice] at he
  exact he _

include h₀ hz ha in
theorem chart_symmetric (hi : Place.Invariant F value₀) (r : ℝ) (X : Finset Site) :
    Symmetric a (fixed (onChart hA hu r X η a o z 0)) := by
  intro i w z' hw hv he
  rw [Component.paid,Component.paid,dite_eq_left hw,dite_eq_left hv,
    fixed_apply,fixed_apply,chart_at_zero hA hu h₀ hz ha ⟨w,hw⟩,chart_at_zero hA hu h₀ hz ha ⟨z',hv⟩]
  exact Translation.Reversal.Direct.Joint.same_nodes hi ⟨hw.1,hw.2.1⟩ ⟨hv.1,hv.2.1⟩ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
