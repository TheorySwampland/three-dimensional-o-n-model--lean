module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Bulk

/-! Retain the full contact, drift, and shell on the ambient graph. Shrink only the new bulk integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Stage e s hK hc v M t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

theorem stage_agree (hD : MeasurableSet D) :
    EqualOn Y (A.bare h hs hb hw hD X) (A.bare h hs hb hw (measured r Y hD) X) := by
  unfold Stage.bare
  apply EqualOn.prefix
  apply agree

set_option maxHeartbeats 700000 in
theorem stage_cost (hD : MeasurableSet D) (hYX : Y ⊆ X) :
    Small Y (A.bare h hs hb hw (measured r Y hD) X) := by
  unfold Stage.bare
  apply Small.add
  · apply Small.add
    · apply Small.add
      · intro a j
        change Cuts Y (A.contact.rows hs hc r X a j)
        unfold Acceleration.Start.Contact.Plan.rows
        apply Cuts.enlarge
        apply Cuts.total
        intro i
        unfold Acceleration.Start.Contact.Setup.term
        apply Cuts.discount
        apply Cuts.enlarge
        unfold Acceleration.Start.Contact.Setup.correction
        apply Cuts.sum
        intro l
        apply Cuts.point
      intro a j
      exact Cuts.point Y (Drift.point G u r X (A.drift.bound j))
    intro a j
    apply Cuts.point
  exact cost_bulk hb hD A.bulk (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.bulk_small))
    (RealArc.bulk_law e s hc v h hs hb) hw A.bulk_one hYX

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
