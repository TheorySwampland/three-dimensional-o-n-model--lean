module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Stage

/-! The entire physical kernel, including the seam and every registered insertion, agrees across the two boxes on this chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
    (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)
    (hv : X ⊆ V) (hy : X ⊆ Y) (cv : Collar u r X V) (cy : Collar u r X Y)

include cv cy

set_option maxHeartbeats 800000 in
theorem neighbor (hD : MeasurableSet D) :
    Across hv hy (A.bare h hs hb hw hD V) (A.bare h hs hb hw hD Y) := by
  have hp := (of_fit hs.fit).pos
  unfold Seam.Full.bare Stage.bare
  exact ((((across_contact A.stage.contact hs hc hb.spacing cv cy hw).across.add
    (across_drift hp hb.spacing cv cy A.stage.drift hw A.stage.drift_one).across).add
    (across_shell hp hb.spacing cv cy A.stage.shell
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one).across).add
    (across_bulk hb hD A.stage.bulk
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
      (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one)).add
    (across_seam hp hb.spacing cv cy A.expansion A.positive A.law hw A.one).across

theorem compatible :
    Activation.Record.Scope (record (full A h hs hb hw R E hC hτ V))
      (shrink (full A h hs hb hw R E hC hτ Y) hy) tracked tracked (nest hv) X := by
  refine bridge _ _ (fun S => neighbor A h hs hb hw hv hy cv cy (R.measurable S none)) ?_
  intro S i z
  exact across_bulk hb (R.measurable S (some i)) (E z i).expansion hτ (E z i).law hw hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
