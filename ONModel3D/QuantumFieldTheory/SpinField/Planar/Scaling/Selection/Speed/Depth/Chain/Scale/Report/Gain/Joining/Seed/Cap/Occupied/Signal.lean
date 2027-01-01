module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reversed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial

/-! Use the activated signal of the physical trial. Its original
trace labels give the support, even when source sites repeat in
the separate operations of the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reversed

open Finset Network Network.Flow MeasureTheory Critical Reference
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Route.Trace (Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)
open scoped Classical

variable {κ A I Z : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a b : Wide} {B C K u r τ : ℝ}
    {T : Tilt A} {Y : Sensor (Field 2) A} {μ : FieldLaw 2}
    {c : Columns A F u r θ} {z : Z}
    {P : Kernels I Z F u r T.zone η θ B C K}
    {R : Reading (Label.State I Z F u r T.zone)}
    {ha : η.val < a.val} {hab : a.val < b.val} {hb : b.val < θ.val}
    (hy : T.base = Y.draw μ)
    (ho : Observes T c z R T.zone (entries T.base T.zone))
    (hs : TrialSignal T c z P R ha hab hb (entries T.base T.zone) T.zone τ)

def trial : Reversed T Y μ τ where
  κ := κ
  F := F
  W := Route.Trace.State I Z F u r T.zone
  η := b
  θ := θ
  cost := B+K
  registry := (Route.Trace.record P).tighten (ha.trans hab) hb
  sites := tracked
  finite := measurable_tracked
  read := Shield.Frontier.Letter.Activation.Record.signal T R
  menu := c.source I z T.zone
  atomic _ hs p := (ho _ hs p).trans (partial_atom hy hs p)
  account := hs.account _ Subset.rfl

theorem trial_table :
    (trial hy ho hs).table = trialRead T c z P R (ha.trans hab) hb T.zone τ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reversed
end
