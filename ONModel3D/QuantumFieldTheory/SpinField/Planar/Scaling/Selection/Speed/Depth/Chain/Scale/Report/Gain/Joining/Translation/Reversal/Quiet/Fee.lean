module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Silent

/-! Neither correction of existing legs requires the volume of any other cell. Each vanishes on the empty graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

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


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)
open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

theorem onLegs_cost (X Y : Finset Site) : Small Y (onLegs A h hs hw X) := by
  unfold onLegs
  apply Small.add
  · apply Small.add
    · intro a j
      change Cuts Y (A.stage.contact.rows hs hc r X a j)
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
    exact Cuts.point Y (Drift.point G u r X (A.stage.drift.bound j))
  intro a j
  apply Cuts.point

theorem onLegs_empty (X : Finset Site) : SilentAt (onLegs A h hs hw X) := by
  unfold onLegs
  apply SilentAt.add
  · apply SilentAt.add
    · intro a _ _ j
      change Silent (A.stage.contact.rows hs hc r X a j)
      unfold Acceleration.Start.Contact.Plan.rows
      apply Silent.enlarge
      apply Silent.total
      intro i
      unfold Acceleration.Start.Contact.Setup.term
      apply Silent.discount
      apply Silent.enlarge
      unfold Acceleration.Start.Contact.Setup.correction
      apply Silent.sum
      intro l
      apply Silent.point
    intro a _ _ j
    exact Silent.point (Drift.point G u r X (A.stage.drift.bound j))
  intro a _ _ j
  apply Silent.point

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
