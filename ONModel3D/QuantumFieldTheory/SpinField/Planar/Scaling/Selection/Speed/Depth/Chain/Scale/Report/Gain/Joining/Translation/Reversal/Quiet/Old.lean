module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Stage

/-! Separate operations on existing legs from the bulk integration that can create a genuinely new site. -/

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

def onLegs (X : Finset Site) :=
  ((A.stage.contact.bare hs hc hw r X).add
    (Drift.bare G u r X A.stage.drift hw A.stage.drift_one)).add
    (Shell.bare A.stage.shell (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one X)

def volumeRow (hD : MeasurableSet D) (X : Finset Site) :=
  Bulk.bare hb hD A.stage.bulk (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one X

def correction (X : Finset Site) :=
  Seam.bare A.expansion A.positive A.law hw A.one X

theorem onLegs_natural (X : Finset Site) : (onLegs A h hs hw X).Natural := by
  unfold onLegs
  apply Bare.Natural.add
  · apply Bare.Natural.add
    · exact Bare.contact hs A.stage.contact hc hw r X
    exact Transfer.natural _ fun {_ _} _ _ => Drift.balance A.stage.drift hw A.stage.drift_one
  exact Shell.natural A.stage.shell _ _ hw A.stage.shell_one X

theorem volumeRow_natural (hD : MeasurableSet D) (X : Finset Site) :
    (volumeRow A h hs hb hw hD X).Natural :=
  Bulk.natural hb hD A.stage.bulk _ _ hw A.stage.bulk_one X

theorem correction_natural (X : Finset Site) : (correction A hw X).Natural :=
  Seam.natural A.expansion A.positive A.law hw A.one X

theorem decomposed (hD : MeasurableSet D) (X : Finset Site) :
    A.bare h hs hb hw hD X =
      ((onLegs A h hs hw X).add (volumeRow A h hs hb hw hD X)).add (correction A hw X) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
