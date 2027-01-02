module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Settled

/-! Cut the bulk region while retaining the complete existing-leg correction. The same original price bounds cover the smaller register. -/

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

theorem settled_cost (hD : MeasurableSet D) (hYX : Y ⊆ X) :
    Small Y (settled A h hs hb hw (measured r Y hD) X) :=
  ((Bare.quiet_cost _ (onLegs_cost A h hs hw X Y)).add
    (cost_bulk hb hD A.stage.bulk (NNReal.coe_pos.mp
      ((norm_nonneg t).trans_lt A.stage.bulk_small))
      (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one hYX)).add
        (Bare.quiet_cost _ (seam_cost A hw X Y))

theorem settled_silent (hD : MeasurableSet D) (X : Finset Site) :
    SilentAt (settled A h hs hb hw (measured r ∅ hD) X) :=
  ((Bare.quiet_empty _ (onLegs_empty A h hs hw X)).add
    (silent_bulk hb hD A.stage.bulk (NNReal.coe_pos.mp
      ((norm_nonneg t).trans_lt A.stage.bulk_small))
      (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one)).add
        (Bare.quiet_empty _ (seam_silent A hw X))

theorem settled_agree (hD : MeasurableSet D) :
    EqualOn Y (settled A h hs hb hw hD X) (settled A h hs hb hw (measured r Y hD) X) := by
  intro a ha hd i w f hf
  have he : EqualOn Y (volumeRow A h hs hb hw hD X)
      (volumeRow A h hs hb hw (measured r Y hD) X) :=
    agree hb hD A.stage.bulk _ _ hw A.stage.bulk_one
  simp only [settled,Bare.add,map_add,_root_.add_apply,he a ha hd i w f hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
