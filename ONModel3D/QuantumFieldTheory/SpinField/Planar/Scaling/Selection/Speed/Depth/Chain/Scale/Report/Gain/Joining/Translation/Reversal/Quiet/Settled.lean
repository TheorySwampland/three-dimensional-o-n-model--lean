module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Price

/-! Keep the contact, drift, shell and seam insertions in full and register only the site of a new bulk application. -/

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

def settled (hD : MeasurableSet D) (X : Finset Site) :
    Bare G u r X a₀ θ (Stage.rate G T b r d M + m₁) :=
  (((onLegs A h hs hw X).quiet).add (volumeRow A h hs hb hw hD X)).add
    (correction A hw X).quiet

theorem settled_natural (hD : MeasurableSet D) (X : Finset Site) :
    (settled A h hs hb hw hD X).Natural :=
  Bare.Natural.add _ (Bare.Natural.add _ (Bare.quiet_natural _ (onLegs_natural A h hs hw X))
    (volumeRow_natural A h hs hb hw hD X))
      (Bare.quiet_natural _ (correction_natural A hw X))

theorem settled_forget (hD : MeasurableSet D) (X : Finset Site)
    (a : Wide) (i : ℕ) (w : Fiber G u r X) (f : Table.Map (Fiber G u r X)) :
    N.eval _ ((settled A h hs hb hw hD X).run a i w) (N.pre Prod.snd measurable_snd f) =
    N.eval _ ((A.bare h hs hb hw hD X).run a i w) (N.pre Prod.snd measurable_snd f) := by
  rw [decomposed A h hs hb hw hD X]
  simp only [settled,Bare.add,map_add,_root_.add_apply,Bare.quiet_forget]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
