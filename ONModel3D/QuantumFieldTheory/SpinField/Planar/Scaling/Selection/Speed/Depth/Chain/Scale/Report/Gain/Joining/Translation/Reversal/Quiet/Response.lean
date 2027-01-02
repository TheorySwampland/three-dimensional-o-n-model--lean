module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Formula

/-! The old-leg correction is averaged at a fixed physical test and the new bulk response retains the original location. -/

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
    (A : Seam.Full e s hK hc v u r M m₁ 0)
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
open Calibration.Parent.Seed.Shell (shell atSite)
open Slot (price price_pos)
open Residue (Expands)
variable {a : Wide}

def physicalAt (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (b : ℝ)
    (D : Set (Flow.Family × Network.Volume.Space)) (a : Wide) (w : Fiber G u r X)
    (f : Table.Map (Site × Fiber G u r X)) (z : ℝ) :=
  Transfer.amount c w.val * Seam.Full.response e s v b D z a w (values G a c f)

def reported (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (b : ℝ)
    (D : Set (Flow.Family × Network.Volume.Space)) (a : Wide) (w : Fiber G u r X)
    (f : Table.Map (Site × Fiber G u r X)) (z : ℝ) :=
  physicalAt e s v b D a w f z - physicalAt e s v b ∅ a w f z +
    ((shell X).card : ℝ)⁻¹ * ∑ k ∈ shell X, physicalAt e s v b ∅ a w (atSite k f) z

theorem evaluated (hD : MeasurableSet D) (ha : a₀.val ≤ a.val)
    (w : Fiber G u r X) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ f : Table.Map (Site × Fiber G u r X),
      HasSum (fun j => z^j * (Slot.price G a.val w.val *
        N.eval _ ((A.bare h hs hb hw hD X).run a j w) f)) (physicalAt e s v b D a w f z) := by
  filter_upwards [A.forward h hs hb hw hD] with z hz f
  simpa only [RootPair,zero_add,physicalAt] using
    hz ha w f (values G a c f) (values_read f hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
