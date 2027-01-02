module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pairing

/-! The physical reading with the common small-ball report at every old endpoint. The new bulk position still uses its actual lattice cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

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
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Transfer.RealArc (column sampled)
open Acceleration.Start.Local (region)

def driftAt (δ : ℝ) (w : Fiber G u r X) (V : Site → Values) :=
  ∑ m ∈ range w.val.1, if IsPoint w.val m then V (atPoint δ m w) w.val else 0

def response (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (b δ : ℝ)
    (D : Set (Flow.Family × Network.Volume.Space)) (z : ℝ)
    (a : Wide) (w : Fiber G u r X) (V : Site → Values) :=
  (∑ i : Contact.Key G d,
    Contact.exterior s.motor (Contact.raw F o a₀ x z) V (v z)
      (Contact.move e.ends i.1) i.2 (fun m => atPoint δ m w) w.val) +
  RealArc.drift s.motor a₀ x v z * driftAt δ w V +
  (∑ m ∈ range w.val.1, if IsPoint w.val m then
    Transfer.Shell.raw G T (Contact.raw F o a₀ x z) (V (atPoint δ m w))
      (column e s v z) (RealArc.matrix e s z) (sampled (RealArc.shrink s) a₀ x z)
      (sampled (RealArc.shell s) a₀ x z) (a,m,w.val) else 0) +
  (∫ y' in region r X, Bulk.display G T b r D (Contact.raw F o a₀ x z) V
    (column e s v z) (RealArc.matrix e s z) (sampled (RealArc.shrink s) a₀ x z) w.val y') +
  ∑ m ∈ Room.markSet w.val, Seam.Actual.all e s v z (a,m,w.val) (V (atMark δ m w))

def reported (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (b δ : ℝ)
    (D : Set (Flow.Family × Network.Volume.Space)) (a : Wide) (w : Fiber G u r X)
    (f : Table.Map (Site × Fiber G u r X)) (z : ℝ) :=
  Transfer.amount c w.val * response e s v b δ D z a w (Component.net c a f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
