module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkKernel

/-! Create a marked row at each Taylor order with the original bulk rate and spatial formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region budget)
open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {u r K b t : ℝ}
    {X Y : Finset Site} {η θ a : Wide}
    {w : Flow.Family} {y : Space} {B : Kernel} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

def rows (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b η θ (x y)) (X : Finset Site) (a : Wide) (n : ℕ) :
    Acceleration.Start.Local.Row F u r X (Bulk.rate F T b r K ^ (n+1)) :=
  (row (law_coeff e hs h n) hb hE a X).enlarge (Bulk.cost_bound hb T e n)


def bare (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b η θ (x y))
    (hw : η.val < θ.val) (hK : 1 ≤ K) (X : Finset Site) :
    Bare F u r X η θ (Bulk.rate F T b r K) :=
  Bare.ofRows hw (Bulk.rate_one F T b r hK) (rows hb hE e hs h X)


variable (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b η θ (x y))
    (hw : η.val < θ.val) (hK : 1 ≤ K)

theorem kernel_eval (ha : η.val ≤ a.val) (n : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((bare hb hE e hs h hw hK X).run a n w) f =
      ∫ y in region r X, Bulk.weight F T b a E w.val y * Bulk.placed (e.z n) F T b a f w.val y :=
  row_eval (law_coeff e hs h n) hb hE ha w f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
