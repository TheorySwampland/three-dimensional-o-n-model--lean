module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Program

/-! A single common neighborhood allows every stationary
contact kernel of the reserved cost at the moving center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network Network.Flow
open Start.Local (Coefficients)
open Start.Local.Coefficients (Values)

open Support (Fiber)
open Precision.Seed (Bare)
open Precision.Seed.Bare (Rooted)
open Precision.Count (Connected)
open Letter.Period.Magnetic (N)
open Start.Local (Row)
open scoped Classical
variable {κ ι : Type} {F : Frame κ} {u r H C B K t c δ : ℝ} {η θ : Wide}
    {X : Finset Site}
set_option maxHeartbeats 160000

open Acceleration.Euclidean (Program Schedule)
open Precision.Seed.Bare.Rooted (discounted)
variable {U T b M : ℝ} {f : ℝ → Values F} {s : ℝ≥0}
    (h : η.val < θ.val) (p : Start.Local.Placement F (r*(1/2+δ)) r U T b)
    (hc : 1 ≤ c) (d : Center f M s) (C L : ℝ) (hH : 0 ≤ H)


def mixed (E : Rooted F (r*(1/2+δ)) r H η θ K) : Program F r H δ η θ C :=
  program C L hH (fun J t => (discounted h p hc (d.values t) H).add J) E

def mixed_schedule (E : Rooted F (r*(1/2+δ)) r H η θ K) :
    Schedule (mixed h p hc d C L hH E) :=
  schedule C L hH (fun J t => (discounted h p hc (d.values t) H).add J) E
    (fun J k => (discounted h p hc (d.pieces k) H).add (fixed J k)) d.scale
    ((runs h p hc d H).mono fun _ ht => ⟨ht.1,fun J => ht.2.add (fixed_runs J _)⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
