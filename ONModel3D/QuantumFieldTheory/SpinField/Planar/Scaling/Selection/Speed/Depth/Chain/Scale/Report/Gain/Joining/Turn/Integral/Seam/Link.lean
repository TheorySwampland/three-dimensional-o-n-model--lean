module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Identity

/-! The measured change of the inverse inherits the two independent endpoint tests from the same calibrated dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Calibration.Parent.Seed.Kernel (PairInvariant)
open Rigid (pairNodes pairSign transformed turning)
open Acceleration.Start.Transfer (Pair)

theorem Covariance.link (H : Covariance M W) (k : Fin d) :
    PairInvariant F (fun i => M.linkRow.form W (i,k)) := by
  refine derivative_fixed M W H.ample H.fit H.dual k ?_
    (fun g a b h => H.pair g a b h k)
  intro a b h
  have he : transformed 1 (pairNodes F a) = pairNodes F b := by
    unfold transformed
    rw [fixed_nodes,fixed_nodes,h]
  have hh := H.pair 1 a b he k
  rw [pairSign,sign_one,sign_one,one_mul,one_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
