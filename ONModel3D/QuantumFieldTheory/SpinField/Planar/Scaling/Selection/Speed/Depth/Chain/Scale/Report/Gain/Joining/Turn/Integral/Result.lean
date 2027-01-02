module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Density

/-! Signed covariance for all four columns of the two real bordered endpoint systems at the same measured table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Network.Flow.Frame (unit)
open Calibration.Symmetry
open Calibration.Parent.Seed
open Critical
open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Eliminate (low)
open Mark.Group.Band (Covariant)
open Experiment.Price (rotate)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open scoped Classical
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {F : Frame κ} {T : Tuning κ} {V W : Flow.Family → ℝ} {o : F.Tables} {d : ℕ}
    (s : F.Solvable ι T d o V)
    (hp : Slot.Placement F (1/3)) (hf : Fit F)
    (hq : F.Paid T F.bound) (ha : Room.Ample F T F.bound)
    (hi : Place.Invariant F W) (ht : Cube.Preserves F W)

open Acceleration.Start
open Transfer.RealArc (atoms dual)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable (hX : Covariant sp e (Kernel.rear F))
    (hY : Covariant sp e (Mark.column F ℝ))
    (hs : Physical.Sums (atoms s) rfl W)
    (hD : Kernel.PairInvariant F ((dual s).form W))
    (hd : ∀ z, Turn.Column.uniform F (Physical.column (atoms s) W z))

include hp hf ha hi ht hs hD hd

theorem respects : Sphere.Respects T s.density W := by
  intro R w v hw hv he y hy l
  exact density s hp hf ha hi ht hs hD hd R hw hv he hy l

include hq hX in
theorem source [Nonempty κ] (g : Group3) (c : Fin 2) (l : Fin d) :
    rotate sp e g (fun a => (F.source T s.density rfl s.motor.zeroth rfl).form W (a,c,l)) =
      g.2.sign c • (fun a =>
        (F.source T s.density rfl s.motor.zeroth rfl).form W (a,g.2.perm c,l)) :=
  source_of hp hf hq ha s.density rfl (respects s hp hf ha hi ht hs hD hd)
    hX s.motor.zeroth rfl g c l

include hY in
theorem tail (g : Group3) (l : Fin d) :
    rotate sp e g (fun a => ∑ i, F.ends.right a i * (F.tail T s.density rfl).form W (i,l)) =
      fun a => ∑ i, F.ends.right a i * (F.tail T s.density rfl).form W (i,l) :=
  tail_of hp hf ha s.density rfl (respects s hp hf ha hi ht hs hD hd) hY g l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral
end
