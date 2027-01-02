module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Weight

/-! The fixed and hollow columns of the bordered systems on the actual signed table. -/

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

set_option maxHeartbeats 900000
variable (hX : Covariant sp e (Kernel.rear F))

include hp hf hq hi ht hX

include ha in
theorem fixed [Nonempty κ] (g : Group3) (c : Fin 2) :
    rotate sp e g (fun a => (F.fixed T s.motor.zeroth s.motor.zeroth_weight).form W (a,c)) =
      g.2.sign c • (fun a => (F.fixed T s.motor.zeroth s.motor.zeroth_weight).form W (a,g.2.perm c)) := by
  simp only [hq.fixed_form s.motor.zeroth s.motor.zeroth_weight]
  exact Row.colour (w := fun i => F.topWord i unit.2) (u := F.ends.left)
    (fun i => F.topWord_plain i unit.2) hX
    (fun k i j he => Rigid.signs_eq k hf ((hf.outer i).legal _) ((hf.outer j).legal _) he)
    (fun i b => (F.husks T s.motor.zeroth s.motor.zeroth_weight).form W (F.sample T i b))
    (fun k i j he => Endpoint.point hp hf hq ha hi ht s.motor.zeroth s.motor.zeroth_weight he) g c

theorem hollowed (o : F.Tables) (g : Group3) :
    rotate sp e g (fun a => (F.hollowed o).form W (a,0)) =
      fun a => (F.hollowed o).form W (a,0) := by
  simp only [hq.hollowed_form]
  exact Row.scalar (w := fun i => F.topWord i unit.2) (u := F.ends.left)
    (fun i => F.topWord_plain i unit.2) hX
    (fun k i j he => Rigid.signs_eq k hf ((hf.outer i).legal _) ((hf.outer j).legal _) he)
    (fun i => (F.crest o i false).form W (vacant,unit))
    (fun k i j he => Endpoint.crown hp hf hq hi ht o he) g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral
end
