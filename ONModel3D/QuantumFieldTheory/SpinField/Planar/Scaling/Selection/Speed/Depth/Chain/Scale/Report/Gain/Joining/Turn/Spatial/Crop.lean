module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cropped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Graph

/-! Transport the actual single-site projection without extending the fitted graph beyond its original cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Slot (ValidLocal Room)
open Acceleration.Menu (restrictLabel measurable_restrict clip clip_point Size Fits wordGraph retained)
variable {v γ : ℝ}

open Acceleration.Menu (graph fold_apply)
open Letter.Period.Magnetic.Placement (Layout)
variable {m j n : ℕ} (h : Room F u η γ) (b : Size F r j n)
include b

theorem crop_graph [Fintype κ] (hf : ∀ i, Fits F u r m j n (F.ends.inner i))
    (Y : Fin 2 → Mass F u) (a : κ → ℝ) :
    Support.toSingle r (crop (r/2) (graph h r m j n Y a)) =
      clip (r/2) r (graph h r m j n Y a) := by
  simp only [Acceleration.Menu.graph,fold_apply,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (Finset.sum_congr rfl fun j _ =>
    congrArg (_ • ·) ?_)
  rw [wordGraph,dite_eq_left (hf j)]
  exact crop_assembled h b (hf j) _

theorem cropped_pair [Fintype κ] (hf : ∀ i, Fits F u r m j n (F.ends.inner i))
    (Y : Fin 2 → Mass F u) {x y : κ → ℝ}
    (hx : Same η (Cube.push g (graph h r m j n Y x)) (graph h r m j n Y y)) :
    Paired η g (clip (r/2) r (graph h r m j n Y x)) (clip (r/2) r (graph h r m j n Y y)) := by
  rw [← crop_graph h b hf,← crop_graph h b hf]
  exact (crop_acts hx _).single _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
