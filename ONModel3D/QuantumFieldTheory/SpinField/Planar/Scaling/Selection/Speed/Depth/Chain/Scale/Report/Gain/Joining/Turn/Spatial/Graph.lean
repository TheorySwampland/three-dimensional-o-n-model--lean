module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Color

/-! Covariance of the measured colors and of the actual coordinate palette transports the whole graph, even when the two arguments differ. -/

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

open Slot (Room scale)
open Acceleration.Menu (graph fold_apply wordGraph Fits location)
open Experiment.Price (shape pins Moves ClearAt)
open Letter.Period.Magnetic.Placement (Layout)
open Recovery.Letter.Restart.Symmetry (point_linear point_linear_apply)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {γ : ℝ} {h : Room F u η γ} {m j n : ℕ} {p q : Flow.Pattern}
    {L : Mass F u →L[ℝ] ℝ} (ht : Tested L) (hp : Calibration.Gap.Fan.Permutes η L)
    (V : Fin 2 → Mass F u)

open Eliminate (low)
open Experiment.Price (rotate)
variable {Q : FieldLaw 2} {Δ P : ℝ} [Fintype κ]
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))

theorem graph_rotated (hc : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))
    (hf : ∀ i, Fits F u r m j n (F.ends.inner i)) (hr : ClearAt F r)
    (hs : Spins η V) (g : Group3) (a : κ → ℝ) :
    Same η (Cube.push g (graph h r m j n V a)) (graph h r m j n V (rotate sp e g a)) := by
  intro L ht hp
  rw [← mixed_column ht hp V hf,← Experiment.Price.moved_front sp e hc]
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul,
    Algebra.algebraMap_self,RingHom.id_apply,Acceleration.Menu.graph,fold_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Finset.sum_congr rfl fun z _ =>
    congrArg (_ • ·) (mixed_turn ht hp hs h g (hf z) (hr m j z)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
