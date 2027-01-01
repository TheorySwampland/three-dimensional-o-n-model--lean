module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FitTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Trial

/-! Permute fitted words under an arbitrary unordered normal observation. -/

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

theorem shift_product {k : ℕ} {T S : Letter.Period.Magnetic.Placement.Layout F u u k}
    (h : Room F u η γ) (hm : Moves S T g) (Y : Fin k → Mass F u) :
    Same η (Cube.push g (S.product η h.fit.one h.upper Y))
      (T.product η h.fit.one h.upper (fun i => Cube.push g (Y i))) := by
  intro R ht hp
  have hx : Spatial.Matches T S g⁻¹ (Equiv.refl _) := by
    refine ⟨fun i => ?_,fun i => hm.scale i⟩
    rw [← hm.center]
    exact (show point_linear (g⁻¹).1 (point_linear g.1 (S.center i)) = S.center i by
      simpa using Cube.cancel_point g.1⁻¹ (S.center i)).symm
  simpa only [Cube.action,inv_inv,Equiv.refl_apply] using hx.product h ht hp Y

theorem shape_word (hf : Fits F u r m j n p) (hq : Fits F u r m j n q)
    (he : shape F p = shape F q) :
    Same η (wordGraph h p r m j n V) (wordGraph h q r m j n V) := by
  intro R ht hp
  have hu := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) h.lower
  obtain ⟨e,ha,hb⟩ := Experiment.Price.enumerate hu hf hq he
  have hx : Spatial.Matches hq.layout hf.layout 1 e := by
    refine ⟨fun i => ?_,fun _ => rfl⟩
    rw [point_linear_apply,show (1 : Group3).1 = 1 from rfl,map_one]
    exact congrArg (location r (scale F j).val m) (ha i)
  rw [wordGraph,wordGraph,dite_eq_left hf,dite_eq_left hq]
  have hc : (V ∘ p.color) ∘ e = V ∘ q.color := funext fun i => congrArg V (hb i)
  rw [← hc]
  simpa only [Cube.action,inv_one,Cube.push_one,Function.comp_def] using
    hx.product h ht hp (V ∘ p.color)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
