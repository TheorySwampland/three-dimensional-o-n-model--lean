module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Parents
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near

/-! Passing the packed word through the final positive rule and restricting to the rim gives the actual base report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference Critical
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open Radial.Magnetic.Word.Cluster (Cell)
open Recovery.Layer.Band.Tree (index_iff combine)
open scoped Classical

variable {a : Cell} {h d N m : ℕ} {S : Finset Site}

open Recovery.Letter (Word)
open Meet.Reading (project)
open Radial.Magnetic.Word.Track (report Sides)
open Radial.Magnetic.Word.Random (Kernel)
open Radial.Magnetic.Word.Latent (triple outcome)
open Trace (Local)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open MeasureTheory

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {V W : Finset Site} {K : Channel (width m) A}
    {F : Kernel (Trace.Pattern A S) I}
    {G : Kernel (Trace.Pattern A S × Trace.Pattern A (a.rim h)) J}

omit [Fintype A] in
theorem project_crop (hw : W ⊆ V) (hm : StatisticalMechanics.move 0 W ⊆ V) :
    (Carrier.Balance.crop hm : Trace.Pattern A V → _) = project hw := by
  funext x i
  exact congrArg x (Subtype.ext (zero_add i.val))

omit [Fintype A] in
theorem batch_restrict {C : Type} [Fintype C] (hw : W ⊆ V) (K : A → Law C)
    (x : Trace.Pattern A V) (f : Trace.Pattern C W → ℝ) :
    (batch K x).mean (fun y => f (project hw y)) =
      (batch K (project hw x)).mean f := by
  have hm : StatisticalMechanics.move 0 W ⊆ V := by rw [Carrier.Tier.move_zero]; exact hw
  have he := (Carrier.Balance.batch_crop hm K x).mean f
  rw [project_crop hw hm,project_crop hw hm] at he
  exact he

theorem reported (hc : Meet.Mixing.Interior K)
    (hs : S ⊆ Block.region 0 m V) (hw : a.rim h ⊆ V) (ha : K.support (a.rim h) ⊆ S)
    (x : Trace.Pattern A (Block.region 0 m V)) (f : Trace.Pattern A (a.rim h) → ℝ) :
    (batch (Meet.Terminal.rule hc 0) (Trace.pack m V x)).mean
      (fun y => f (project hw y)) =
      apply (Radial.Magnetic.Word.Track.report ha) (project hs x) f := by
  rw [batch_restrict hw]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
