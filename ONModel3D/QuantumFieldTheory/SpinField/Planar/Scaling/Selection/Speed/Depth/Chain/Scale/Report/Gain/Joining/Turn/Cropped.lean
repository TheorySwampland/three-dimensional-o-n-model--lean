module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Fold

/-! On the actual finite column every assembled input survives restriction. Consequently its registered source is the singleton associated to the cropped graph. -/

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

theorem crop_assembled {p : Flow.Pattern} (hf : Fits F u r m j n p)
    (x : Fin p.size → Mass F u) :
    Support.toSingle r (crop (r/2) (hf.layout.product η h.fit.one h.upper x)) =
      clip (r/2) r (hf.layout.product η h.fit.one h.upper x) := by
  apply N.ext
  intro f
  let z := N.tensor (Local F u) p.size x
  change N.eval _ (Support.toSingle r (crop (r/2) (hf.layout.move η h.fit.one h.upper z))) f =
    N.eval _ (clip (r/2) r (hf.layout.move η h.fit.one h.upper z)) f
  rw [Support.toSingle,crop,clip,N.eval_reindex,N.eval_push,N.eval_reindex,Layout.move,
    N.eval_push,N.eval_push]
  refine congrArg (N.eval _ z) (Network.Table.ext fun a => ?_)
  rw [N.pull_apply,N.pull_apply,N.pull_apply,N.pre_apply,N.pre_apply,
    keep,ite_eq_left (retained b h hf a),one_mul]
  rfl

theorem clipped [Fintype κ] (hf : ∀ i, Fits F u r m j n (F.ends.inner i))
    (Y : Fin 2 → Mass F u) (a : κ → ℝ) (hx : Fixed η (graph h r m j n Y a)) (g : Group3) :
    Paired η g (clip (r/2) r (graph h r m j n Y a)) (clip (r/2) r (graph h r m j n Y a)) := by
  have he : Support.toSingle r (crop (r/2) (graph h r m j n Y a)) =
      clip (r/2) r (graph h r m j n Y a) := by
    simp only [Acceleration.Menu.graph,fold_apply,map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (Finset.sum_congr rfl fun j _ =>
      congrArg (_ • ·) ?_)
    rw [wordGraph,dite_eq_left (hf j)]
    exact crop_assembled h b (hf j) _
  rw [← he]
  exact (crop_acts (hx g) _).single _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
