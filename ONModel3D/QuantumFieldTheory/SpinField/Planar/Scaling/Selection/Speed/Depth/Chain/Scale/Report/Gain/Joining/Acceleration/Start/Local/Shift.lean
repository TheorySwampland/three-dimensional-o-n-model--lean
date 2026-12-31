module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Vacant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Affine

/-! Moving the old graph and the integration point together preserves the
cutoff and the test that makes room for an inward arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Letter.Period.Magnetic.Placement renaming translate → moveGraph
open Letter.Period.Magnetic.Initial.Place (Clear)
open Letter.Period.Magnetic.Placement renaming shift → moveItem
open Letter.Period.Magnetic.Placement (first_shift last_shift
  center_shift hole_shift)

theorem cap_translate (b : ℝ) (w : Flow.Family) (y : Space) (x : Point 2) :
    cap b (moveGraph x w) (y + Volume.center x) = cap b w y := by
  have h : Flow.reach (centers (moveGraph x w)) (radii (moveGraph x w))
        (y + Volume.center x) =
      Flow.reach (centers w) (radii w) y := by
    refine iInf_congr fun i => ?_
    change max (dist (y + Volume.center x) (Volume.center (moveItem x (w.2 i)).center))
        (moveItem x (w.2 i)).first = max (dist y (Volume.center (w.2 i).center)) (w.2 i).first
    rw [first_shift,center_shift,show Volume.center ((w.2 i).center + x) =
      Volume.center (w.2 i).center + Volume.center x from rfl,dist_add_right]
  rw [cap,cap,h]
  rfl

theorem tone_translate (F : Frame κ) (T b : ℝ) (w : Flow.Family) (y : Space) (x : Point 2) :
    tone F T b (moveGraph x w) (y + Volume.center x) = tone F T b w y := by
  rw [tone,tone,cap_translate]

theorem vacant_translate (F : Frame κ) (T b : ℝ) (w : Flow.Family) (y : Space) (x : Point 2) :
    (moveGraph x w,y + Volume.center x) ∈ vacant F T b ↔ (w,y) ∈ vacant F T b := by
  simp only [vacant,Set.mem_ofPred_eq,tone_translate]
  refine forall_congr' fun i => ?_
  change Clear F (WithLp.ofLp y + x,tone F T b w y) (moveItem x (w.2 i)) ↔
    Clear F (WithLp.ofLp y,tone F T b w y) (w.2 i)
  simp only [Clear,last_shift,hole_shift,center_shift,add_sub_add_right_eq_sub]

theorem added_translate (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (n : ℕ)
    (w : Flow.Family) (y : Space) (x : Point 2) :
    added F i T b n (moveGraph x w) (y + Volume.center x) =
      moveGraph x (added F i T b n w y) := by
  rw [added,added,tone_translate,Support.translate_join,branch,branch,Support.translate_place]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
