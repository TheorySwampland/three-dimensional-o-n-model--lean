module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Filter

/-! Refinement at a light contact makes precisely the same number of changes, with the same local scale cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)

theorem touches (A : ℝ) (q : Flow.Sphere) (i : Item) :
    (R.sphere q,R.item i) ∈ Touches A ↔ (q,i) ∈ Touches A := by
  simp only [Touches,Set.mem_ofPred_eq,sphere,R.marks,R.center,R.first,R.gap]

theorem refined (d : Spacing) (i : Item) : (R.item i).refine d = R.item (i.refine d) := by
  cases i <;> rfl

theorem refine_at (A : ℝ) (d : Spacing) (q : Flow.Sphere) (i : Item) :
    Flow.yield A d (R.sphere q) (R.item i) = R.item (Flow.yield A d q i) := by
  simp only [Flow.yield,R.touches,R.refined]
  split <;> rfl

theorem yielded (F : Frame κ) (m : ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    (F.yielded m (tag (R.family w,R.sphere q))).1 =
      R.family (F.yielded m (tag (w,q))).1 :=
  R.map_each (R.refine_at F.protect (F.finer m) q) w

theorem touched (F : Frame κ) (w : Flow.Family) (q : Flow.Sphere) :
    F.touched (tag (R.family w,R.sphere q)) = F.touched (tag (w,q)) := by
  have he := congrArg Sigma.fst (R.map_sift (R.touches F.protect q) w)
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
