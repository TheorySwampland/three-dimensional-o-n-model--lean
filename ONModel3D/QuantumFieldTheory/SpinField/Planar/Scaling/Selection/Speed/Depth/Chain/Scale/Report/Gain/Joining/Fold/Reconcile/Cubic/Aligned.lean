module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Mark
import Mathlib.Tactic.Linarith

/-! Align the labels to the order used by the rotated measurement. The
nearby comparison keeps this measured word unchanged and translates its partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Network Network.Diagram Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Magnetic.Word.Geometry (Ready scene)
open Contact (marks)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

namespace Motion

variable {κ : Type} {F : Flow.Frame κ} {t t' : F.Tone} {a : Group3}
    {j m : ℕ} {ε : ℝ} {w : Contact.Words t} (p : Motion a (scene t) (scene t'))

theorem close (b : Flow.Mark.Book κ) (h : Ready ε t j w) :
    List.Forall₂ (Shift.Close m) (marks b t' j (w.map p.atom))
      ((p.ordered b j w).map (Shift.move (translation (Signal.step F j) F a t t'))) := by
  apply List.forall₂_map_right_iff.mpr
  refine (p.displacement b h).imp fun u v huv => ⟨huv.1,huv.2.trans ?_⟩
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (width_pos m))

theorem ordered_bound (hm : F.period = (width m:ℝ)) (b : Flow.Mark.Book κ) (h : Ready ε t j w) :
    ∀ i : Survey.Index (p.ordered b j w),
      ‖((p.ordered b j w).get i).1‖ ≤ 12*(width m:ℝ)^(j+1) :=
  fun i => (ordered_radius hm b h p _ (List.get_mem _ i)).trans (extent_coordinate m j)

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
