module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Family
import Mathlib.Tactic.Linarith

/-! Geometry for diagrams from different cells. Separation of the
protected balls is required only between different diagrams, and
no absolute position or minimum radius enters the cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram
open Finset (univ)

variable {A B L D : ℝ} {v w : Flow.Family}

theorem registered (hA : 0 ≤ A) (hB : 1 ≤ B) (hL : L ≤ A)
    (hw : ∀ i, A*(w.2 i).last B ≤ D) : Registered A B L D w := by
  intro i _
  exact (mul_le_mul_of_nonneg_right hL (positive (zero_lt_one.trans_le hB)
      (picture w) (last i)).le).trans
    ((mul_le_mul_of_nonneg_left (Flow.size_le hB (P := Flow.kinds w) (x := w.2)
      (fun _ => rfl) (last i)) hA).trans (hw _))

private theorem cover_room (hA : 0 ≤ A) (hB : 1 ≤ B) (hL : 2*L ≤ A)
    (i : Branch (Flow.form (Flow.kinds w))) :
    ∃ k : Fin w.1, room B L (picture w) i ⊆
      Metric.ball (Volume.center (w.2 k).center) (A*(w.2 k).last B) := by
  refine ⟨Flow.owner (Flow.kinds w) (last i),?_⟩
  have he : Flow.owner (Flow.kinds w) (first i) = Flow.owner (Flow.kinds w) (last i) := by
    cases i <;> rfl
  rw [room,cap,picture,Flow.center_draw,he,← mul_assoc]
  exact Metric.ball_subset_ball
    ((mul_le_mul_of_nonneg_right hL (positive (zero_lt_one.trans_le hB) (picture w) _).le).trans
      (mul_le_mul_of_nonneg_left (Flow.size_le hB (P := Flow.kinds w) (x := w.2) (fun _ => rfl) (last i)) hA))

theorem apart (hA : 0 ≤ A) (hB : 1 ≤ B) (hL : 2*L ≤ A)
    (h : ∀ i j, Flow.Apart A B (v.2 i) (w.2 j)) :
    Disjoint (region A B L (picture v) none) (region A B L (picture w) none) := by
  refine disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun _ =>
    disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun _ => ?_
  obtain ⟨k,hk⟩ := cover_room (w := v) hA hB hL i
  obtain ⟨l,hl⟩ := cover_room (w := w) hA hB hL j
  refine Disjoint.mono hk hl (Metric.ball_disjoint_ball ?_)
  rw [Volume.dist_center]
  exact (h k l).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
