module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index

/-! Only actual slots are transformed. Slots outside the enumeration have the same blank entry, so they never generate spurious marks at the new origin. -/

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

theorem slot_at (h : (Nat.unpair m).1 < w.1) :
    Flow.slot (R.family w) m = R.item (Flow.slot w m) := by
  rw [Flow.slot,Flow.slot,dite_eq_left (show (Nat.unpair m).1 < (R.family w).1 from h),dite_eq_left h]
  rfl

theorem slot_marks (w : Flow.Family) (m : ℕ) :
    (Flow.slot (R.family w) m).marks = (Flow.slot w m).marks := by
  by_cases h : (Nat.unpair m).1 < w.1
  · rw [R.slot_at h,R.marks]
  have h' : ¬(Nat.unpair m).1 < (R.family w).1 := h
  rw [Flow.slot,Flow.slot,dite_eq_right h',dite_eq_right h]

theorem isPoint (w : Flow.Family) (m : ℕ) : IsPoint (R.family w) m ↔ IsPoint w m := by
  rw [IsPoint,IsPoint,R.slot_marks]
  rfl

theorem isMark (w : Flow.Family) (m : ℕ) : IsMark (R.family w) m ↔ IsMark w m := by
  by_cases h : (Nat.unpair m).1 < w.1
  · rw [IsMark,IsMark,R.slot_at h,R.marks,R.height]
  exact iff_of_false (fun ht => h (Room.mark_index (w := R.family w) ht)) (fun ht => h (Room.mark_index ht))

theorem mark_set (w : Flow.Family) : Room.markSet (R.family w) = Room.markSet w := by
  ext m
  rw [Room.mem_markSet,Room.mem_markSet,R.isMark]

theorem at_sphere (B : Spacing) (hm : IsMark w m) :
    markSphere B (R.family w) m = R.sphere (markSphere B w m) := by
  rw [markSphere,R.slot_at (Room.mark_index hm),markSphere]
  exact Prod.ext (R.center _) (Subtype.ext (congrArg (· * B.val^(Nat.unpair m).2) (R.first _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
