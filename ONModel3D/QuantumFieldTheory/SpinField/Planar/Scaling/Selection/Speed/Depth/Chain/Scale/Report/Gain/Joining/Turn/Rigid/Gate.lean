module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions

/-! Under a fixed enumeration the set of eligible openings and its minimum natural number are identical, even when many different chains block the new point. -/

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
theorem meets (A B : ℝ) (k : ℕ) (p q : Flow.Sphere) :
    Room.MeetsBand A B k (R.sphere p) (R.sphere q) ↔ Room.MeetsBand A B k p q := by
  simp only [Room.MeetsBand,sphere,R.gap]

theorem blocks (A : ℝ) (B : Spacing) (m : ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    (R.family w,R.sphere q) ∈ Blocks A B m ↔ (w,q) ∈ Blocks A B m := by
  change IsMark _ _ ∧ Room.MeetsBand _ _ _ _ _ ↔ IsMark _ _ ∧ Room.MeetsBand _ _ _ _ _
  rw [R.isMark]
  by_cases h : IsMark w m
  · rw [R.at_sphere B h,R.meets]
  simp only [h,false_and]

theorem index (A : ℝ) (B : Spacing) (w : Flow.Family) (q : Flow.Sphere) :
    firstMark A B (R.family w,R.sphere q) = firstMark A B (w,q) :=
  congrArg sInf (Set.ext fun m => R.blocks A B m w q)

theorem blocked (F : Frame κ) (w : Flow.Family) (q : Flow.Sphere) :
    tag (R.family w,R.sphere q) ∈ F.blocked ↔ tag (w,q) ∈ F.blocked :=
  exists_congr fun m => R.blocks F.protect F.ratio m w q

theorem gate (h : tag (w,q) ∈ F.blocked) :
    F.gate (tag (R.family w,R.sphere q)) = R.sphere (F.gate (tag (w,q))) := by
  have h₀ : {m | (w,q) ∈ Blocks F.protect F.ratio m}.Nonempty := h
  have hi : IsMark w (firstMark F.protect F.ratio (w,q)) :=
    (show (w,q) ∈ Blocks F.protect F.ratio (firstMark F.protect F.ratio (w,q))
      from Nat.sInf_mem h₀).1
  change markSphere F.ratio _ (firstMark _ _ (R.family w,R.sphere q)) = _
  rw [R.index]
  exact R.at_sphere _ hi

theorem interior (h : tag (w,q) ∈ F.blocked) :
    tag (R.family w,R.sphere q) ∈ F.interior ↔ tag (w,q) ∈ F.interior := by
  change QFTInfra.Foundation.radius ((R.sphere q).1 - (F.gate (tag (R.family w,R.sphere q))).1) <
    (F.gate (tag (R.family w,R.sphere q))).2.val ↔ _
  rw [R.gate h]
  simp only [sphere,R.gap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
