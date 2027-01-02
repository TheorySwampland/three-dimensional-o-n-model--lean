module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Map

/-! The set of blocked slots, its first index and the side of the corresponding sphere are unchanged by dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Slot (shrinkBy)
open Room (tag Proper)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {a b : Spacing} {n m : ℕ} {A B K : ℝ}

theorem slot_at (a : Spacing) (h : (Nat.unpair m).1 < w.1) :
    Flow.slot (shrinkBy a w) m = (Flow.slot w m).scale a := by
  rw [Flow.slot,Flow.slot,dite_eq_left (show (Nat.unpair m).1 < (shrinkBy a w).1 from h),
    dite_eq_left h]
  rfl

theorem height (a : Spacing) (i : Item) : (i.scale a).height = i.height := by
  cases i <;> rfl

theorem isMark (a : Spacing) (w : Flow.Family) (m : ℕ) :
    IsMark (shrinkBy a w) m ↔ IsMark w m := by
  by_cases h : (Nat.unpair m).1 < w.1
  · rw [IsMark,IsMark,slot_at a h,Item.marks_scale,height]
  exact iff_of_false (fun ht => h (Room.mark_index (w := shrinkBy a w) ht))
    (fun ht => h (Room.mark_index ht))

theorem at_sphere (a B : Spacing) (hm : IsMark w m) :
    markSphere B (shrinkBy a w) m = ball a (markSphere B w m) := by
  rw [markSphere,slot_at a (Room.mark_index hm),markSphere]
  refine Prod.ext (Item.center_scale _ _) (Subtype.ext ?_)
  change ((Flow.slot w m).scale a).first * B.val^(Nat.unpair m).2 =
    a.val*((Flow.slot w m).first * B.val^(Nat.unpair m).2)
  rw [Item.first_scale,mul_assoc]

theorem edge (a : Spacing) (A B : ℝ) (k : ℕ) (r : ℝ) :
    Room.edge A B k (a.val*r) = a.val*Room.edge A B k r := by
  rw [Room.edge,Room.edge]
  split
  · exact mul_div_assoc _ _ _
  rw [mul_div_assoc,mul_left_comm A]

theorem meets (a : Spacing) (A B : ℝ) (k : ℕ) (p q : Flow.Sphere) :
    Room.MeetsBand A B k (ball a p) (ball a q) ↔ Room.MeetsBand A B k p q := by
  simp only [Room.MeetsBand,center,length,edge,← smul_sub,Stress.Geometry.radius_smul a.property.le,
    ← mul_add,← mul_sub,mul_left_comm A a.val,mul_le_mul_iff_right₀ a.property]

theorem blocks (a : Spacing) (A : ℝ) (B : Spacing) (m : ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    (shrinkBy a w,ball a q) ∈ Blocks A B m ↔ (w,q) ∈ Blocks A B m := by
  change IsMark _ _ ∧ Room.MeetsBand _ _ _ _ _ ↔ IsMark _ _ ∧ Room.MeetsBand _ _ _ _ _
  rw [isMark]
  by_cases h : IsMark w m
  · rw [at_sphere a B h,meets]
  simp only [h,false_and]

theorem blocked (a : Spacing) (F : Frame κ) (w : Flow.Family) (q : Flow.Sphere) :
    tag (shrinkBy a w,ball a q) ∈ F.blocked ↔ tag (w,q) ∈ F.blocked :=
  exists_congr fun m => blocks a F.protect F.ratio m w q

theorem gate (a : Spacing) (h : tag (w,q) ∈ F.blocked) :
    F.gate (tag (shrinkBy a w,ball a q)) = ball a (F.gate (tag (w,q))) := by
  have hi : firstMark F.protect F.ratio (shrinkBy a w,ball a q) =
      firstMark F.protect F.ratio (w,q) :=
    congrArg sInf (Set.ext fun m => blocks a F.protect F.ratio m w q)
  change markSphere F.ratio _ (firstMark _ _ (shrinkBy a w,ball a q)) = _
  rw [hi]
  exact at_sphere a F.ratio (Room.blocked_at h).1

theorem interior (a : Spacing) (h : tag (w,q) ∈ F.blocked) :
    tag (shrinkBy a w,ball a q) ∈ F.interior ↔ tag (w,q) ∈ F.interior := by
  change radius ((ball a q).1 - (F.gate (tag (shrinkBy a w,ball a q))).1) <
    (F.gate (tag (shrinkBy a w,ball a q))).2.val ↔ _
  rw [gate a h,center,center,length,← smul_sub,Stress.Geometry.radius_smul a.property.le,
    mul_lt_mul_iff_right₀ a.property]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
