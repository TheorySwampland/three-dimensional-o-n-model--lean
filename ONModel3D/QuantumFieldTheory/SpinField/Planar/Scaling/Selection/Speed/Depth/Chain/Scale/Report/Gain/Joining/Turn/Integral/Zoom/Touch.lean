module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Map

/-! Refining the touching points, including the contact multiplicity, commutes with dilation. -/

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

theorem each {f : Flow.Sphere → Item → Item}
    (h : ∀ i : Item, f (ball a q) (i.scale a) = (f q i).scale a) (w : Flow.Family) :
    Flow.each f (ball a q) (shrinkBy a w) = shrinkBy a (Flow.each f q w) :=
  Sigma.ext rfl (heq_of_eq (funext fun i => h (w.2 i)))

theorem touch (a : Spacing) (A : ℝ) (q : Flow.Sphere) (i : Item) :
    (ball a q,i.scale a) ∈ Touches A ↔ (q,i) ∈ Touches A := by
  simp only [Touches,Set.mem_ofPred_eq,Item.marks_scale,center,length,Item.center_scale,
    Item.first_scale,← smul_sub,Stress.Geometry.radius_smul a.property.le,
    mul_left_comm A a.val,← mul_add,mul_le_mul_iff_right₀ a.property]

theorem refine_item (a b : Spacing) (i : Item) :
    (i.scale a).refine b = (i.refine b).scale a := by
  cases i with
  | inl x =>
    exact congrArg Sum.inl
      (Prod.ext rfl (Prod.ext (Subtype.ext (mul_left_comm b.val a.val x.2.1.val)) rfl))
  | inr x => rfl

theorem touched (F : Frame κ) (a : Spacing) (w : Flow.Family) (q : Flow.Sphere) :
    F.touched (tag (shrinkBy a w,ball a q)) = F.touched (tag (w,q)) := by
  simp only [Frame.touched,tag,touching,sift a _ q w (touch a F.protect q)]
  rfl

theorem yielded (F : Frame κ) (a : Spacing) (w : Flow.Family) (q : Flow.Sphere) (n : ℕ) :
    (F.yielded n (tag (shrinkBy a w,ball a q))).1 =
      shrinkBy a (F.yielded n (tag (w,q))).1 := by
  apply each (f := Flow.yield F.protect (F.finer n))
  intro i
  simp only [Flow.yield,touch]
  split
  · exact refine_item _ _ _
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
