module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Gate

/-! Dilation takes closed branches, dropped gates and terminal words to the corresponding ordered outputs. -/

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

theorem pattern (a p : Spacing) (t : Flow.Pattern) (q : Flow.Sphere) :
    t.at p (ball a q) = shrinkBy a (t.at p q) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Sum.inl (a.val • q.1 + (a.val*q.2.val) • t.point i,p*(a*q.2),t.color i) =
    Sum.inl (a.val • (q.1 + q.2.val • t.point i),a*(p*q.2),t.color i)
  rw [smul_add,smul_smul]
  exact congrArg Sum.inl
    (Prod.ext rfl (Prod.ext (Subtype.ext (mul_left_comm p.val a.val q.2.val)) rfl))

theorem resized (a p : Spacing) (q : Flow.Sphere) :
    resize p (ball a q) = ball a (resize p q) :=
  Prod.ext rfl (Subtype.ext (mul_left_comm p.val a.val q.2.val))

theorem ring (a : Spacing) (q : Flow.Sphere) (n : ℕ) :
    Flow.ring (ball a q) n = shrinkBy a (Flow.ring q n) := by
  cases n
  · exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  rfl

open Acceleration.Start.Transfer (shoot)

theorem limb (a : Spacing) (i : Fin F.ends.count) (q : Flow.Sphere) (n : ℕ) :
    shoot F i (ball a q) n = shrinkBy a (shoot F i q n) := by
  rw [shoot,shoot,Room.arm_eq,Room.arm_eq,Mark.scale_join]
  simp only [Room.bottom,resized,pattern,ring]

theorem drop (a : Spacing) (h : tag (w,q) ∈ F.blocked) :
    (F.dropped (tag (shrinkBy a w,ball a q))).1 = shrinkBy a (F.dropped (tag (w,q))).1 := by
  change unmark F.ratio.val F.ratio.property (F.gate (tag (shrinkBy a w,ball a q)))
    (shrinkBy a w) = shrinkBy a (unmark F.ratio.val F.ratio.property (F.gate (tag (w,q))) w)
  rw [gate a h,unmark,unmark,inner,outer,Mark.scale_join]

theorem closed (a : Spacing) (h : tag (w,q) ∈ F.blocked) (i : Fin F.ends.count) (b : Bool) :
    F.closed i b (tag (shrinkBy a w,ball a q)) = shrinkBy a (F.closed i b (tag (w,q))) := by
  cases b <;> simp only [Frame.closed,gate a h,Mark.scale_join,pattern]
  · exact congrArg (Flow.join · _) (outer _ _ _ _ _)
  exact congrArg (Flow.join · _) (inner _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
