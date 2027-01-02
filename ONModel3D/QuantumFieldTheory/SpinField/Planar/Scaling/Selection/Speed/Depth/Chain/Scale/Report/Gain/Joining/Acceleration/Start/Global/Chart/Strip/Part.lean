module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Protection

/-! Record a nonempty half-open interval of native walls at its original center and its first retained scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000


def part (B : Spacing) (t : Item) (a b : ℕ) : Item :=
  .inr (t.seat.1,(Book.sphere B t.seat a).2,b-(a+1))

theorem center (B : Spacing) (t : Item) (a b : ℕ) :
    (part B t a b).center = t.center := by cases t <;> rfl

theorem first (B : Spacing) (t : Item) (a b : ℕ) :
    (part B t a b).first = t.first * B.val^a := by cases t <;> rfl

theorem marks (B : Spacing) (t : Item) (h : a < b) :
    (part B t a b).marks = b-a := by
  change b-(a+1)+1 = b-a
  omega

theorem last (B : Spacing) (t : Item) (h : a < b) :
    (part B t a b).last B.val = t.first * B.val^(b-1) := by
  change (part B t a b).first * B.val^(b-(a+1)) = _
  rw [first,mul_assoc,← pow_add,show a + (b-(a+1)) = b-1 by omega]

theorem hole (B : Spacing) (t : Item) (D : ℝ) (a b : ℕ) :
    (part B t a b).hole D = t.first * B.val^a / D := by
  rw [← first B t a b]
  rfl

theorem sphere (B : Spacing) (t : Item) (a b j : ℕ) :
    Book.sphere B (part B t a b).seat j = Book.sphere B t.seat (a+j) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change t.seat.2.val * B.val ^ a * B.val ^ j = t.seat.2.val * B.val ^ (a+j)
  rw [pow_add,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
