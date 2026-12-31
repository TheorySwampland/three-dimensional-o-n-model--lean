module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Displace

/-! Affine transport of a placement and an ordered stack. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}

theorem translate_join (b : Point 2) (x y : Flow.Family) :
    translate b (Flow.join x y) = Flow.join (translate b x) (translate b y) := by
  refine congrArg (fun f => (⟨x.1+y.1,f⟩ : Flow.Family)) ?_
  funext i
  cases i using Fin.addCases with
  | left i => simp only [Flow.join,Letter.Period.Magnetic.Placement.translate,Function.comp_apply,Fin.append_left]
  | right i => simp only [Flow.join,Letter.Period.Magnetic.Placement.translate,Function.comp_apply,Fin.append_right]

theorem translate_stack (b : Point 2) (w : Fin n → Flow.Family) :
    translate b (stack w) = stack (fun i => translate b (w i)) := by
  induction n with
  | zero =>
    refine congrArg (fun f => (⟨0,f⟩ : Flow.Family)) ?_
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    exact (translate_join b (w 0) (stack (fun i : Fin n => w i.succ))).trans
      (congrArg (Flow.join (translate b (w 0))) (ih (fun i => w i.succ)))

theorem place_slide (a b c d : Point 2) (t : Spacing) (h : t.val • a + c = b + d)
    (w : Flow.Family) :
    Letter.Period.Magnetic.Placement.place c t (translate a w) =
      translate d (Letter.Period.Magnetic.Placement.place b t w) := by
  refine congrArg (fun f => (⟨w.1,f⟩ : Flow.Family)) ?_
  funext i
  change Letter.Period.Magnetic.Placement.shift c
    (Item.scale t (Letter.Period.Magnetic.Placement.shift a (w.2 i))) =
      Letter.Period.Magnetic.Placement.shift d
        (Letter.Period.Magnetic.Placement.shift b (Item.scale t (w.2 i)))
  cases w.2 i <;> simp [Item.scale,Letter.Period.Magnetic.Placement.shift,
    smul_add,add_assoc,h]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
