module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Positive

/-! A real annular return against any mixed exterior is a single
reading against its pulled-back exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Slot (Local Mass Room point armLabel)
open Mark.Tree (nodes_join nodes_scale)
open Letter.Period.Magnetic
open Initial.Place (act Invariant restore)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {O : Family}
    (h : Room F u η γ) (o : F.Tables)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include hi in
theorem arm_probe (ho : Cover F u O) (n : ℕ) (X : Mass F u) :
    probe h o O (h.advance n X) = γ^(n+1) * probe h o (surround F n O) X := by
  have ht : Initial.Tested (fun x => probe h o O (h.advance n x)) :=
    Initial.Normal.advance h n (Slot.readAt h.fit.one h.upper η O o (F.slice o η.width))
  have he : Initial.Tested (probe h o (surround F n O)) := ⟨_,fun _ => rfl⟩
  refine congrFun (ht.ext_point η (tested_scale he (γ^(n+1))) ?_) X
  intro w
  rw [h.advance_point,map_smul,smul_eq_mul,probe,probe,Slot.pairing_point,Slot.pairing_point,
    F.put_slice]
  refine congrArg (_ * ·) (hi (inner F n) _ _ ((surround_cover h n ho).join h.fit.one w)
    (ho.join h.fit.one (armLabel h.fit h.upper h.lower n w)) ?_).symm
  have hz : act (inner F n) = Item.scale (Slot.scale F (n+1)) := by
    funext x
    rw [act]
    cases x <;> simp [inner,Placement.shift,Item.scale]
  change (Mark.Tree.nodes (join (surround F n O) w.val)).image _ =
    Mark.Tree.nodes (join O (Slot.arm F n w.val))
  rw [nodes_join,image_union,surround,restore,nodes_join,Slot.arm,nodes_join,nodes_join,
    nodes_scale,hz,union_assoc]
  rfl

variable {h o} {x y : Mass F u}

theorem Same.advance (hs : Same h o x y)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width)) (n : ℕ) :
    Same h o (h.advance n x) (h.advance n y) := by
  intro O ho
  rw [arm_probe h o hi ho,arm_probe h o hi ho,hs _ (surround_cover h n ho)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
