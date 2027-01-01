module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Pad

/-! Pushing a measure and adding a marked shell both preserve unordered readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

variable {x y : Mass F u} {γ : ℝ}

theorem nodes_sign (g : Group3) (hA : 1 ≤ F.protect) (w : Local F u) :
    polarity g.2 w.val = ∏ i ∈ nodes w.val,
      if i.marks = 0 then g.2.sign i.pin.2.2 else 1 := by
  rw [nodes,Finset.prod_image (Mark.Tree.injective hA F.ratio_ge w.property.1).injOn]
  rfl

theorem Same.push (hx : Same η x y) (hA : 1 ≤ F.protect) (g : Group3) :
    Same η (Cube.push g x) (Cube.push g y) := by
  intro L hL h
  refine hx (L.comp (Cube.push g)) (Cube.tested_push g hL) ?_
  intro a b he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Cube.push_point,
    Cube.push_point,map_smul,map_smul,nodes_sign g hA,nodes_sign g hA,he]
  refine congrArg (_ • ·) (h _ _ ?_)
  rw [Cube.turn,Cube.turn,Cube.nodes,Cube.nodes,he]

theorem Same.advance (hx : Same η x y) (h : Slot.Room F u η γ) (n : ℕ) :
    Same η (h.advance n x) (h.advance n y) := by
  intro L hL hp
  obtain ⟨T,ht⟩ := hL
  have hh : Tested (L.comp (h.advance n)) := by
    obtain ⟨f,hf⟩ := Letter.Period.Magnetic.Initial.Normal.advance h n T
    exact ⟨f,fun z => (ht _).trans (hf z)⟩
  refine hx _ hh ?_
  intro a b he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.advance_point,
    h.advance_point,map_smul,map_smul]
  refine congrArg (_ • ·) (hp _ _ ?_)
  change nodes (Slot.arm F n a.val) = nodes (Slot.arm F n b.val)
  rw [Slot.arm,Slot.arm,Mark.Tree.nodes_join,Mark.Tree.nodes_join,Mark.Tree.nodes_scale,
    Mark.Tree.nodes_scale,he]

theorem Same.observed (hx : Same η x y) (h : Slot.Room F u η γ) {o : F.Tables}
    (hi : Letter.Period.Magnetic.Initial.Place.Invariant F
      (Flow.value F.cost F.period_pos o η.width)) :
    Cube.Same h o x y :=
  fun _ ho => hx _ ⟨_,fun _ => rfl⟩ (Cube.permutes h o ho hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
