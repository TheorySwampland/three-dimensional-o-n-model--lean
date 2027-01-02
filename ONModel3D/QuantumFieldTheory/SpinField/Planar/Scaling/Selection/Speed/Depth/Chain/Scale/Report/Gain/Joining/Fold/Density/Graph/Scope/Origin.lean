module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment
import Mathlib.Tactic.Linarith

/-! A normalized drawing may be translated freely. Its chosen
lattice origin, however, lies close to every one of its centers,
in units of its own breadth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network
open Network.Flow (Frame)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Allowed scene loc)
open scoped Classical

variable {κ : Type} {F : Frame κ}

theorem occupied (t : F.Tone) : ∃ a : Cut.Atom (Contact.form t), Allowed a := by
  let i : Fin t.val.val.1 := ⟨0,Nat.pos_of_ne_zero (Flow.label_nonempty t.val)⟩
  have h : t.val.val.2 i ∈ Flow.Mark.Tree.nodes t.val.val :=
    Flow.Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩
  rw [← Flow.Mark.Tree.items_draw] at h
  obtain ⟨j,_⟩ := Flow.Mark.Tree.mem_items.mp h
  cases j with
  | inl l => exact ⟨.inl l,trivial⟩
  | inr k => exact ⟨.inr (k,0,0,0),Nat.zero_lt_succ _,by simp [radius]⟩

theorem origin (t : F.Tone) (i : Fin t.val.val.1) :
    radius (Limb.origin t - (t.val.val.2 i).center) ≤ 5*F.period := by
  have h := occupied t
  obtain ⟨j,_,_,hj⟩ := Magnetic.Word.Geometry.item t h.choose h.choose_spec
  have hu := (Magnetic.Word.Geometry.limits t h.choose h.choose_spec).2
  have hd := (Flow.distance_le_breadth F.ratio.val t.val.val.2 j i).trans t.val.property.2.2.le
  rw [Limb.origin,Signal.shift,dite_eq_left h]
  refine (Flow.Room.triangle _ (t.val.val.2 j).center _).trans ?_
  linarith only [hj,hu,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
