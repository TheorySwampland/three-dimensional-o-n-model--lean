module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Cover

/-! Moving to an arbitrary slot preserves the mixed exterior.
Moving to an open slot gives the stronger unit-sphere separation
needed to compress a colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Mark.Tree (nodes nodes_join mem_nodes)
open Mark (undo)
open Slot (Local)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (Outside apart_move)
open Letter.Period.Magnetic.Recovery.Full (frame others socket mem_others apart Open)
open Initial.Place (act Valid)
open Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q : ℝ} {k : ℕ}
    (L : Layout F q u k) (x : Fin k → Local F q) (i : Fin k)
    {O : Family} (hA : 1 ≤ F.protect) (hO : Cover F u O)

include hA hO

theorem socket_cover : Cover F q (socket L x i O) := by
  have hv : Valid F (others L x i O) := hO.join hA _
  obtain ⟨m,hm⟩ := L.period i
  have ht : (undo (frame L i)).2.val = F.period^(-m) := by rw [zpow_neg,← hm]; rfl
  refine ⟨⟨Placement.legal_place _ _ hv.1,Placement.tuned_place _ _ ht hv.2⟩,fun j => ?_⟩
  let a := (others L x i O).2 j
  change Away F q (act (undo (frame L i)) a)
  rcases (mem_others L x i O a).mp (mem_nodes.mpr ⟨j,rfl⟩) with h|⟨l,hl,h⟩
  · obtain ⟨t,he⟩ := mem_nodes.mp h
    rw [← he]
    exact (hO.away t).move (L.inside i)
  exact Or.inl (apart_move (apart L x i h (L.apart i l hl.symm)).le)

theorem socket_remote (hc : Open L i) : Mark.Book.Remote F (socket L x i O) := by
  have hv : Valid F (others L x i O) := hO.join hA _
  obtain ⟨m,hm⟩ := L.period i
  refine Initial.Place.remote hv (q := frame L i) hm (fun j => ?_)
  have ha := (mem_others L x i O _).mp (mem_nodes.mpr ⟨j,rfl⟩)
  rcases ha with h|⟨l,hl,h⟩
  · obtain ⟨t,he⟩ := mem_nodes.mp h
    rw [← he]
    exact (hO.away t).clear hc.inside
  exact Or.inl ((apart L x i h (hc.apart l hl.symm)).trans_le (Current.Multiple.norm_le_radius _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
