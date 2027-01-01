module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Layout

/-! Flattening all private subcells preserves every node,
including the marks generated at earlier scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)

open Mark.Tree (nodes)
open Letter.Period.Magnetic.Initial.Place (act)

theorem flatten_nodes (x : Fin (n*k) → Slot.Local F q) :
    nodes (L.assemble (fun i => H.assemble (fun j => x (finProdFinEquiv (i,j))))).val =
      nodes ((together L H).assemble x).val := by
  ext z
  rw [slot_nodes,slot_nodes]
  constructor
  · rintro ⟨i,w,hw,rfl⟩
    obtain ⟨j,a,ha,rfl⟩ := (slot_nodes H _ _).mp hw
    exact ⟨finProdFinEquiv (i,j),a,ha,by rw [frame,act_compose]⟩
  rintro ⟨l,w,hw,rfl⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  refine ⟨i,act (frameAt H j) w,(slot_nodes H _ _).mpr ⟨j,w,hw,rfl⟩,?_⟩
  rw [frame,act_compose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
