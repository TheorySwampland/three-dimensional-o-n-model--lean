module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Matching


/-! Every frozen support is connected, nonempty, and indexed by its physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

variable {H : ℝ} {T : Finset (Finset Site)} {L : Finset SlotIndex}

def Complete (H : ℝ) (L : Finset SlotIndex) :=
  ∀ i ∈ L, 0 < i.1 ∧ Precision.Count.Connected H i.2

theorem Complete.next (h : Complete H L) (ht : Acceleration.Register.Packet H T) (j : ℕ) :
    Complete H (append L j T) := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h _ hi
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
  exact ⟨Nat.succ_pos _,ht.connected X hX⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
