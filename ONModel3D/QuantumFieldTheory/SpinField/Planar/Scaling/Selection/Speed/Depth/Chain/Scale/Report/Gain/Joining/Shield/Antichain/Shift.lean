module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Parent

/-! The advance sends every attached title through the same parent map as the active stopping sites. Future stops stay in the register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Turn.Draw (Marked advanceRegister label code output)
variable {P : Finset Site} {R : Register Site}

theorem advance_old (R : Register Site) (m j : ℕ) (p : Marked) :
    (advanceRegister R j m p).old (j+1) = (R.current j ∪ output m p.2).image (R.parent j) := by
  rw [← Turn.Draw.code_output,Register.step,Register.current]
  simp only [advanceRegister,Translation.Packet.record,Joining.Precision.Partition.next,
    Joining.Precision.Partition.record_eq R j _ j le_rfl,ite_true]
  ext y
  simp only [mem_union,mem_biUnion,Translation.Attach.send,mem_image]
  grind

def increased (m : ℕ) (V : Finset Site) (p : Marked) :=
  V.image (index 0 m) ∪ output m p.2

theorem Tracks.advance (h : Tracks A j R P) (p : Marked) :
    Tracks A (j+1) (advanceRegister R j m p) (increased m (P ∪ sites A j) p) := by
  refine ⟨h.stops,h.parent,?_⟩
  rw [advance_old,h.current,h.parent]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
