module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes

/-! The pointwise product is completely specified by the original
nodes together with the declared local bounds, including after
turning or reindexing a family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

open Network Network.Flow Finset
open Slot (Local Mass ValidLocal)
open Letter.Period.Magnetic
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {n : ℕ}
    (L : Layout F u n) (x : Fin n → Local F u)

def locate (i : Fin n) := act (L.center i,L.scale i)

theorem nodes_iff (hx : L.allowed x) (z : Item) :
    z ∈ nodes (L.assemble x).val ↔ ∃ i, z ∈ (nodes (x i).val).image (L.locate i) := by
  rw [L.assembled x hx,stack_mem]
  refine exists_congr fun i => ?_
  change z ∈ nodes (Placement.place (L.center i) (L.scale i) (x i).val) ↔ _
  rw [show nodes (Placement.place (L.center i) (L.scale i) (x i).val) =
    (nodes (x i).val).image (L.locate i) from Initial.Place.nodes (L.center i,L.scale i) (x i).val]

theorem allowed_iff (k : Fin n) (he : ∀ i, i ≠ k → L.room i = u) :
    L.allowed x ↔ ValidLocal F (L.room k) (x k).val := by
  refine ⟨fun h => h _,fun h i => ?_⟩
  by_cases hi : i = k
  · subst i; exact h
  rw [he i hi]
  exact (x i).property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout
end
