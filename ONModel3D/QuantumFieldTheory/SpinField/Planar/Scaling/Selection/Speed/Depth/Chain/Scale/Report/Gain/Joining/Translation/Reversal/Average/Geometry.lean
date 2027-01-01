module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Child

/-! Every occupied output in the average is a true parent of one input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

theorem includes {Y : Finset Site} (h : X.image (Block.index 0 m) ⊆ Y) :
    Draw.Includes m H (pieces (lattice H) X) (pieces (lattice H) Y) := by
  intro p hp hc
  refine mem_filter.mpr ⟨mem_powerset.mpr fun y hy => ?_,connected hc.2⟩
  obtain ⟨x,hx,he⟩ := Draw.root hy
  obtain ⟨Z,hZ,hx⟩ := mem_support.mp hx
  exact h (mem_image.mpr ⟨x,mem_powerset.mp (mem_filter.mp (hp hZ)).1 hx,Block.mem_tile.mp he⟩)

theorem projected (c : Draw.Choice m H S T) :
    support T ⊆ (support (Draw.assemble c)).image (Block.index 0 m) := by
  intro y hy
  obtain ⟨Y,hY,hy⟩ := mem_support.mp hy
  have ho : y ∈ Draw.output m (c ⟨Y,hY⟩).val.2 := by rw [Draw.output_choice]; exact hy
  obtain ⟨x,hx,he⟩ := Draw.root ho
  obtain ⟨Z,hZ,hx⟩ := mem_support.mp hx
  exact mem_image.mpr ⟨x,mem_support.mpr
    ⟨Z,Draw.mem_assemble.mpr ⟨⟨Y,hY⟩,hZ⟩,hx⟩,Block.mem_tile.mp he⟩

theorem choice_size (h : Acceleration.Register.Packet H T) (c : Draw.Choice m H S T) :
    size T ≤ size (Draw.assemble c) := by
  rw [← h.support_card]
  exact ((card_le_card (projected c)).trans card_image_le).trans card_biUnion_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
