module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Geometry

/-! An independently marked near packet is disjoint from the far inputs. -/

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

theorem disjoint (g : Geometry m H r u δ)
    (hv : Acceleration.Register.Packet H v₀.1)
    (ht : T ⊆ distant (lattice H) P (M ∪ Draw.output m v₀.2)) (c : Draw.Choice m H S T) :
    Disjoint v₀.1 (Draw.assemble c) := by
  refine disjoint_left.mpr fun X hx hx' => ?_
  obtain ⟨Y,hX⟩ := Draw.mem_assemble.mp hx'
  have ha := ((mem_filter.mp (ht Y.property)).2.restrict Subset.rfl subset_union_right).flip
  rw [← Draw.output_choice c Y] at ha
  obtain ⟨x,h⟩ := (hv.connected X hx).1
  have hh := Draw.distinct g hv (Draw.mem_choices.mp (c Y).property).2.1.1 ha hx hX h h
  rw [sub_self,norm_zero] at hh
  exact hh.not_ge g.positive.le

theorem choice_degree (g : Geometry m H r u δ)
    (hv : Acceleration.Register.Packet H v₀.1)
    (ht : T ∈ packets H (distant (lattice H) P (M ∪ Draw.output m v₀.2)))
    (c : Draw.Choice m H S T) :
    size v₀.1 + size T ≤ size (v₀.1 ∪ Draw.assemble c) := by
  have hd := disjoint g hv (mem_packets.mp ht).1 c
  unfold size
  rw [sum_union hd]
  exact Nat.add_le_add_left (choice_size (mem_packets.mp ht).2 c) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
