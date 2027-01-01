module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Attached

/-! Glue the near and exterior packet without changing either restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch distant)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}

open Translation.Packet (packets mem_packets)
open Translation.Vacuum (edges hits)
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free free_disjoint free_contains exists_component)


abbrev Branch := Σ _ : Marked, Marked

def splits (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site) : Finset Branch :=
  ((attached m H S M).filter fun p => p.1 ∈ packets H D).sigma fun p =>
    exteriorSet m H S (M ∪ output m p.2)

def fuse (v : Branch) : Marked := ⟨v.1.1 ∪ v.2.1,adjoin v.1.2 v.2.2⟩

variable {v w : Branch}

theorem fuse_first (v : Branch) : Agrees v.1 (fuse v) := by
  refine ⟨subset_union_left,fun X hx => ?_⟩
  have he := restrict_pick subset_union_left (adjoin v.1.2 v.2.2) hx
  rw [restrict_first] at he
  exact he

theorem fuse_second (h : Disjoint v.1.1 v.2.1) : Agrees v.2 (fuse v) := by
  refine ⟨subset_union_right,fun X hx => ?_⟩
  have he := restrict_pick subset_union_right (adjoin v.1.2 v.2.2) hx
  rw [restrict_second h] at he
  exact he

structure Branch.Valid (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site)
    (v : Branch) : Prop where
  near : v.1 ∈ attached m H S M
  first : v.1.1 ⊆ D
  packet : Packet H v.1.1
  far : v.2.1 ⊆ S
  second : Packet H v.2.1
  outside : (lattice H).Apart (output m v.2.2) (M ∪ output m v.1.2)

theorem mem_splits : v ∈ splits m H S D M ↔ Branch.Valid m H S D M v := by
  rw [splits,mem_sigma,mem_filter,mem_packets,mem_exteriorSet]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1.1,h.2.1.2,h.2.2⟩,
    fun h => ⟨⟨h.near,h.first,h.packet⟩,⟨h.far,h.second⟩,h.outside⟩⟩

theorem Branch.Valid.apart (h : Branch.Valid m H S D M v) :
    (lattice H).Apart (output m v.1.2) (output m v.2.2) :=
  (h.outside.restrict Subset.rfl subset_union_right).flip

theorem Branch.Valid.disjoint (h : Branch.Valid m H S D M v) (g : Geometry m H r u δ) :
    Disjoint v.1.1 v.2.1 := disjoint_of_apart g h.packet h.second h.apart

theorem Branch.Valid.subset (h : Branch.Valid m H S D M v) : (fuse v).1 ⊆ S :=
  union_subset (mem_attached.mp h.near).1 h.far

theorem Branch.Valid.fused (h : Branch.Valid m H S D M v) (g : Geometry m H r u δ)
    (he : Available m H S D M) : fuse v ∈ markedPackets H D := by
  have hs := he v.2 h.far h.second (h.outside.restrict Subset.rfl subset_union_left)
  exact mem_markedPackets.mpr ⟨union_subset h.first hs,
    packet_union (p := v.1) (q := v.2) g h.packet h.second h.apart⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
