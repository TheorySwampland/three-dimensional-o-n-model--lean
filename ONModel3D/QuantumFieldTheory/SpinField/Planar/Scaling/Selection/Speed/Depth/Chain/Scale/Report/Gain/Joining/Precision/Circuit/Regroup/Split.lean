module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Group

/-! Apply componentwise vacancy restrictions to the attached packet and every separated output row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

theorem join_agrees {a : Marked} (h : Agrees p q) (e : Agrees q a) : Agrees p a :=
  ⟨h.1.trans e.1,fun X hX => (h.2 X hX).trans (e.2 X (h.1 hX))⟩

def branch (p : Marked) (c : Choice m H S T) : Option ↥T → Marked
  | none => p
  | some i => (c i).val

def gather (p : Marked) (c : Choice m H S T) : Marked := fuse ⟨p,combined (ensemble c)⟩

theorem allowed (ht : Packet H T) : (blocks (lattice H)).Allowed T := by
  have hh := mem_packets.mpr (And.intro (Finset.Subset.refl T) ht)
  rw [packets_eq ht.connected] at hh
  exact ((blocks _).mem_families.mp hh).2

theorem apart (ht : T ∈ packets H (outside m H P M p)) :
    (lattice H).Apart (Register.support T) (M ∪ output m p.2) := by
  have hs := (mem_packets.mp ht).1
  exact (Draw.distant_iff (hs.trans (filter_subset _ _))).mp hs

theorem split (g : Geometry m H r u δ) (hp : Packet H p.1)
    (ht : T ∈ packets H (outside m H P M p)) (c : Choice m H S T) :
    Group m (gather p c) (branch p c) := by
  have ha := allowed (mem_packets.mp ht).2
  have hc := Draw.components c ha
  have ho : (lattice H).Apart (output m p.2) (output m (combined (ensemble c)).2) := by
    rw [Draw.partition_output c g ha]
    exact ((apart ht).restrict Subset.rfl subset_union_right).flip
  have hd := Draw.disjoint_of_apart g hp (hc.packet g) ho
  have he (i j : Option ↥T) (h : i ≠ j) :
      (lattice H).Apart (output m (branch p c i).2) (output m (branch p c j).2) := by
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some j => exact ho.restrict Subset.rfl (hc.agrees g (Draw.mem_ensemble.mpr ⟨j,rfl⟩)).subset
    | some i =>
      cases j with
      | none => exact ho.flip.restrict (hc.agrees g (Draw.mem_ensemble.mpr ⟨i,rfl⟩)).subset Subset.rfl
      | some j =>
        simp only [branch,Draw.output_choice]
        intro x hx y hy hh
        exact h (congrArg some (Subtype.ext (ha _ i.property _ j.property
          (.inr (fun ha => ha _ hx _ hy hh)))))
  have hw (i : Option ↥T) : Packet H (branch p c i).1 := by
    cases i with
    | none => exact hp
    | some i => exact (Draw.mem_choices.mp (c i).property).2.1.1
  refine ⟨?_,?_,fun i j h => Draw.disjoint_of_apart g (hw i) (hw j) (he i j h),
    fun i j h => (he i j h).disjoint⟩
  · rintro (_|i)
    · exact Draw.fuse_first ⟨p,combined (ensemble c)⟩
    exact join_agrees (hc.agrees g (Draw.mem_ensemble.mpr ⟨i,rfl⟩))
      (Draw.fuse_second (v := ⟨p,combined (ensemble c)⟩) hd)
  intro X hx
  rcases mem_union.mp hx with h|h
  · exact ⟨none,h⟩
  obtain ⟨i,hi⟩ := (Draw.mem_assemble (c := c)).mp h
  exact ⟨some i,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
