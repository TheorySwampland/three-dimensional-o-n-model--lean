module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Near

/-! The exact retained, marked, stationary and unread words form independent finite coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}
open Translation.Packet (packets mem_packets)
open Draw (Choice outside)
open Regroup (Far options mem_options)
variable (p : Marked) (c : Choice m H S T)
    (g : Geometry m H r u δ) (hJ : Core H J)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (ht : T ∈ packets H (outside m H (labels H A) M p))
    (hp : p.1 ∈ packets H S)
    (hs : S ⊆ labels H U)
    (hz : M = Z.image (Block.index 0 m))

include g hJ in
theorem far_ordinary (i : ↥T) (j : ↥(vacant A (M ∪ output m p.2) T)) :
    Disjoint (far J c w i) (ordinary J _ j) := by
  rw [far_eq,ordinary_eq]
  exact avoids_ordinary (c i).val hJ g (Draw.mem_choices.mp (c i).property).2.1.1
    (mem_options.mp (w i).property).1 (Draw.output_choice c i).subset
    (fun x => (mem_sdiff.mp j.property).2 (mem_union_right _ (Register.subset_support i.property x)))

def line (J : Finset (Grid m)) (Z : Finset Site) (p : Marked) (c : Choice m H S T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c) :=
  ticket (retained J Z p v) (far J c w) (ordinary J (vacant A (M ∪ output m p.2) T))

include g hJ h ht hp hs hz in
theorem ledger (hZ : Z ⊆ U) : Ledger U (line J Z p c v w) :=
  combine (retained_inside p v h hp hs hz hZ J) (far_ledger p c g hJ w h ht hs)
    (ordinary_ledger h sdiff_subset J)
    (retained_far p c g hJ v w ht hp hz) (retained_ordinary p g hJ v hp hz)
    (far_ordinary p c g hJ w)

theorem in_retained (x : Site) (hx : x ∈ Z) : x ∈ retained J Z p v :=
  mem_union_left _ hx

theorem used_far (i : ↥T) : Register.support (w i).val ⊆ far J c w i := subset_union_left

theorem used_near : Register.support v.val ⊆ retained J Z p v :=
  subset_union_left.trans subset_union_right

theorem unused {x : Site} (hx : x ∈ rest U (line J Z p c v w)) :
    x ∉ (Z ∪ Register.support (Regroup.together p c v w)) := by
  have hn := (mem_rest.mp hx).2
  rintro h
  rcases mem_union.mp h with h|h
  · exact hn none (in_retained p v _ h)
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp h
  rcases mem_union.mp hX with hX|hX
  · exact hn none (used_near p v (Register.mem_support.mpr ⟨_,hX,hx⟩))
  obtain ⟨i,_,hX⟩ := mem_biUnion.mp hX
  exact hn (some (.inl i)) (used_far c w i (Register.mem_support.mpr ⟨_,hX,hx⟩))

theorem skipped {x : Site} (hx : x ∈ rest U (line J Z p c v w)) :
    x ∉ coreSites J A := by
  have hn := (mem_rest.mp hx).2
  intro h
  obtain ⟨y,hy,hi⟩ := mem_biUnion.mp h
  by_cases ha : y ∈ M ∪ output m p.2
  · exact hn none (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨y,ha,hi⟩)))
  by_cases hb : y ∈ Register.support T
  · obtain ⟨Y,hY,hy⟩ := Register.mem_support.mp hb
    let j : ↥T := ⟨Y,hY⟩
    refine hn (some (.inl j)) ?_
    change x ∈ far J c w j
    rw [far_eq]
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hi⟩)
  exact hn (some (.inr ⟨y,mem_sdiff.mpr ⟨hy,fun h => (mem_union.mp h).elim ha hb⟩⟩)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
