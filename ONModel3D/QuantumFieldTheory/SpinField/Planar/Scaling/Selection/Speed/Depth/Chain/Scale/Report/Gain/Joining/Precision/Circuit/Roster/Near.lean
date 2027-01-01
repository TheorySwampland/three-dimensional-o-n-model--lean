module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Far

/-! New stops and earlier retained letters stay with the entire protected parent region. -/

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

def retained (J : Finset (Grid m)) (Z : Finset Site) (p : Marked)
    (v : ↥(options m (A \ M) p)) :=
  Z ∪ claim J (M ∪ output m p.2) v.val

theorem near_parent (hz : M = Z.image (Block.index 0 m)) : ∀ x ∈ Z, Block.index 0 m x ∈ M :=
  fun _ hx => hz.symm ▸ mem_image_of_mem _ hx

include h hs hp hz in
theorem retained_inside (hZ : Z ⊆ U) (J : Finset (Grid m)) : retained J Z p v ⊆ U := by
  have hM : M ⊆ A := by
    rw [hz]
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (h x).mp (hZ hx)
  have hd := (mem_packets.mp hp).1.trans hs
  exact union_subset hZ (claim_inside h ((mem_options.mp v.property).1.trans hd)
    (union_subset hM (Regroup.occupancy h hd)))

include g hJ hp ht hz in
theorem retained_far (i : ↥T) : Disjoint (retained J Z p v) (far J c w i) := by
  have ho : (lattice H).Apart i.val (M ∪ output m p.2) :=
    (mem_filter.mp ((mem_packets.mp ht).1 i.property)).2
  have hr := (Draw.mem_choices.mp (c i).property).2.1.1
  have hw := (mem_options.mp (w i).property).1
  rw [retained,far_eq,disjoint_union_left]
  exact ⟨(avoids g hr hz.symm.subset (ho.restrict Subset.rfl subset_union_left)
    (Draw.output_choice c i).subset hw J).symm,
    separated hJ g (mem_packets.mp hp).2 hr (mem_options.mp v.property).1 hw
      subset_union_right (Draw.output_choice c i).subset ho.flip⟩

theorem avoids_ordinary (hJ : Core H J) (g : Geometry m H r u δ)
    (hp : Packet H p.1) (hd : D ⊆ p.1) (hy : output m p.2 ⊆ Y)
    (hz : y ∉ Y) : Disjoint (claim J Y D) (coreSites J {y}) := by
  have hh : Disjoint Y {y} := by simpa using hz
  rw [claim,disjoint_union_left]
  exact ⟨Disjoint.mono (biUnion_subset_biUnion_of_subset_left id hd) Subset.rfl
    (hJ.disjoint g hp (Disjoint.mono_left hy hh)),core_disjoint hh J⟩

include g hJ hp hz in
theorem retained_ordinary (i : ↥(vacant A (M ∪ output m p.2) T)) :
    Disjoint (retained J Z p v) (ordinary J _ i) := by
  have hn : i.val ∉ M ∪ output m p.2 := fun h =>
    (mem_sdiff.mp i.property).2 (mem_union_left _ h)
  rw [retained,ordinary_eq,disjoint_union_left]
  refine ⟨disjoint_left.mpr ?_,avoids_ordinary p hJ g (mem_packets.mp hp).2
    (mem_options.mp v.property).1 subset_union_right hn⟩
  intro x hx hi
  refine hn (mem_union_left _ ?_)
  rw [← mem_singleton.mp (parent hi)]
  exact near_parent hz _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
