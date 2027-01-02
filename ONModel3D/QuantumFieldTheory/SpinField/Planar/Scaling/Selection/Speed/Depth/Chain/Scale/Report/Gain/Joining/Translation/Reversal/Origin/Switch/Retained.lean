module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope

/-! At a stopped site the assembled packet records exactly the activity of its near packet. Discarded singletons have parents outside the stopping set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset Acceleration Turn Precision.Circuit
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry)
open Translation.Packet (packets mem_packets)
open Board (available)
open Regroup (options mem_options Far together)
open Draw (Marked Choice)
open Transmit (Scope target)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X : Finset Site}
    {T : Finset (Finset Site)} {p : Marked}

variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

set_option maxHeartbeats 750000

include s in
theorem retained_packet (hX : X ⊆ Z)
    (h : X ⊆ Register.support p.1) : X ⊆ Register.support v.val := by
  intro x hx
  obtain ⟨Y,hy,hi⟩ := Register.mem_support.mp (h hx)
  refine Register.mem_support.mpr ⟨Y,?_,hi⟩
  by_contra hn
  obtain ⟨y,hy₁,rfl⟩ := mem_image.mp
    (((Regroup.vacancy_iff.mp (mem_options.mp v.property)).2 Y hy hn).1)
  rw [Precision.Lift.marker,mem_singleton] at hi
  have hc : Block.center 0 m y ∈ Block.tile 0 m y := by
    rw [Block.tile,Block.mem_move_box,sub_self,norm_zero]
    exact Nat.cast_nonneg _
  have hz := Roster.near_parent s.register x (hX hx)
  rw [hi,Block.mem_tile.mp hc] at hz
  exact (mem_sdiff.mp hy₁).2 hz

include s hp ht in
theorem active_iff (g : Geometry m H r u δ) (hX : X ⊆ Z) :
    X ⊆ Register.support (together p c v w) ↔ X ⊆ Register.support p.1 := by
  have hJ : Roster.Core H (∅ : Finset (Grid m)) := fun _ i hi => (notMem_empty i hi).elim
  have hp' : p.1 ∈ packets H (labels H U) := mem_packets.mpr
    ⟨(mem_packets.mp hp).1.trans (filter_subset _ _),(mem_packets.mp hp).2⟩
  constructor
  · intro h x hx
    obtain ⟨Y,hy,hi⟩ := Register.mem_support.mp (h hx)
    rcases mem_union.mp hy with hy|hy
    · exact Register.mem_support.mpr ⟨Y,(mem_options.mp v.property).1 hy,hi⟩
    obtain ⟨i,_,hi'⟩ := mem_biUnion.mp hy
    exact (disjoint_left.mp (Roster.retained_far p c g hJ v w ht hp' s.register i)
      (Roster.in_retained p v x (hX hx))
      (Roster.used_far c w i (Register.mem_support.mpr ⟨Y,hi',hi⟩))).elim
  · intro h x hx
    obtain ⟨Y,hy,hi⟩ := Register.mem_support.mp (retained_packet s v hX h hx)
    exact Register.mem_support.mpr ⟨Y,mem_union_left _ hy,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
