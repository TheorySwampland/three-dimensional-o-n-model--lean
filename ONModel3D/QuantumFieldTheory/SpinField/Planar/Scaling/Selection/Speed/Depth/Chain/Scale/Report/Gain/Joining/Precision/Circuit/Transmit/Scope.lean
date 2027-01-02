module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase.Layout

/-! Carry the complete child region, retained letters and newly stopped sites through their actual parent projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words Ledger pull retained far)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000

structure Scope (m : ℕ) (U A B Z M : Finset Site) : Prop where
  full : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A
  old : B ⊆ Z
  stops : Z ⊆ U
  register : M = Z.image (Block.index 0 m)

def target (m : ℕ) (M : Finset Site) (p : Marked) := M ∪ output m p.2

namespace Scope

variable (s : Scope m U A B Z M)
include s

theorem initial : B ⊆ U := s.old.trans s.stops

theorem projects : B.image (Block.index 0 m) ⊆ M := by
  rw [s.register]
  exact image_mono _ s.old

theorem reserved : M ⊆ A := by
  rw [s.register]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (s.full x).mp (s.stops hx)

theorem next (hp : p.1 ∈ packets H (available H U B)) :
    target m M p ⊆ A :=
  union_subset s.reserved (Regroup.occupancy s.full ((mem_packets.mp hp).1.trans (filter_subset _ _)))

theorem already (J : Finset (Grid m)) (p : Marked) (v : ↥(options m (A \ M) p)) :
    B ⊆ retained J Z p v := s.old.trans subset_union_left

theorem local_sites (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (J : Finset (Grid m)) :
    retained J Z p v ⊆ U :=
  Roster.retained_inside p v s.full (mem_packets.mpr
    ⟨(mem_packets.mp hp).1.trans (filter_subset _ _),(mem_packets.mp hp).2⟩ :
      p.1 ∈ packets H (labels H U)) Subset.rfl s.register s.stops J

omit s in
theorem old_packet (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (J : Finset (Grid m)) :
    v.val ∈ packets H (available H (retained J Z p v) B) := by
  have hv := (mem_options.mp v.property).1
  refine mem_packets.mpr ⟨?_,(mem_packets.mp hp).2.mono hv⟩
  intro X hx
  have ha := mem_filter.mp ((mem_packets.mp hp).1 (hv hx))
  exact mem_filter.mpr ⟨mem_labels.mpr
    ⟨(Register.subset_support hx).trans (Roster.used_near p v),(mem_labels.mp ha.1).2⟩,ha.2⟩

theorem ledger (g : Geometry m H r u δ) (hJ : Roster.Core H J)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c) :
    Ledger U (Roster.line J Z p c v w) :=
  Roster.ledger p c g hJ v w s.full ht
    (mem_packets.mpr ⟨(mem_packets.mp hp).1.trans (filter_subset _ _),(mem_packets.mp hp).2⟩)
    Subset.rfl s.register s.stops

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
