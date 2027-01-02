module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope

/-! Undo the vacancy completion without losing admissibility, including the child cells retained by the previous step. -/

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
variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

local notation "M₀" => target m M p
local notation "R₀" => retained J Z p v
local notation "C₀" => vacant A (target m M p) T
local notation "D₀" => together p c v w
local notation "I₀" => Roster.line J Z p c v w
local notation "E₀" => labels H U

include s hp ht

theorem packet (g : Geometry m H r u δ)
    (ha : p ∈ Draw.attached m H (labels H U) M) :
    D₀ ∈ packets H (available H U B) := by
  have hs := Regroup.allowed (mem_packets.mp ht).2
  have hh : Draw.Branch.Valid m H (labels H U) (available H U B) M
      ⟨p,Draw.combined (Draw.ensemble c)⟩ := by
    refine ⟨ha,(mem_packets.mp hp).1,(mem_packets.mp hp).2,Draw.within c,
      (Draw.components c hs).packet g,?_⟩
    change (Register.lattice H).Apart (output m (Draw.combined (Draw.ensemble c)).2) M₀
    rw [Draw.partition_output c g hs]
    exact Regroup.apart (p := p) ht
  have hf := Draw.mem_markedPackets.mp (hh.fused g (Draw.covers g s.projects))
  have hv := Regroup.split g (mem_packets.mp hp).2 (p := p) ht c
  have hw := hv.combine ((Regroup.partsEquiv p c (A \ M)).symm (v,w))
  rw [Regroup.together_eq] at hw
  exact mem_packets.mpr ⟨hw.1.trans hf.1,hf.2.mono hw.1⟩

omit hp ht in
theorem free :
    Roster.rest U I₀ ⊆ vacant U B D₀ := by
  intro x hx
  have hs := Roster.unused p c v w hx
  exact mem_sdiff.mpr ⟨(Roster.mem_rest.mp hx).1,fun h => hs
    ((union_subset_union s.old Subset.rfl) h)⟩

omit s hp ht in
theorem used :
    Roster.rest U I₀ ⊆ U \ (Z ∪ Roster.coreSites J A) := by
  intro x hx
  exact mem_sdiff.mpr ⟨(Roster.mem_rest.mp hx).1,
    fun h => (mem_union.mp h).elim (fun he => Roster.unused p c v w hx (mem_union_left _ he))
      (Roster.skipped p c v w hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
