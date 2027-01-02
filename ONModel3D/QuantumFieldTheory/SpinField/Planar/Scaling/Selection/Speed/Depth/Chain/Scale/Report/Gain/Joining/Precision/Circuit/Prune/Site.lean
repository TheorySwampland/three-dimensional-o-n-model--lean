module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Local

/-! Keep the old region and all active locations unchanged. Only the child sites required by the live parents are adjoined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000

def place (J : Finset (Grid m)) (Z I : Finset Site) (p : Marked)
    (v : ↥(options m (A \ M) p)) :=
  Z ∪ (Register.support v.val ∪ coreSites J I)

local notation "X₀" => place J Z I p v

include hI in
theorem sub (J : Finset (Grid m)) (Z : Finset Site) :
    place J Z I p v ⊆ retained J Z p v :=
  union_subset_union (Subset.refl _)
    (union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ hI))

include s in
theorem old (J : Finset (Grid m)) (I : Finset Site) :
    B ⊆ place J Z I p v := s.old.trans subset_union_left

include hp in
theorem packet (J : Finset (Grid m)) (I Z : Finset Site) :
    v.val ∈ packets H (available H (place J Z I p v) B) := by
  have hv := (mem_options.mp v.property).1
  refine mem_packets.mpr ⟨?_,(mem_packets.mp hp).2.mono hv⟩
  intro X hx
  have he := mem_filter.mp ((mem_packets.mp hp).1 (hv hx))
  exact mem_filter.mpr ⟨mem_labels.mpr
    ⟨(Register.subset_support hx).trans (subset_union_left.trans subset_union_right),
      (mem_labels.mp he.1).2⟩,he.2⟩

theorem touches_new (x : Words C R₀) :
    touches (packet hp v J I Z) (Roster.pull (sub v hI J Z) x) =
      touches (Scope.old_packet hp v J) x := rfl

theorem discarded_inside : D₀ ⊆ M₀ := (mem_options.mp v.property).inside.trans subset_union_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
