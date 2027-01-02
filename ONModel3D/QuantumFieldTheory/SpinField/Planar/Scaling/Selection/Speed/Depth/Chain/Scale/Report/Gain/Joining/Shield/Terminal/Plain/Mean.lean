module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Limit

/-! With all positions still ordinary, the empty packet is exactly the expectation of the requested joint test under the actual stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)


open Translation.Packet (empty_packet)
open Letter.Period.Magnetic.Recovery (reprice)
open Reference
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {θ : Wide} {Y₀ : A → Mass F u} {o' : F.Tables} {b : Table.Map F.Tone}
    {ν : Letters A} (hp : 0 < u) (hw : η.val ≤ θ.val)
    (hs : Flow.value F.cost F.period_pos o η.width =
      Flow.value F.cost F.period_pos (F.put o' θ.width b) θ.width)
    (ht : ∀ t : Letter.Pattern A, Letter.Period.Magnetic.Cylinder.read g.protect g.small θ o' b
      (Letter.Period.Magnetic.Cylinder.alphabet g.protect hp g.small θ Y₀ t) = Letter.frequency ν t)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "R" => reprice (F := F) (le_refl u) hw

open Meet.Taylor (table)

variable (d : Entries A F (r*(1/2+δ)) r)
    (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ)
    (he : Reading η o Placement.empty T)

omit [Fintype A] [MeasurableSingletonClass A] in
include hs ht hi he in
theorem ordinary_value (x : Words A U) :
    T (board g l η (empty_subset U) (empty_packet H (available H U ∅))
      (start A F (v₀) r η) d (R ∘ Y₀) x) = entries ν U x := by
  let ep := empty_packet H (available H U ∅)
  let j := ready g l (empty_subset U) ep
  let T' := j.restrictRight η T
  have he' := j.restrict_right η T g.protect he hi
  have hV : vacant U ∅ ∅ ⊆ U := fun _ hx => (mem_unoccupied.mp hx).1
  rw [board,start,active_empty,RoomFor.glue_units]
  exact subword g l hp hw hs ht hi T' he' (vacant_all U) hV x

include hs ht hi he in
theorem ordinary_mean (hq : ∀ S x, 0 < entries ν S x) (f : Words A U → ℝ) :
    part g l η (empty_subset U) (start A F (v₀) r η) d (R ∘ Y₀) T f
      (empty_packet H (available H U ∅)) = (Meet.Taylor.table ν hq U).mean f := by
  exact sum_congr rfl fun x _ => congrArg (· * f x) (ordinary_value g l hp hw hs ht hi d T he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
