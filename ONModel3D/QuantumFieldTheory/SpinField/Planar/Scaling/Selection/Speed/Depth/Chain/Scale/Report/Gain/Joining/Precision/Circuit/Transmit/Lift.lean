module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Restrict

/-! Contract the retained support at its original position, keeping its actual word and all prior graph atoms. -/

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
open Network Network.Flow Calibration
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Report (zone)
open Exterior (Reading Separation)
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)

include s hp g in
theorem fits (J : Finset (Grid m)) :
    Rebase.Inside m r δ (retained J Z p v) M₀ := by
  intro x hx
  rcases mem_union.mp hx with hz|hx
  · exact Rebase.full g (X := Z) (Y := M₀)
      (fun y hy => mem_union_left _ (Roster.near_parent s.register _ hy)) x hz
  rcases mem_union.mp hx with ha|hc
  · have he := places g (mem_packets.mp hp).2 (mem_options.mp v.property).1 p.2
    obtain ⟨y,hy,he⟩ := he _ ha
    exact ⟨y,mem_union_right _ hy,(add_le_add le_rfl
      (mul_le_mul_of_nonneg_left g.room (inv_pos.mpr (Register.width_real m)).le)).trans he⟩
  exact Rebase.full g (X := Roster.coreSites J M₀) (Y := M₀)
    (fun _ hy => Roster.parent hy) x hc

def anchor (η : Wide) (J : Finset (Grid m))
    (x : Action.Input F u (v₀) r B) :=
  Rebase.rise g η (fits s hp v g J) (Action.sheet g l η (s.already J p v)
    (Scope.old_packet hp v J) x)

theorem render (η : Wide) (J : Finset (Grid m)) :
    Action.Rendered g η (Action.moved F m)
      (Action.bundle v.val (vacant (retained J Z p v) B v.val)) (anchor s hp v g l η J) :=
  (Action.render_sheet g l η (s.already J p v) (Scope.old_packet hp v J)).rise
    (fits s hp v g J)

variable {C : Type} (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u) (pad : C)

def state (η : Wide) (J : Finset (Grid m)) (x : Words C (retained J Z p v)) :=
  Rebase.rise g η (fits s hp v g J)
    (Board.board g l η (s.already J p v) (Scope.old_packet hp v J) old d W x)

theorem anchor_data (η : Wide) (J : Finset (Grid m)) (x : Words C U) :
    anchor s hp v g l η J (Action.data s.initial old d W x pad) =
    state s hp v g l old d W η J (Roster.pull (s.local_sites hp v J) x) := by
  exact congrArg (Rebase.rise g η (fits s hp v g J))
    (Action.restricted g l η (s.already J p v) (Scope.old_packet hp v J)
      old d W x pad (s.local_sites hp v J))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
