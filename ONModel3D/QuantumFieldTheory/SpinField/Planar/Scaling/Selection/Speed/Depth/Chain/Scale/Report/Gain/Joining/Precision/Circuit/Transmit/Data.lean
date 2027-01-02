module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Untouched

/-! Evaluate every occupied position at its actual fine letter, without duplicating a child assignment. -/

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
open Board (focus)
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)
variable {C : Type}
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (pad : C) (x : Words C U)
    (hj : Roster.Core H (zone m t))
    (ha : p ∈ Draw.attached m H (labels H U) M)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}
    (hQ : Reading η o Placement.empty Q) (hQ' : Reading η o Placement.empty Q')
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "J₀" => zone m t
local notation "X₀" => retained (zone m t) Z p v
local notation "S₀" => Roster.rest U (Roster.line (zone m t) Z p c v w)
local notation "e" => (Packet.enumerate (And.right (mem_packets.mp ht)))

include hj in
theorem assembled_data :
    let r := s.ledger g.geometry hj hp ht c v w
    let x₀ := Roster.pull (s.local_sites hp v J₀) x
    let x₁ := fun i : ↥T => Roster.pull (r.inside (some (.inl i))) x
    let x₂ := visible J₀ (Y := C₀) (fun j => r.inside (some (.inr j))) x
    assemble s hp ht c v w g l b η (Action.data s.initial old d W x pad) =
      Board.actual g l η (s.next hp) ht d W (state s hp v g l old d W η J₀ x₀) c w h b x₁ x₂ := by
  let r := s.ledger g.geometry hj hp ht c v w
  have he (i : ↥T) : far J₀ c w i ⊆ U := r.inside (some (.inl i))
  have hf (j : ↥(C₀)) : Roster.ordinary J₀ (C₀) j ⊆ U := r.inside (some (.inr j))
  dsimp only [assemble,Board.actual]
  rw [anchor_data s hp v g l old d W pad η J₀ x]
  refine congrArg₂ (Board.focus g l η (s.next hp) ht _) ?_ ?_
  · exact funext fun i => remote_data c w g l old d W pad η J₀ s.initial (e i) (he _) x
  exact funext fun j => child_data g l h b old d W pad s.initial hf ((C₀).equivFin.symm j) x

include hj ha hQ hQ' hi in
theorem measured :
    let r := s.ledger g.geometry hj hp ht c v w
    let x₀ := Roster.pull (s.local_sites hp v J₀) x
    let x₁ := fun i : ↥T => Roster.pull (r.inside (some (.inl i))) x
    let x₂ := visible J₀ (Y := C₀) (fun j => r.inside (some (.inr j))) x
    Q (Action.sheet g l η s.initial (packet s hp ht c v w g.geometry ha)
      (Action.silenced η ((S₀).image Action.Port.letter) (Action.data s.initial old d W x pad))) =
      Q' (Board.actual g l η (s.next hp) ht d W (state s hp v g l old d W η J₀ x₀) c w h b x₁ x₂) :=
  (contract s hp ht c v w g l b η hj ha hQ hQ' hi _).trans
    (congrArg Q' (assembled_data s hp ht c v w g l h b old d W pad x hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
